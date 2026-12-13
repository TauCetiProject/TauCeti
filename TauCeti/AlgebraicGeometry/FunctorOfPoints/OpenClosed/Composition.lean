/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.OpenSubfunctor
import TauCeti.CategoryTheory.Subfunctor.Comp
import TauCeti.CategoryTheory.Subfunctor.Pullback

/-!
# Composition of open and closed subfunctors, and relative representability

Let `F` be a presheaf on the algebraic affine site `(CommAlgCat R)ᵒᵖ`. A closed subfunctor `G ⊆ F`
is relatively representable: its pullback along a point `x ∈ F(A)` is the closed subfunctor
`V(I) ⊆ h_A`, which is represented by `A ⧸ I` through the quotient map. Closed subfunctors of closed
subfunctors are closed, and open subfunctors of open subfunctors are open.

## Main declarations

* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.exists_isPullback`: the pullback of a closed
  subfunctor along a point `h_A ⟶ F` is `h_(A ⧸ I) ⟶ h_A`.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.relativelyRepresentable`: the inclusion of a closed
  subfunctor is relatively representable.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.image_ι`,
  `TauCeti.FunctorOfPoints.IsOpenSubfunctor.image_ι`: closed in closed is closed, and open in open
  is open.
* `TauCeti.FunctorOfPoints.isOpenSubfunctor_iff_isOpen_whiskerLeft`: a subfunctor is open exactly
  when its restriction to commutative `R`-algebras is open in the sense of
  `CategoryTheory.Subfunctor.IsOpen`; through it, open in open is
  `CategoryTheory.Subfunctor.IsOpen.image_ι`.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques I*, I.1.3.6 and I.2.4.1.
* J. C. Jantzen, *Representations of algebraic groups*, I.1.7 and I.1.12.
-/

public section

open CategoryTheory Opposite Limits

universe u

namespace TauCeti.FunctorOfPoints

open _root_.CommAlgCat Subfunctor

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}

/-- The pullback of a closed subfunctor `G ⊆ F` along the point `h_A ⟶ F` given by `x ∈ F(A)` is the
quotient map `h_(A ⧸ I) ⟶ h_A`, for the ideal `I` cutting out `G` at `x`. -/
theorem IsClosedSubfunctor.exists_isPullback {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    ∃ (I : Ideal A) (fst : yoneda.obj (op (of R (A ⧸ I))) ⟶ G.toFunctor),
      IsPullback fst (yoneda.map (quotientMk I).op) G.ι (yonedaEquiv.symm x) := by
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff_preimage G).1 hG A x
  have hrange : Subfunctor.range (yoneda.map (quotientMk I).op ≫ yonedaEquiv.symm x) ≤ G := by
    rw [Subfunctor.range_comp, Subfunctor.image_le_iff, ← closedSubfunctor_eq_range, ← hI]
  refine ⟨I, Subfunctor.lift _ hrange, NatTrans.isPullback_of_preimage_range _ _ _ _
    (Subfunctor.lift_ι _ _) ?_⟩
  rw [Subfunctor.range_ι, hI, closedSubfunctor_eq_range]

/-- The inclusion of a closed subfunctor is relatively representable. -/
theorem IsClosedSubfunctor.relativelyRepresentable {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) : yoneda.relativelyRepresentable G.ι := by
  intro a g
  obtain ⟨I, fst, h⟩ := hG.exists_isPullback (yonedaEquiv g)
  rw [Equiv.symm_apply_apply] at h
  exact ⟨_, _, fst, h⟩

/-- Restricting along `φ` and then `ψ` is restricting along `φ ≫ ψ`, in the form used for points
on the affine site. -/
private theorem op_op_comp {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C) :
    φ.op.op ≫ ψ.op.op = (φ ≫ ψ).op.op := by
  rw [op_comp, op_comp]

/-- A closed subfunctor of a closed subfunctor is closed: at a point `x ∈ F(A)` where `G` is
`V(I)`, the composite is `V(J')` for the preimage `J'` in `A` of the ideal `J` of `A ⧸ I` that cuts
out `H` at the image of `x`. -/
theorem IsClosedSubfunctor.image_ι {G : Subfunctor F} (hG : IsClosedSubfunctor G)
    {H : Subfunctor G.toFunctor} (hH : IsClosedSubfunctor H) :
    IsClosedSubfunctor (H.image G.ι) := by
  rw [isClosedSubfunctor_iff]
  intro A x
  obtain ⟨I, hI⟩ := (isClosedSubfunctor_iff G).1 hG A x
  let q := quotientMk I
  have hx : F.map q.op.op x ∈ G.obj (op (op (of R (A ⧸ I)))) := (hI _ q).2 fun a ha ↦ by
    rw [quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  obtain ⟨J, hJ⟩ := (isClosedSubfunctor_iff H).1 hH _ ⟨_, hx⟩
  refine ⟨J.comap q.hom, fun B φ ↦ ?_⟩
  -- Points of `G` over `A ⧸ I` restrict along `ψ` to `F.map (q ≫ ψ) x`.
  have hval (ψ : of R (A ⧸ I) ⟶ B) :
      (G.toFunctor.map ψ.op.op ⟨_, hx⟩).val = F.map (q ≫ ψ).op.op x :=
    congrArg Subtype.val (G.toFunctor_map_mk_of_comp_eq (op_op_comp _ _) hx)
  have hIK : I ≤ J.comap q.hom := fun a ha ↦ by
    rw [Ideal.mem_comap, RingHom.coe_coe, quotientMk_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact J.zero_mem
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨ψ, rfl⟩ : ∃ ψ, quotientMk I ≫ ψ = φ :=
      ⟨_, quotientMk_comp_quotientLift φ ((hI B φ).1 (hyx ▸ y.property))⟩
    have hyψ : y = G.toFunctor.map ψ.op.op ⟨_, hx⟩ := Subtype.ext (by rw [hval]; exact hyx)
    intro a ha
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact (hJ B ψ).1 (hyψ ▸ hy) _ ha
  · intro hφ
    obtain ⟨ψ, rfl⟩ : ∃ ψ, quotientMk I ≫ ψ = φ :=
      ⟨_, quotientMk_comp_quotientLift φ fun a ha ↦ hφ a (hIK ha)⟩
    refine ⟨G.toFunctor.map ψ.op.op ⟨_, hx⟩, (hJ B ψ).2 fun b hb ↦ ?_, hval ψ⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    have := hφ a (by rw [Ideal.mem_comap, RingHom.coe_coe, quotientMk_apply]; exact hb)
    rwa [CommAlgCat.hom_comp, AlgHom.comp_apply, quotientMk_apply] at this

/-! ### Open subfunctors of open subfunctors -/

/-- A subfunctor of a presheaf on the affine site is open exactly when its restriction to
commutative `R`-algebras is open in the sense of `CategoryTheory.Subfunctor.IsOpen`, for the
forgetful functor to commutative rings. -/
theorem isOpenSubfunctor_iff_isOpen_whiskerLeft (G : Subfunctor F) :
    IsOpenSubfunctor G ↔
      (G.whiskerLeft (opOp _)).IsOpen (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  rw [isOpenSubfunctor_iff, Subfunctor.isOpen_forget₂_iff]
  simp only [Subfunctor.whiskerLeft_obj]
  exact Iff.rfl

/-- An open subfunctor of an open subfunctor is open. This is
`CategoryTheory.Subfunctor.IsOpen.image_ι`, read through
`isOpenSubfunctor_iff_isOpen_whiskerLeft`. -/
theorem IsOpenSubfunctor.image_ι {G : Subfunctor F} (hG : IsOpenSubfunctor G)
    {H : Subfunctor G.toFunctor} (hH : IsOpenSubfunctor H) :
    IsOpenSubfunctor (H.image G.ι) := by
  -- Read `H` as a subfunctor of the restriction of `G` to commutative `R`-algebras.
  let φ : (G.whiskerLeft (opOp _)).toFunctor ⟶ opOp _ ⋙ G.toFunctor :=
    { app A := TypeCat.ofHom fun w ↦
        ⟨w.val, (Subfunctor.mem_whiskerLeft_obj_iff _ G _).1 w.property⟩
      naturality _ _ _ := rfl }
  have hW := ((isOpenSubfunctor_iff_isOpen_whiskerLeft H).1 hH).preimage φ
  have himage : ((H.whiskerLeft (opOp _)).preimage φ).image (G.whiskerLeft (opOp _)).ι =
      (H.image G.ι).whiskerLeft (opOp _) := by
    ext A x
    simp only [Subfunctor.mem_image_ι_obj_iff, Subfunctor.whiskerLeft_obj,
      Subfunctor.preimage_obj, Set.mem_preimage]
    exact Iff.rfl
  rw [isOpenSubfunctor_iff_isOpen_whiskerLeft] at hG ⊢
  exact himage ▸ hG.image_ι hW

end TauCeti.FunctorOfPoints
