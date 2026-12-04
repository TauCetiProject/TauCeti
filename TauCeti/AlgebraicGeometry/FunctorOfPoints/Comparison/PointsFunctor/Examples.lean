/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.Algebra.Algebra.Prod
public import TauCeti.Algebra.MvPolynomial.Lift
import Mathlib.Data.Set.Card

/-!
# Examples of LRS points functors

This file computes the LRS points functor `TauCeti.CommAlgCat.pointsFunctor` on three LRS-schemes
over `Spec R`.

## Main declarations

* `TauCeti.CommAlgCat.pointsFunctorObjEquivAlgHomOfIso`: if `X ≅ Spec B` over `Spec R`, the
  `A`-valued points of `X` are the algebra maps `B →ₐ[R] A`, naturally in `A`.
* `TauCeti.CommAlgCat.pointsFunctorAffineSpaceEquiv`: the `A`-valued points of affine space
  `𝔸(σ; Spec R)` are the families `σ → A`, naturally in `A`
  (`TauCeti.CommAlgCat.pointsFunctorAffineSpaceEquiv_map`). For `σ = Fin n` this is
  `𝔸ⁿ(A) ≃ Aⁿ`.
* `TauCeti.CommAlgCat.isEmpty_pointsFunctor_obj_emptyOver`,
  `TauCeti.CommAlgCat.uniquePointsFunctorObjEmptyOver`: the empty LRS-scheme has no points over a
  nonzero algebra and one point over the zero algebra.
* `TauCeti.CommAlgCat.pointsFunctorSpecCoprodSpecEquiv`: the `A`-valued points of
  `Spec R ⊔ Spec R` are the idempotents of `A`. So it has four points over `R × R` when `R ≠ 0` has
  no nontrivial idempotents (`TauCeti.CommAlgCat.natCard_pointsFunctor_obj_specCoprodSpecOver_prod`)
  and one point over the zero algebra
  (`TauCeti.CommAlgCat.natCard_pointsFunctor_obj_specCoprodSpecOver_of_subsingleton`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

section Represented

variable {X : Over (Spec (CommRingCat.of R))} {B : CommAlgCat.{u} R}
  (e : X ≅ (algSpec (CommRingCat.of R)).obj (op B))

/-- If `X` is isomorphic over `Spec R` to the relative spectrum of `B`, then the `A`-valued points
`Spec A ⟶ X` of `X` (see `pointsFunctor_obj_obj`) are the `R`-algebra maps `B →ₐ[R] A`. -/
noncomputable def pointsFunctorObjEquivAlgHomOfIso (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (op A) ⟶ X) ≃ (B →ₐ[R] A) where
  toFun x := AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R) B A (x ≫ e.hom)
  invFun f := (algSpec (CommRingCat.of R)).map (_root_.CommAlgCat.ofHom f).op ≫ e.inv
  left_inv x := by
    dsimp only
    rw [AlgebraicGeometry.algSpec_map_algSpecHomEquivAlgHom, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  right_inv f := by
    dsimp only
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← AlgebraicGeometry.algSpecHomEquivAlgHom_symm_apply, Equiv.apply_symm_apply]

/-- The algebra map of a point `x` is that of `x ≫ e.hom`. -/
@[simp]
theorem pointsFunctorObjEquivAlgHomOfIso_apply (A : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ X) :
    pointsFunctorObjEquivAlgHomOfIso e A x =
      AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R) B A (x ≫ e.hom) :=
  (rfl)

/-- The point attached to an algebra map `f` is its relative spectrum composed with `e.inv`. -/
@[simp]
theorem pointsFunctorObjEquivAlgHomOfIso_symm_apply (A : CommAlgCat.{u} R) (f : B →ₐ[R] A) :
    (pointsFunctorObjEquivAlgHomOfIso e A).symm f =
      (algSpec (CommRingCat.of R)).map (_root_.CommAlgCat.ofHom f).op ≫ e.inv :=
  (rfl)

/-- `pointsFunctorObjEquivAlgHomOfIso` is natural in the value algebra: changing the value algebra
along `φ`, which acts on points by precomposition (`pointsFunctor_obj_map_apply`), postcomposes
the algebra map with `φ`. -/
theorem pointsFunctorObjEquivAlgHomOfIso_map {A A' : CommAlgCat.{u} R} (φ : A ⟶ A')
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ X) :
    pointsFunctorObjEquivAlgHomOfIso e A' ((algSpec (CommRingCat.of R)).map φ.op ≫ x) =
      φ.hom.comp (pointsFunctorObjEquivAlgHomOfIso e A x) := by
  rw [pointsFunctorObjEquivAlgHomOfIso_apply, pointsFunctorObjEquivAlgHomOfIso_apply,
    Category.assoc, AlgebraicGeometry.algSpecHomEquivAlgHom_map_comp]

end Represented

section AffineSpace

variable (R) (σ : Type u)

/-- Affine space `𝔸(σ; Spec R)` over `Spec R` is the relative spectrum of the polynomial algebra
`R[Xᵢ | i ∈ σ]`, by Mathlib's `AffineSpace.SpecIso`. -/
noncomputable def affineSpaceAsOverIsoAlgSpec :
    (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R)) ≅
      (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (MvPolynomial σ R))) :=
  Over.isoMk (AffineSpace.SpecIso σ (CommRingCat.of R)) (by
    -- `SpecIso_inv_over` says `SpecIso.inv ≫ (𝔸 ↘ Spec R) = Spec.map C`; move `SpecIso.inv` across.
    have h := AffineSpace.SpecIso_inv_over (n := σ) (CommRingCat.of R)
    rw [Iso.inv_comp_eq] at h
    exact h.symm)

/-- The underlying scheme isomorphism of `affineSpaceAsOverIsoAlgSpec` is `AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_hom_left :
    (affineSpaceAsOverIsoAlgSpec R σ).hom.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).hom :=
  (rfl)

/-- The underlying scheme morphism of the inverse of `affineSpaceAsOverIsoAlgSpec` is the inverse
of `AffineSpace.SpecIso`. -/
@[simp]
theorem affineSpaceAsOverIsoAlgSpec_inv_left :
    (affineSpaceAsOverIsoAlgSpec R σ).inv.left = (AffineSpace.SpecIso σ (CommRingCat.of R)).inv :=
  (rfl)

variable {R σ}

/-- **Points of affine space.** The `A`-valued points `Spec A ⟶ 𝔸(σ; Spec R)` of `𝔸(σ; Spec R)`
over `Spec R` (see `pointsFunctor_obj_obj`) are the families `σ → A`. -/
noncomputable def pointsFunctorAffineSpaceEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (op A) ⟶
      (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R))) ≃ (σ → A) :=
  (pointsFunctorObjEquivAlgHomOfIso (affineSpaceAsOverIsoAlgSpec R σ) A).trans
    (MvPolynomial.aevalEquiv σ R A).symm

/-- The coordinates of a point of `𝔸(σ; Spec R)` are the values of its algebra map on the
variables. -/
@[simp]
theorem pointsFunctorAffineSpaceEquiv_apply (A : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶
      (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R))) (i : σ) :
    pointsFunctorAffineSpaceEquiv A x i =
      pointsFunctorObjEquivAlgHomOfIso (affineSpaceAsOverIsoAlgSpec R σ) A x
        (MvPolynomial.X i) := by
  rw [pointsFunctorAffineSpaceEquiv, Equiv.trans_apply, MvPolynomial.aevalEquiv_symm_apply]

/-- The point of `𝔸(σ; Spec R)` with coordinates `v` comes from evaluation at `v`. -/
@[simp]
theorem pointsFunctorAffineSpaceEquiv_symm_apply (A : CommAlgCat.{u} R) (v : σ → A) :
    (pointsFunctorAffineSpaceEquiv A).symm v =
      (pointsFunctorObjEquivAlgHomOfIso (affineSpaceAsOverIsoAlgSpec R σ) A).symm
        (MvPolynomial.aeval v) := by
  rw [pointsFunctorAffineSpaceEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    MvPolynomial.aevalEquiv_apply]

/-- `pointsFunctorAffineSpaceEquiv` is natural in the value algebra: changing the value algebra
along `φ` (`pointsFunctor_obj_map_apply`) applies `φ` to each coordinate. -/
theorem pointsFunctorAffineSpaceEquiv_map {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶
      (𝔸(σ; Spec (CommRingCat.of R))).asOver (Spec (CommRingCat.of R))) :
    pointsFunctorAffineSpaceEquiv B ((algSpec (CommRingCat.of R)).map φ.op ≫ x) =
      φ ∘ pointsFunctorAffineSpaceEquiv A x := by
  ext i
  rw [pointsFunctorAffineSpaceEquiv_apply, pointsFunctorObjEquivAlgHomOfIso_map,
    AlgHom.comp_apply, Function.comp_apply, pointsFunctorAffineSpaceEquiv_apply]

end AffineSpace

section Empty

/-- The empty LRS-scheme `∅` over `Spec R`. -/
noncomputable abbrev emptyOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (Scheme.emptyTo (Spec (CommRingCat.of R)))

/-- The empty LRS-scheme has no points with values in a nonzero algebra, since `Spec A` is then
nonempty. -/
theorem isEmpty_pointsFunctor_obj_emptyOver (A : CommAlgCat.{u} R) [Nontrivial A] :
    IsEmpty (((pointsFunctor R).obj (emptyOver (R := R))).obj (op (op A))) := by
  refine ⟨fun x ↦ ?_⟩
  -- The points of the scheme `Spec A` underlying `(algSpec _).obj (op A)` are, by definition, the
  -- prime ideals of `A`; there is one since `A` is nontrivial.
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum A))
  exact (x.left p).elim

/-- The empty LRS-scheme has exactly one point with values in the zero algebra, since `Spec 0` is
empty and hence initial. -/
@[instance_reducible]
noncomputable def uniquePointsFunctorObjEmptyOver (A : CommAlgCat.{u} R) [Subsingleton A] :
    Unique (((pointsFunctor R).obj (emptyOver (R := R))).obj (op (op A))) :=
  -- The points of `Spec A` are, by definition, the prime ideals of `A`, and there are none.
  let hA : IsInitial ((algSpec (CommRingCat.of R)).obj (op A)).left :=
    @isInitialOfIsEmpty _ (inferInstanceAs (IsEmpty (PrimeSpectrum A)))
  { default := Over.homMk (hA.to _) (hA.hom_ext _ _)
    uniq := fun _ ↦ Over.OverMorphism.ext (hA.hom_ext _ _) }

end Empty

section Idempotent

variable (R) in
/-- The LRS-scheme `Spec R ⊔ Spec R` over `Spec R`, with the codiagonal structure morphism. -/
noncomputable abbrev specCoprodSpecOver : Over (Spec (CommRingCat.of R)) :=
  Over.mk (coprod.desc (𝟙 (Spec (CommRingCat.of R))) (𝟙 _))

variable (R) in
/-- `Spec R ⊔ Spec R` is the relative spectrum of `R × R` over `Spec R`, by Mathlib's
`coprodSpec`. -/
noncomputable def specCoprodSpecOverIsoAlgSpec :
    specCoprodSpecOver R ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R (R × R))) :=
  have w : coprodSpec R R ≫ Spec.map (CommRingCat.ofHom (algebraMap R (R × R))) =
      coprod.desc (𝟙 _) (𝟙 _) := by
    -- Each projection `R × R → R` composed with the diagonal `R → R × R` is the identity of `R`.
    apply coprod.hom_ext <;>
      simp only [coprodSpec_inl_assoc, coprodSpec_inr_assoc, coprod.inl_desc, coprod.inr_desc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp] <;>
      refine (congrArg Spec.map ?_).trans (Spec.map_id _) <;> ext <;> simp
  let e : Spec (CommRingCat.of R) ⨿ Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of (R × R)) :=
    asIso (coprodSpec R R)
  Over.isoMk e w

variable (R) in
/-- The underlying scheme morphism of `specCoprodSpecOverIsoAlgSpec` is Mathlib's `coprodSpec`. -/
@[simp]
theorem specCoprodSpecOverIsoAlgSpec_hom_left :
    (specCoprodSpecOverIsoAlgSpec R).hom.left = coprodSpec R R :=
  (rfl)

variable (R) in
/-- The underlying scheme morphism of the inverse of `specCoprodSpecOverIsoAlgSpec` is the inverse
of `coprodSpec`. -/
@[simp]
theorem specCoprodSpecOverIsoAlgSpec_inv_left :
    (specCoprodSpecOverIsoAlgSpec R).inv.left = inv (coprodSpec R R) :=
  (rfl)

/-- **Points of `Spec R ⊔ Spec R`.** The `A`-valued points of `Spec R ⊔ Spec R` over `Spec R`
(see `pointsFunctor_obj_obj`) are the idempotents of `A`, not the two-element set: a point
decomposes `Spec A` into two clopen pieces. -/
noncomputable def pointsFunctorSpecCoprodSpecEquiv (A : CommAlgCat.{u} R) :
    ((algSpec (CommRingCat.of R)).obj (op A) ⟶ specCoprodSpecOver R) ≃
      {e : A // IsIdempotentElem e} :=
  (pointsFunctorObjEquivAlgHomOfIso (specCoprodSpecOverIsoAlgSpec R) A).trans
    (AlgHom.prodEquivIsIdempotentElem A)

/-- The idempotent of a point of `Spec R ⊔ Spec R` is the image of `(1, 0)` under its algebra
map. -/
@[simp]
theorem pointsFunctorSpecCoprodSpecEquiv_apply_coe (A : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ specCoprodSpecOver R) :
    (pointsFunctorSpecCoprodSpecEquiv A x : A) =
      pointsFunctorObjEquivAlgHomOfIso (specCoprodSpecOverIsoAlgSpec R) A x (1, 0) := by
  rw [pointsFunctorSpecCoprodSpecEquiv, Equiv.trans_apply,
    AlgHom.prodEquivIsIdempotentElem_apply_coe]

/-- The point of `Spec R ⊔ Spec R` attached to an idempotent `e` comes from the algebra map
`(a, b) ↦ a e + b (1 - e)`. -/
@[simp]
theorem pointsFunctorSpecCoprodSpecEquiv_symm_apply (A : CommAlgCat.{u} R)
    (e : {e : A // IsIdempotentElem e}) :
    (pointsFunctorSpecCoprodSpecEquiv A).symm e =
      (pointsFunctorObjEquivAlgHomOfIso (specCoprodSpecOverIsoAlgSpec R) A).symm
        ((AlgHom.prodEquivIsIdempotentElem A).symm e) := by
  rw [pointsFunctorSpecCoprodSpecEquiv, Equiv.symm_trans_apply]

/-- `pointsFunctorSpecCoprodSpecEquiv` is natural in the value algebra: changing the value algebra
along `φ` (`pointsFunctor_obj_map_apply`) applies `φ` to the idempotent. -/
theorem pointsFunctorSpecCoprodSpecEquiv_map {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ specCoprodSpecOver R) :
    (pointsFunctorSpecCoprodSpecEquiv B ((algSpec (CommRingCat.of R)).map φ.op ≫ x) : B) =
      φ (pointsFunctorSpecCoprodSpecEquiv A x) := by
  rw [pointsFunctorSpecCoprodSpecEquiv_apply_coe, pointsFunctorObjEquivAlgHomOfIso_map,
    AlgHom.comp_apply, pointsFunctorSpecCoprodSpecEquiv_apply_coe]

/-- `Spec R ⊔ Spec R` has one point with values in the zero algebra. -/
theorem natCard_pointsFunctor_obj_specCoprodSpecOver_of_subsingleton (A : CommAlgCat.{u} R)
    [Subsingleton A] :
    Nat.card (((pointsFunctor R).obj (specCoprodSpecOver R)).obj (op (op A))) = 1 := by
  refine (Nat.card_congr (pointsFunctorSpecCoprodSpecEquiv A)).trans ?_
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨⟨0, IsIdempotentElem.zero⟩⟩⟩

/-- If `R ≠ 0` has no idempotents other than `0` and `1`, then `Spec R ⊔ Spec R` has four points
with values in `R × R`, one for each idempotent `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)`. -/
theorem natCard_pointsFunctor_obj_specCoprodSpecOver_prod [Nontrivial R]
    (h : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Nat.card (((pointsFunctor R).obj (specCoprodSpecOver R)).obj
      (op (op (CommAlgCat.of R (R × R))))) = 4 := by
  refine (Nat.card_congr (pointsFunctorSpecCoprodSpecEquiv _)).trans ?_
  have hs : {e : R × R | IsIdempotentElem e} = {(0, 0), (0, 1), (1, 0), (1, 1)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, IsIdempotentElem, Prod.mk_mul_mk, Prod.ext_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, hb⟩
      rcases h a ha with rfl | rfl <;> rcases h b hb with rfl | rfl <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [← Set.coe_ofPred, hs, Nat.card_coe_set_eq]
  simp [Set.ncard_insert_of_notMem, Prod.ext_iff]

end Idempotent

end TauCeti.CommAlgCat
