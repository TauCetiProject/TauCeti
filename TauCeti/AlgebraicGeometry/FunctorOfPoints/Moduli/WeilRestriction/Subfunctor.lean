/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Moduli.WeilRestriction
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosedSubfunctor
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.RingTheory.FittingIdeal.Content

import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Weil restriction of subfunctors

The Weil restriction along `A → B` of a subfunctor `G` of a presheaf `F` on `(CommAlgCat B)ᵒᵖ`
is the subfunctor `T ↦ G(B ⊗[A] T)` of the Weil restriction of `F`, its restriction
`CategoryTheory.Subfunctor.whiskerLeft` along base change.

## Main declarations

* `TauCeti.FunctorOfPoints.weilRestrictionSubfunctor`: the Weil restriction of a subfunctor.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.weilRestrictionSubfunctor`: for `B` projective
  over `A`, the Weil restriction of a closed subfunctor is closed. Where `G` is `V(I)` at a point
  of `F(B ⊗[A] T)`, its Weil restriction is `V(J)` for the content `J ⊆ T` of `I`
  (`TauCeti.FunctorOfPoints.exists_ideal_forall_tensorProduct_map_eq_zero_iff`, from
  `IsBaseChange.minorsIdeal_one_le_ker_iff`).
* `TauCeti.FunctorOfPoints.weilRestrictionUnitsBasePointsEquiv`: the `A`-points of the Weil
  restriction of `𝔾_m = unitsSubfunctor B` are `Bˣ`. Along `ℝ → ℂ` these are `ℂˣ`.
* `TauCeti.FunctorOfPoints.weilRestrictionSubfunctor_openSubfunctor_X`: along `A → A[ε]`, the
  Weil restriction of `D(t) ⊆ 𝔸¹` is `D(t₀) ⊆ 𝔸²` under
  `weilRestrictionDualNumberAffineLineIso`, since `t₀ + t₁ε` is a unit exactly when `t₀` is.

## References

* [Stacks §97.11, 05Y8](https://stacks.math.columbia.edu/tag/05Y8)
-/

public section

open CategoryTheory Opposite
open scoped TensorProduct DualNumber Polynomial

universe u

namespace TauCeti.FunctorOfPoints

section Basic

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The **Weil restriction** of a subfunctor `G` of `F` along `A → B`: the subfunctor
`T ↦ G(B ⊗[A] T)` of the Weil restriction of `F`. -/
noncomputable def weilRestrictionSubfunctor {F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u}
    (G : Subfunctor F) : Subfunctor (weilRestriction A B F) :=
  G.whiskerLeft (CommAlgCat.extendScalars.{u, u, u} A B).op.op

variable {A B} in
/-- A point of the Weil restriction of `F` at `T` lies in the Weil restriction of `G` exactly
when, as a point of `F` at `B ⊗[A] T`, it lies in `G`. -/
@[simp]
lemma mem_weilRestrictionSubfunctor_obj_iff {F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u}
    (G : Subfunctor F) {T : CommAlgCat.{u} A} (x : (weilRestriction A B F).obj (op (op T))) :
    x ∈ (weilRestrictionSubfunctor A B G).obj (op (op T)) ↔
      x ∈ G.obj (op (op ((CommAlgCat.extendScalars.{u, u, u} A B).obj T))) :=
  Subfunctor.mem_whiskerLeft_obj_iff _ _ x

/-- The units of `B ⊗[A] A` are those of `B`, through `B ⊗[A] A ≅ B`. -/
noncomputable def weilRestrictionUnitsBasePointsEquiv :
    (weilRestrictionSubfunctor A B (unitsSubfunctor B)).toFunctor.obj
        (op (op (CommAlgCat.of A A))) ≃ Bˣ where
  toFun x := (((mem_unitsSubfunctor_iff _).1
    ((mem_weilRestrictionSubfunctor_obj_iff _ _).1 x.property)).map
      (Algebra.TensorProduct.rid A B B)).unit
  invFun b := ⟨(Algebra.TensorProduct.rid A B B).symm b,
    (mem_weilRestrictionSubfunctor_obj_iff _ _).2 ((mem_unitsSubfunctor_iff _).2
      (b.isUnit.map (Algebra.TensorProduct.rid A B B).symm))⟩
  left_inv x := Subtype.ext ((Algebra.TensorProduct.rid A B B).symm_apply_apply x.val)
  right_inv b := Units.ext ((Algebra.TensorProduct.rid A B B).apply_symm_apply b)

/-- The unit of `B` attached to an `A`-point `x` of the Weil restriction of `𝔾_m` is the image
of `x` under `B ⊗[A] A ≅ B`. -/
@[simp]
lemma coe_weilRestrictionUnitsBasePointsEquiv_apply
    (x : (weilRestrictionSubfunctor A B (unitsSubfunctor B)).toFunctor.obj
      (op (op (CommAlgCat.of A A)))) :
    (weilRestrictionUnitsBasePointsEquiv A B x : B) = Algebra.TensorProduct.rid A B B x.val :=
  IsUnit.unit_spec _

section Closed

open Submodule in
variable {A B} in
/-- **Closed conditions descend along a projective algebra.** For `B` projective over `A` and an
ideal `I` of `B ⊗[A] T`, there is an ideal `J` of `T`, the content of `I`, such that a map
`φ : T → T'` of `A`-algebras kills `J` exactly when `B ⊗ φ` kills `I`. -/
theorem exists_ideal_forall_tensorProduct_map_eq_zero_iff [Module.Projective A B] {T : Type*}
    [CommRing T] [Algebra A T] (I : Ideal (B ⊗[A] T)) :
    ∃ J : Ideal T, ∀ {T' : Type*} [CommRing T'] [Algebra A T'] (φ : T →ₐ[A] T'),
      (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔ ∀ t ∈ J, φ t = 0 := by
  let e := Algebra.TensorProduct.comm A T B
  let N : Submodule T (T ⊗[A] B) := (I.comap e.toAlgHom).restrictScalars T
  refine ⟨N.minorsIdeal 1, fun {T'} _ _ φ ↦ ?_⟩
  let : Algebra T T' := φ.toRingHom.toAlgebra
  have : IsScalarTower A T T' := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let f : T ⊗[A] B →ₗ[T] T' ⊗[A] B :=
    TensorProduct.AlgebraTensorModule.map (Algebra.linearMap T T') LinearMap.id
  have hc : IsBaseChange T' ((f : T ⊗[A] B →ₗ[A] T' ⊗[A] B) ∘ₗ TensorProduct.mk A T B 1) := by
    convert TensorProduct.isBaseChange A B T' using 1
    ext b
    simp [f]
  have hbc := (IsBaseChange.of_comp (TensorProduct.isBaseChange A B T) hc)
    |>.minorsIdeal_one_le_ker_iff (N := N)
  have hfe (x : T ⊗[A] B) : Algebra.TensorProduct.comm A T' B (f x) =
      Algebra.TensorProduct.map (AlgHom.id B B) φ (e x) := by
    induction x with
    | tmul t b => simp [f, e, RingHom.algebraMap_toAlgebra]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h1 : (∀ a ∈ I, Algebra.TensorProduct.map (AlgHom.id B B) φ a = 0) ↔
      ∀ x ∈ N, f x = 0 := by
    refine ⟨fun h x hx ↦ ?_, fun h a ha ↦ ?_⟩
    · rw [← EmbeddingLike.map_eq_zero_iff (f := Algebra.TensorProduct.comm A T' B), hfe]
      exact h _ (by simpa [N] using hx)
    · obtain ⟨x, rfl⟩ := e.surjective a
      rw [← hfe, EmbeddingLike.map_eq_zero_iff]
      exact h x (by simpa [N] using ha)
  have h2 : N.minorsIdeal 1 ≤ RingHom.ker (algebraMap T T') ↔ ∀ t ∈ N.minorsIdeal 1, φ t = 0 :=
    ⟨fun h t ht ↦ RingHom.mem_ker.1 (h ht), fun h t ht ↦ RingHom.mem_ker.2 (h t ht)⟩
  exact h1.trans (hbc.symm.trans h2)

variable {A B} in
/-- For `B` projective over `A`, the Weil restriction of a closed subfunctor is closed: at a
point `x ∈ F(B ⊗[A] T)` where `G` is `V(I)`, its Weil restriction is `V(J)` for the content `J`
of `I` (`exists_ideal_forall_tensorProduct_map_eq_zero_iff`). -/
theorem IsClosedSubfunctor.weilRestrictionSubfunctor [Module.Projective A B]
    {F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F} (hG : IsClosedSubfunctor G) :
    IsClosedSubfunctor (weilRestrictionSubfunctor A B G) := by
  rw [isClosedSubfunctor_iff]
  intro T x
  obtain ⟨I, hI⟩ :=
    (isClosedSubfunctor_iff G).1 hG ((CommAlgCat.extendScalars.{u, u, u} A B).obj T) x
  obtain ⟨J, hJ⟩ := exists_ideal_forall_tensorProduct_map_eq_zero_iff (A := A) (B := B) I
  refine ⟨J, fun T' φ ↦ ?_⟩
  rw [mem_weilRestrictionSubfunctor_obj_iff]
  exact (hI _ ((CommAlgCat.extendScalars.{u, u, u} A B).map φ)).trans (hJ φ.hom)

end Closed

end Basic

section DualNumber

variable (A : Type u) [CommRing A]

/-- A point `t = t₀ + t₁ε` of the Weil restriction of the affine line is a unit exactly when
`t₀` is. -/
lemma isUnit_dualNumberAffineLineHomEquiv_apply_X_iff (T : Type*) [CommRing T] [Algebra A T]
    (g : MvPolynomial (Fin 2) A →ₐ[A] T) :
    IsUnit (dualNumberAffineLineHomEquiv A T g Polynomial.X) ↔
      IsUnit (g (MvPolynomial.X 0)) := by
  rw [dualNumberAffineLineHomEquiv_apply_X, ← (MulEquiv.isUnit_map
    ((Algebra.TensorProduct.comm A A[ε] T).trans
      (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).toMulEquiv),
    TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp

/-- Along `A → A[ε]`, the Weil restriction of the open subfunctor `D(t)` of the affine line
`h_{A[ε][X]}` is the open subfunctor `D(t₀)` of the affine plane `h_{A[X₀, X₁]}`, pulled back
along `weilRestrictionDualNumberAffineLineIso`. -/
theorem weilRestrictionSubfunctor_openSubfunctor_X :
    weilRestrictionSubfunctor A A[ε]
        (openSubfunctor (CommAlgCat.of A[ε] A[ε][X]) (Ideal.span {Polynomial.X})) =
      (openSubfunctor (CommAlgCat.of A (MvPolynomial (Fin 2) A))
        (Ideal.span {MvPolynomial.X 0})).preimage
          (weilRestrictionDualNumberAffineLineIso A).hom := by
  ext T f
  induction T using Opposite.rec with | op T => ?_
  induction T using Opposite.rec with | op T => ?_
  rw [mem_weilRestrictionSubfunctor_obj_iff, Subfunctor.preimage_obj, Set.mem_preimage]
  change f.unop.op ∈ (openSubfunctor _ _).obj
      (op (op ((CommAlgCat.extendScalars.{u, u, u} A A[ε]).obj T))) ↔
    ((weilRestrictionDualNumberAffineLineIso A).hom.app (op (op T)) f).unop.op ∈
      (openSubfunctor _ _).obj (op (op T))
  rw [mem_openSubfunctor_span_singleton_iff, mem_openSubfunctor_span_singleton_iff,
    weilRestrictionDualNumberAffineLineIso_hom_app, dualNumberAffineLineHomEquiv_symm_apply_X_zero,
    ← TrivSqZeroExt.isUnit_iff_isUnit_fst, ← AlgEquiv.trans_apply]
  exact (MulEquiv.isUnit_map ((Algebra.TensorProduct.comm A A[ε] T).trans
    (TauCeti.dualNumberAlgebraTensorAlgEquiv A A T)).toMulEquiv).symm

end DualNumber

end TauCeti.FunctorOfPoints
