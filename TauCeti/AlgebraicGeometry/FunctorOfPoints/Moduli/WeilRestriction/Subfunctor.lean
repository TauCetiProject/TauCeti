/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Moduli.WeilRestriction.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.CategoryTheory.Subfunctor.Basic
public import TauCeti.RingTheory.FittingIdeal.TensorProduct

/-!
# Weil restriction of subfunctors

The Weil restriction along `A → B` of a subfunctor `G` of a presheaf `F` on `(CommAlgCat B)ᵒᵖ`
is the subfunctor `T ↦ G(B ⊗[A] T)` of the Weil restriction of `F`, its restriction
`CategoryTheory.Subfunctor.whiskerLeft` along base change.

## Main declarations

* `TauCeti.FunctorOfPoints.weilRestrictionSubfunctor`: the Weil restriction of a subfunctor.
* `TauCeti.FunctorOfPoints.IsClosedSubfunctor.weilRestrictionSubfunctor`: for `B` projective
  over `A`, the Weil restriction of a closed subfunctor is closed. The proof describes it, where
  `G` is `V(I)` at a point of `F(B ⊗[A] T)`, by an ideal of `T` obtained from
  `Ideal.exists_forall_tensorProduct_map_eq_zero_iff` (the content of `I`).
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
    (weilRestrictionSubfunctor A B (unitsSubfunctor B)).obj
        (op (op (CommAlgCat.of A A))) ≃ Bˣ where
  -- a point of the Weil restriction of the affine line at `A` is, by `weilRestriction_obj` and
  -- `CommAlgCat.extendScalars_obj`, an element of `B ⊗[A] A`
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
    (x : (weilRestrictionSubfunctor A B (unitsSubfunctor B)).obj
      (op (op (CommAlgCat.of A A)))) :
    (weilRestrictionUnitsBasePointsEquiv A B x : B) = Algebra.TensorProduct.rid A B B x.val :=
  IsUnit.unit_spec _

/-- The `A`-point of the Weil restriction of `𝔾_m` attached to a unit `b` of `B` is the image
of `b` under `B ≅ B ⊗[A] A`. -/
@[simp]
lemma weilRestrictionUnitsBasePointsEquiv_symm_apply_coe (b : Bˣ) :
    ((weilRestrictionUnitsBasePointsEquiv A B).symm b).val =
      (Algebra.TensorProduct.rid A B B).symm b :=
  (rfl)

section Closed

variable {A B} in
/-- For `B` projective over `A`, the Weil restriction of a closed subfunctor is closed: where
`G` is `V(I)` at a point of `F(B ⊗[A] T)`, the Weil restriction is `V(J)` for an ideal `J` of
`T` as in `Ideal.exists_forall_tensorProduct_map_eq_zero_iff`. -/
theorem IsClosedSubfunctor.weilRestrictionSubfunctor [Module.Projective A B]
    {F : (CommAlgCat.{u} B)ᵒᵖᵒᵖ ⥤ Type u} {G : Subfunctor F} (hG : IsClosedSubfunctor G) :
    IsClosedSubfunctor (weilRestrictionSubfunctor A B G) := by
  rw [isClosedSubfunctor_iff]
  intro T x
  obtain ⟨I, hI⟩ :=
    (isClosedSubfunctor_iff G).1 hG ((CommAlgCat.extendScalars.{u, u, u} A B).obj T) x
  obtain ⟨J, hJ⟩ := Ideal.exists_forall_tensorProduct_map_eq_zero_iff (A := A) (B := B) I
  refine ⟨J, fun T' φ ↦ ?_⟩
  have h := hI _ ((CommAlgCat.extendScalars.{u, u, u} A B).map φ)
  rw [CommAlgCat.extendScalars_map_hom] at h
  rw [mem_weilRestrictionSubfunctor_obj_iff, weilRestriction_map]
  exact h.trans (hJ φ.hom)

end Closed

end Basic

section DualNumber

variable (A : Type u) [CommRing A]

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
  -- `f` and its image are points of `h_{A[ε][X]}` and `h_{A[X₀, X₁]}`, that is, opposites of
  -- algebra maps; `change` writes them as `φ.op`, the form `mem_openSubfunctor_span_singleton_iff`
  -- matches, which `rw` cannot do since the point types are Weil restrictions
  change f.unop.op ∈ (openSubfunctor _ _).obj
      (op (op ((CommAlgCat.extendScalars.{u, u, u} A A[ε]).obj T))) ↔
    ((weilRestrictionDualNumberAffineLineIso A).hom.app (op (op T)) f).unop.op ∈
      (openSubfunctor _ _).obj (op (op T))
  rw [mem_openSubfunctor_span_singleton_iff, mem_openSubfunctor_span_singleton_iff,
    weilRestrictionDualNumberAffineLineIso_hom_app,
    ← isUnit_dualNumberAffineLineHomEquiv_apply_X_iff, Equiv.apply_symm_apply]

end DualNumber

end TauCeti.FunctorOfPoints
