/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Scalar
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced

/-!
# The twist of the reversed braiding

A pivotal structure on a braided rigid category gives a twist `θ`. With the same pivotal structure,
the reversed braiding `(β_{Y,X})⁻¹ : X ⊗ Y ≅ Y ⊗ X` gives another twist. Its component at `X` is
the right adjoint mate of the inverse of `θ_{Xᘁ}`, an endomorphism of `Xᘁᘁ`, transported to `X`
along the pivotal isomorphism (`TauCeti.balancedOfBraidedPivotal_reverseBraiding_twist_hom_app`).
The new twist is the inverse of `θ` exactly when `θ` is ribbon.

## Main results

* `TauCeti.reverseBraiding_twist_hom_app_eq_iff`: the twist of the reversed braiding at `X` is the
  inverse of `θ_X` if and only if `θ_{Xᘁ}` is the mate of `θ_X`.
* `TauCeti.reverseBraiding_twist_eq_symm_iff_ribbonCategory`: the twist of the reversed braiding is
  the inverse twist if and only if the twist is ribbon.
* `TauCeti.ribbonCategory_reverseBraiding`: the twist of the reversed braiding is then ribbon too.
* `TauCeti.twistScalar_reverseBraiding`: on an object whose endomorphisms are exactly the scalars,
  reversing the braiding replaces the scalar of a ribbon twist by its inverse.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.1.4
  and (8.3), p. 195, for the reversed braiding, and §8.10 for twists.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [PivotalCategory C]

/-- For a fixed pivotal structure, the twist of the reversed braiding at `X` is the inverse of the
twist at `X` if and only if the twist at `Xᘁ` is the mate of the twist at `X`. -/
theorem reverseBraiding_twist_hom_app_eq_iff (X : C) :
    (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.hom.app X =
        (balancedOfBraidedPivotal C).twist.inv.app X ↔
      (balancedOfBraidedPivotal C).twist.hom.app (Xᘁ : C) =
        ((balancedOfBraidedPivotal C).twist.hom.app X)ᘁ := by
  have h : (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.hom.app X =
        (balancedOfBraidedPivotal C).twist.inv.app X ↔
      (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.inv.app X =
        (balancedOfBraidedPivotal C).twist.hom.app X :=
    (Iso.inv_eq_inv ((@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist.app X)
      ((balancedOfBraidedPivotal C).twist.app X).symm).symm
  rw [h, balancedOfBraidedPivotal_reverseBraiding_twist_inv_app, ← Category.assoc,
    Iso.comp_inv_eq, ← Iso.eq_inv_comp]
  refine Iff.trans ?_ rightAdjointMate_injective.eq_iff
  rw [rightAdjointMate_rightAdjointMate]
  -- The two sides differ only in that `X` is written `(𝟭 C).obj X` in the type of the twist.
  rfl

/-- For a fixed pivotal structure, the twist of the reversed braiding is the inverse of the twist
if and only if the twist is ribbon. -/
theorem reverseBraiding_twist_eq_symm_iff_ribbonCategory :
    (@balancedOfBraidedPivotal C _ _ (reverseBraiding C) _ _).twist =
        (balancedOfBraidedPivotal C).twist.symm ↔
      (letI := balancedOfBraidedPivotal C; RibbonCategory C) := by
  let := balancedOfBraidedPivotal C
  refine ⟨fun h ↦ ⟨fun X ↦ (reverseBraiding_twist_hom_app_eq_iff X).mp ?_⟩, fun h ↦ ?_⟩
  · rw [h, Iso.symm_hom]
  · ext X
    exact (reverseBraiding_twist_hom_app_eq_iff X).mpr (h.twist_rightDual X)

/-- If the twist of a braided pivotal category is ribbon, then so is the twist of the reversed
braiding with the same pivotal structure. -/
theorem ribbonCategory_reverseBraiding
    (h : letI := balancedOfBraidedPivotal C; RibbonCategory C) :
    letI := reverseBraiding C
    letI := balancedOfBraidedPivotal C
    RibbonCategory C := by
  refine (@reverseBraiding_twist_eq_symm_iff_ribbonCategory C _ _ (reverseBraiding C) _ _).mp ?_
  -- Reversing the braiding twice gives the original braiding.
  have hr : @reverseBraiding C _ _ (reverseBraiding C) = ‹BraidedCategory C› := rfl
  rw [hr, reverseBraiding_twist_eq_symm_iff_ribbonCategory.mpr h, Iso.symm_symm_eq]

/-- **The scalars of the twist of the reversed braiding.** Fix a pivotal structure, and let `X` be
an object whose endomorphisms are exactly the scalars, so that the twist at `X` is a scalar `θ_X`.
If the twist at `Xᘁ` is the mate of the twist at `X`, then reversing the braiding replaces `θ_X` by
`θ_X⁻¹`. If the twist is ribbon, the condition on the mate holds for every object, by
`TauCeti.RibbonCategory.twist_rightDual`, but the condition on the endomorphisms is still needed. -/
theorem twistScalar_reverseBraiding {R : Type w} [CommSemiring R] [Preadditive C] [Linear R C]
    {X : C} (h : (balancedOfBraidedPivotal C).twist.hom.app (Xᘁ : C) =
      ((balancedOfBraidedPivotal C).twist.hom.app X)ᘁ)
    (hX : Function.Bijective (algebraMap R (End X))) :
    (letI := reverseBraiding C; letI := balancedOfBraidedPivotal C;
      BalancedCategory.twistScalar hX) =
    (letI := balancedOfBraidedPivotal C; BalancedCategory.twistScalar hX)⁻¹ := by
  rw [@BalancedCategory.twistScalar_eq_iff R _ C _ _ _ _ (reverseBraiding C),
    (reverseBraiding_twist_hom_app_eq_iff X).mpr h]
  exact @BalancedCategory.twist_inv_app_eq_twistScalar_inv_smul R _ C _ _ _ _ _
    (balancedOfBraidedPivotal C) X hX

end TauCeti
