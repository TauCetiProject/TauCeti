/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Monoid
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct

/-!
# Additivity of the Abel map

For relative effective Cartier divisors, addition multiplies ideal sheaves. The ideal sheaf
of the sum is the tensor product of the individual ideal sheaves, so the Abel map sends the
sum to the product of their classes in the relative Picard presheaf. This identifies the
group law that the Abel maps from symmetric powers must respect.

The construction follows Kleiman, *The Picard scheme*, Section 9.3, and the Stacks Project,
*Divisors*, Section "Effective Cartier divisors".
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The empty divisor is the unit of the monoid of relative effective Cartier divisors, and its
class is trivial. -/
@[simp]
theorem divisorBundleClass_one (T : (Over S)ᵒᵖ) :
    divisorBundleClass f (1 : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) = 1 :=
  divisorBundleClass_top f T

/-- The class of `𝒪(D + E)` is the product of the classes of `𝒪(D)` and `𝒪(E)`. The sum of
divisors is written multiplicatively, as the product of their ideal sheaves. -/
@[simp]
theorem divisorBundleClass_mul {T : (Over S)ᵒᵖ}
    (D E : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    divisorBundleClass f (D * E) = divisorBundleClass f D * divisorBundleClass f E := by
  have hD := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp D.property).isEffectiveCartier
  have hE := ((mem_relativeEffectiveCartierSubfunctor_obj_iff f).mp E.property).isEffectiveCartier
  rw [divisorBundleClass_def, divisorBundleClass_def, divisorBundleClass_def, ← mul_inv,
    ← LineBundleClass.mk_toInvertibleSheaf_mul hD hE]

/-- The Abel map sends a sum of relative effective Cartier divisors to the tensor product of
their line-bundle classes in the relative Picard presheaf. -/
theorem abelMap_app_mul (T : (Over S)ᵒᵖ)
    (D E : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    (abelMap f).app T (ULift.up (D * E)) =
      (abelMap f).app T (ULift.up D) * (abelMap f).app T (ULift.up E) := by
  rw [abelMap_app_apply, abelMap_app_apply, abelMap_app_apply, divisorBundleClass_mul]
  exact QuotientGroup.mk_mul _ _ _

/-- At every base change, the Abel map is a monoid homomorphism from effective Cartier divisors
under addition to the relative Picard group under tensor product. -/
def abelMapMonoidHom (T : (Over S)ᵒᵖ) :
    (relativeEffectiveCartierSubfunctor f).toFunctor.obj T →*
      (relativePicardPresheaf f).obj T where
  toFun D := (abelMap f).app T (ULift.up D)
  map_one' := by
    exact abelMap_app_top f T
  map_mul' D E := abelMap_app_mul f T D E

/-- The monoid homomorphism agrees pointwise with the Abel map. -/
lemma abelMapMonoidHom_apply (T : (Over S)ᵒᵖ)
    (D : (relativeEffectiveCartierSubfunctor f).toFunctor.obj T) :
    abelMapMonoidHom f T D = (abelMap f).app T (ULift.up D) := by
  unfold abelMapMonoidHom
  rfl

end

end TauCeti.AlgebraicGeometry
