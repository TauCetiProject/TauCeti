/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Basic

/-!
# Algebraic and continuity laws of the coefficient action on C⋆-modules

The inner-product axioms force the given coefficient action to be additive, associative,
and compatible with complex scalars. For a right Hilbert `B`-module, take `A = Bᵐᵒᵖ`:
then associativity of the left `A`-action gives the usual right-action law.

The structures here are reducible non-instances, preserving the caller's existing `SMul A E`.
Install them locally, for example with `letI := CStarModule.module A E` when `A` is unital,
to use the ordinary module laws. For nonunital coefficients, use `distribSMul`,
`smulWithZero`, and `semigroupAction`, together with `add_smul`, `neg_smul`, `sub_smul`,
and `sum_smul`. Keeping these structures explicit avoids a typeclass-search cycle through
the action required by `CStarModule` itself.
Neither completeness nor the analytic C⋆-algebra axioms are needed for these algebraic laws.

`CStarModule.coeffLSMul` packages the coefficient action as a complex bilinear map.
For a right module, `CStarModule.rightAction` precomposes it with the opposite map.

Over a (possibly nonunital) C⋆-algebra `A`, combining the algebraic laws with the norm bound
`CStarModule.norm_smul_le` packages scalar multiplication by `a : A` as a bounded `ℂ`-linear
operator `CStarModule.smulCLM` of operator norm at most `‖a‖` (`CStarModule.norm_smulCLM_le`),
giving continuity of the coefficient action (`CStarModule.continuousConstSMul`).

## References

* Iain Raeburn and Dana P. Williams, *Morita Equivalence and Continuous-Trace C⋆-Algebras*,
  Chapter 2.
* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

namespace CStarModule

section NonUnital

variable (A E : Type*) [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E]
  [CStarModule A E]

/-- The given coefficient action preserves vector addition and zero. -/
abbrev distribSMul : DistribSMul A E where
  smul := (· • ·)
  smul_zero a := by
    apply ext_inner_left (A := A)
    intro y
    simp
  smul_add a x y := by
    apply ext_inner_left (A := A)
    intro z
    simp [mul_add]

/-- Zero coefficients act by zero, also for nonunital coefficient rings. -/
abbrev smulWithZero : SMulWithZero A E where
  toSMulZeroClass := (distribSMul A E).toSMulZeroClass
  zero_smul x := by
    apply ext_inner_left (A := A)
    intro y
    simp

/-- The given coefficient action is associative, also for nonunital coefficient rings. -/
abbrev semigroupAction : SemigroupAction A E where
  smul := (· • ·)
  mul_smul a b x := by
    apply ext_inner_left (A := A)
    intro y
    simp [mul_assoc]

variable {A E}

/-- The action is additive in the coefficient, without requiring a unit. -/
protected theorem add_smul (a b : A) (x : E) : (a + b) • x = a • x + b • x := by
  apply ext_inner_left (A := A)
  intro y
  simp [add_mul]

/-- Negating a coefficient negates its action, without requiring a unit. -/
protected theorem neg_smul (a : A) (x : E) : (-a) • x = -(a • x) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← CStarModule.add_smul, neg_add_cancel]
  exact (smulWithZero A E).zero_smul x

/-- The action commutes with negation of vectors, without requiring a unit. -/
protected theorem smul_neg (a : A) (x : E) : a • (-x) = -(a • x) :=
  @smul_neg _ _ _ (distribSMul A E) a x

/-- The action preserves coefficient subtraction, without requiring a unit. -/
protected theorem sub_smul (a b : A) (x : E) : (a - b) • x = a • x - b • x := by
  rw [sub_eq_add_neg, CStarModule.add_smul, CStarModule.neg_smul, sub_eq_add_neg]

/-- Finite sums of coefficients act by the sum of their actions, without requiring a unit. -/
protected theorem sum_smul {ι : Type*} (s : Finset ι) (a : ι → A) (x : E) :
    (∑ i ∈ s, a i) • x = ∑ i ∈ s, a i • x := by
  let f : A →+ E :=
    { toFun := (· • x)
      map_zero' := (smulWithZero A E).zero_smul x
      map_add' := fun a b => CStarModule.add_smul a b x }
  exact map_sum f a s

variable (A E)

/-- Complex scaling of a coefficient agrees with successive actions on the module. -/
theorem isScalarTower [IsScalarTower ℂ A A] : IsScalarTower ℂ A E where
  smul_assoc c a x := by
    apply ext_inner_left (A := A)
    intro y
    simp [smul_mul_assoc]

/-- The coefficient action commutes with complex scaling of vectors.
After installing this class locally, `letI := SMulCommClass.symm ℂ A E` supplies the
reverse class for consumers such as linear action maps and pointwise submodule actions. -/
theorem smulCommClass [SMulCommClass ℂ A A] : SMulCommClass ℂ A E where
  smul_comm c a x := by
    apply ext_inner_left (A := A)
    intro y
    simp [mul_smul_comm]

variable [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]

/-- The coefficient action `(a, x) ↦ a • x` as a complex bilinear map. -/
noncomputable def coeffLSMul : A →ₗ[ℂ] E →ₗ[ℂ] E where
  toFun a :=
    { toFun := (a • ·)
      map_add' := (distribSMul A E).smul_add a
      map_smul' := fun c x => ((smulCommClass A E).smul_comm c a x).symm }
  map_add' a b := LinearMap.ext fun x => CStarModule.add_smul a b x
  map_smul' c a := LinearMap.ext fun x => (isScalarTower A E).smul_assoc c a x

@[simp] theorem coeffLSMul_apply (a : A) (x : E) : coeffLSMul A E a x = a • x := (rfl)

end NonUnital

/-- Over a unital coefficient ring, the given action is an ordinary module structure.
This reducible non-instance retains the caller's scalar multiplication. -/
abbrev module (A E : Type*) [Ring A] [StarRing A] [Module ℂ A]
    [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E]
    [CStarModule A E] : Module A E where
  toSMul := inferInstance
  mul_smul := (semigroupAction A E).mul_smul
  one_smul x := by
    apply ext_inner_left (A := A)
    intro y
    simp
  smul_zero := (distribSMul A E).smul_zero
  smul_add := (distribSMul A E).smul_add
  add_smul := CStarModule.add_smul
  zero_smul := (smulWithZero A E).zero_smul

section RightAction

open MulOpposite

variable (B E : Type*) [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B]
  [Norm Bᵐᵒᵖ] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [AddCommGroup E] [Module ℂ E] [SMul Bᵐᵒᵖ E] [Norm E] [CStarModule Bᵐᵒᵖ E]

/-- The right action of `B` on a right Hilbert `B`-module `E`, bilinear in `b` and `x`. -/
noncomputable def rightAction : B →ₗ[ℂ] E →ₗ[ℂ] E :=
  coeffLSMul Bᵐᵒᵖ E ∘ₗ (opLinearEquiv ℂ).toLinearMap

@[simp]
theorem rightAction_apply (b : B) (x : E) : rightAction B E b x = op b • x := (rfl)

end RightAction

section SmulCLM

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Scalar multiplication by `a : A` on a Hilbert `A`-module `E` as a continuous `ℂ`-linear map,
with operator norm at most `‖a‖`. -/
noncomputable def smulCLM (a : A) : E →L[ℂ] E :=
  (coeffLSMul A E a).mkContinuous ‖a‖ fun x => CStarModule.norm_smul_le a x

@[simp]
theorem smulCLM_apply (a : A) (x : E) : smulCLM a x = a • x :=
  (rfl)

theorem norm_smulCLM_le (a : A) : ‖smulCLM (E := E) a‖ ≤ ‖a‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg a) _

variable (A E) in
/-- Coefficient multiplication on a Hilbert `A`-module is continuous in the module variable. -/
theorem continuousConstSMul : ContinuousConstSMul A E where
  continuous_const_smul a := (smulCLM (E := E) a).continuous

end SmulCLM

end CStarModule
