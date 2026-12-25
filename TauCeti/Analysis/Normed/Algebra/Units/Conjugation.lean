/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Algebra.Unipotent

/-!
# Conjugation by units in the operator norm

`Units.conjCLM` is the continuous homomorphism that sends a unit `u` to the
operator `x ↦ u * x * u⁻¹`. The formula through `ContinuousLinearMap.mulLeftRight`
gives continuity in the operator norm without a finite dimension assumption.
Thus conjugating the values of a varying continuous linear map depends
continuously on both the unit and the map.
-/

public section

namespace Units

variable (𝕜 : Type*) {A : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedRing A] [NormedAlgebra 𝕜 A]

/-- Conjugation as a continuous monoid homomorphism into the algebra of bounded operators. -/
noncomputable def conjCLM : Aˣ →ₜ* (A →L[𝕜] A) where
  toFun u := ContinuousLinearMap.mulLeftRight 𝕜 A u.val u.inv
  map_one' := by
    ext x
    change 1 * x * 1 = x
    rw [one_mul, mul_one]
  map_mul' u v := by
    ext x
    change u.val * v.val * x * (v.inv * u.inv) = u.val * (v.val * x * v.inv) * u.inv
    simp only [mul_assoc]
  continuous_toFun :=
    ((ContinuousLinearMap.mulLeftRight 𝕜 A).continuous.comp continuous_val).clm_apply
      continuous_coe_inv

@[simp]
theorem conjCLM_toLinearMap (u : Aˣ) :
    (conjCLM 𝕜 u).toLinearMap = conjLinear 𝕜 u := by
  ext x
  rw [conjLinear_apply]
  rfl

@[simp]
theorem conjCLM_apply (u : Aˣ) (x : A) : conjCLM 𝕜 u x = u.val * x * u.inv := by
  rfl

end Units

/-- Conjugating the output of a continuous family of bounded linear maps by a continuous
family of units gives a continuous family in the operator norm. -/
theorem Continuous.conjCLM_comp {𝕜 A E X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedRing A] [NormedAlgebra 𝕜 A] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace X] {u : X → Aˣ} {B : X → E →L[𝕜] A} (hu : Continuous u)
    (hB : Continuous B) : Continuous (fun x ↦ (Units.conjCLM 𝕜 (u x)).comp (B x)) :=
  ((Units.conjCLM 𝕜).continuous.comp hu).clm_comp hB
