/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.Algebra

/-!
# Local normalization of the weighted adjoint equation

The coefficient form of the normalized weighted adjoint and the raw adjoint have equivalent
vanishing conditions near a point of analyticity.
-/

public section

open Complex UpperHalfPlane Derivative Filter
open scoped Manifold Matrix MatrixGroups Topology

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-- Pointwise equivalence of the raw and normalized adjoint equations for a local representative. -/
theorem ChangingSerreOperator.weightedAdjoint_eq_zero_iff_coefficients_local {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (k : ℂ) {z : ℍ → ℂ} {x : ℍ}
    (hL : ∀ l, MDiff (L l)) (hz : AnalyticAt ℂ (z ∘ ofComplex) (x : ℂ)) :
    ChangingSerreOperator.weightedAdjoint L k z x = 0 ↔
      (∑ j : Fin (s + 1), ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
        𝒟 (weightedAdjointWeight s k) j z) x = 0 := by
  rw [← ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients_local L k hL hz]
  rw [ChangingSerreOperator.normalizedWeightedAdjoint_eq_sign_smul]
  have hsign : (-1 : ℂ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hsign, false_or]

end

end ModularForm
