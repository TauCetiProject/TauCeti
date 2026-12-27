/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.SisterCeline

/-!
# Checks for Sister Celine's theorem

The `n`- and `k`-weights of the binomial data `n! / (k! (n - k)!)` are both `2`, so Sister Celine's
theorem allows `I = 5` shifts in `k` and `J = 20` shifts in `n`. Data without factorials have
weights `0`. For `n! / (k - n)!` the `n`-weight is `2`, although the signed sum of the
coefficients of `n` is `0`: the weights add absolute values. Pascal's rule
`C(n + 1, k + 1) - C(n, k + 1) - C(n, k) = 0` is an annihilator of the binomial data with
`I = J = 1`, read off from the shift ratios `ρ(j, i) = F(n + j, k + i) / F(n, k)`.
-/

open MvPolynomial

namespace TauCeti.SisterCelineChecks

open ProperHypergeometricTerm

/-- The `n`-weight of the binomial data is `2`, from `(1, 0, 0)` and `(1, -1, 0)`. -/
example :
    (⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩ : ProperHypergeometricTerm ℚ).nWeight = 2 := by
  simp [nWeight_def]

/-- The `k`-weight of the binomial data is `2`, from `(0, 1, 0)` and `(1, -1, 0)`. -/
example :
    (⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩ : ProperHypergeometricTerm ℚ).kWeight = 2 := by
  simp [kWeight_def]

/-- For the binomial data, Sister Celine's theorem allows `I = 5` and `J = 20`. -/
example :
    let F : ProperHypergeometricTerm ℚ := ⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩
    2 * F.nWeight + 1 = 5 ∧ F.poly.degreeOf 1 + 2 * F.kWeight * (2 * F.nWeight + 1) = 20 := by
  simp [nWeight_def, kWeight_def]

/-- Data without factorials have weights `0`. -/
example (P : MvPolynomial (Fin 2) ℚ) (z : ℚ) :
    (⟨P, 0, 0, z⟩ : ProperHypergeometricTerm ℚ).nWeight = 0 ∧
      (⟨P, 0, 0, z⟩ : ProperHypergeometricTerm ℚ).kWeight = 0 := by
  simp [nWeight_def, kWeight_def]

/-- For `n! / (k - n)!` the `n`-weight is `2`, with absolute values, and the `k`-weight is `1`. -/
example :
    (⟨1, {(1, 0, 0)}, {(-1, 1, 0)}, 1⟩ : ProperHypergeometricTerm ℚ).nWeight = 2 ∧
      (⟨1, {(1, 0, 0)}, {(-1, 1, 0)}, 1⟩ : ProperHypergeometricTerm ℚ).kWeight = 1 := by
  simp [nWeight_def, kWeight_def]

/-- Pascal's rule `C(n + 1, k + 1) - C(n, k + 1) - C(n, k) = 0` as an annihilator of the binomial
data: `ρ(1, 1) - ρ(0, 1) - ρ(0, 0) = 0`. -/
example :
    let F : ProperHypergeometricTerm ℚ := ⟨1, {(1, 0, 0)}, {(0, 1, 0), (1, -1, 0)}, 1⟩
    F.shiftRatio 1 1 - F.shiftRatio 0 1 - F.shiftRatio 0 0 = 0 := by
  have hk : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFunc₂ ℚ) (X 1 + 1) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h
    simpa using congrArg (eval ![0, 0]) h
  simp only [shiftRatio_def, factorialShiftRatio_def, linearForm_def]
  simp only [map_add, map_one] at hk
  simp
  field_simp
  ring

end TauCeti.SisterCelineChecks
