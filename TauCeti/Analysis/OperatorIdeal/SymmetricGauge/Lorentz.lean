/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Lp
public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Weighted

/-!
# The Lorentz gauges

For a real exponent `p ≥ 1` the weights `(j + 1) ^ (1 / p - 1)` are antitone with first term `1`.
Their weighted symmetric gauge (`TauCeti.SymmetricGauge.weightedGauge`) is the **Lorentz gauge**
`TauCeti.SymmetricGauge.lorentzGauge p`, whose operator ideal is the Lorentz ideal `L^(p,1)`. The
Lorentz gauges decrease as `p` grows, and at `p = 1` every weight is `1`, so the Lorentz gauge is
the `ℓ¹` gauge (`lorentzGauge_one`).

## Main definitions

* `TauCeti.SymmetricGauge.lorentzGauge`: the Lorentz gauge `∑ⱼ (j + 1) ^ (1 / p - 1) * a*ⱼ`.

## Main results

* `TauCeti.SymmetricGauge.extend_lorentzGauge`: on antitone sequences the extended Lorentz gauge
  is the weighted series.
* `TauCeti.SymmetricGauge.lorentzGauge_le_of_le`,
  `TauCeti.SymmetricGauge.extend_lorentzGauge_le_of_le`: the Lorentz gauges decrease in `p`.
* `TauCeti.SymmetricGauge.lorentzGauge_one`: the Lorentz gauge at `p = 1` is the `ℓ¹` gauge.

## References

* D. Voiculescu, *Some results on norm-ideal perturbations of Hilbert space operators*,
  J. Operator Theory 2 (1979), §1, for the ideals `L^(p,1)`.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti.SymmetricGauge

/-! ### The Lorentz gauges -/

/-- The Lorentz weights `(j + 1) ^ (1 / p - 1)` are antitone for `p ≥ 1`. -/
theorem antitone_lorentzWeight {p : ℝ} (hp : 1 ≤ p) :
    Antitone fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1) := fun i j hij ↦
  NNReal.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (sub_nonpos.2 (div_le_one_of_le₀ hp (zero_le_one.trans hp)))

/-- The Lorentz weights decrease in the exponent: for `1 ≤ p ≤ q`,
`(j + 1) ^ (1 / q - 1) ≤ (j + 1) ^ (1 / p - 1)`. -/
theorem lorentzWeight_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (j : ℕ) :
    ((j : ℝ≥0) + 1) ^ (1 / q - 1) ≤ ((j : ℝ≥0) + 1) ^ (1 / p - 1) :=
  -- The base `j + 1` is at least `1` and the exponent `1 / q - 1` is at most `1 / p - 1`.
  NNReal.rpow_le_rpow_of_exponent_le (by simp) (by gcongr)

/-- The **Lorentz gauge** of a real exponent `p ≥ 1`: the weighted symmetric gauge of the weights
`(j + 1) ^ (1 / p - 1)`, so that `a ↦ ∑ⱼ (j + 1) ^ (1 / p - 1) * a*ⱼ`. Applied to approximation
numbers it gives the norm of the Lorentz ideal `L^(p,1)`. -/
noncomputable def lorentzGauge (p : ℝ) (hp : 1 ≤ p) : SymmetricGauge :=
  weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1)) (antitone_lorentzWeight hp) (by simp)

/-- The Lorentz gauge is the weighted gauge of the Lorentz weights `(j + 1) ^ (1 / p - 1)`. -/
theorem lorentzGauge_def (p : ℝ) (hp : 1 ≤ p) :
    lorentzGauge p hp = weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1))
      (antitone_lorentzWeight hp) (by simp) := (rfl)

/-- The Lorentz gauge is the supremum over permutations `σ` of `ℕ` of the weighted sums
`∑ₙ (σ n + 1) ^ (1 / p - 1) * a n`. -/
theorem lorentzGauge_apply (p : ℝ) (hp : 1 ≤ p) (a : ℕ →₀ ℝ≥0) :
    lorentzGauge p hp a =
      ⨆ σ : Equiv.Perm ℕ, a.sum fun n x ↦ (((σ n : ℕ) : ℝ≥0) + 1) ^ (1 / p - 1) * x :=
  weightedGauge_apply _ _ a

/-- **The Lorentz gauge of an antitone sequence** is the series
`∑' j, (j + 1) ^ (1 / p - 1) * a j`, including when it is infinite. -/
theorem extend_lorentzGauge (p : ℝ) (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞} (ha : Antitone a) :
    (lorentzGauge p hp).extend a = ∑' j : ℕ, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a j :=
  extend_weightedGauge _ _ ha

/-- **The Lorentz gauges decrease in the exponent.** For `1 ≤ p ≤ q`, the Lorentz `q` gauge of a
finitely supported sequence is at most its Lorentz `p` gauge. -/
theorem lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ →₀ ℝ≥0) : lorentzGauge q hq a ≤ lorentzGauge p hp a :=
  weightedGauge_mono _ _ _ _ (lorentzWeight_le_of_le hp hpq) a

/-- **The extended Lorentz gauges decrease in the exponent.** For `1 ≤ p ≤ q` and every sequence
`a`, the extended Lorentz `q` gauge of `a` is at most its extended Lorentz `p` gauge. -/
theorem extend_lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ → ℝ≥0∞) : (lorentzGauge q hq).extend a ≤ (lorentzGauge p hp).extend a :=
  extend_weightedGauge_mono _ _ _ _ (lorentzWeight_le_of_le hp hpq) a

/-- **The Lorentz gauge at `p = 1` is the `ℓ¹` gauge**: every Lorentz weight equals `1`. -/
theorem lorentzGauge_one : lorentzGauge 1 le_rfl = lpGauge 1 le_rfl := by
  ext a
  rw [lorentzGauge_apply, lpGauge_apply]
  simp only [div_one, sub_self, NNReal.rpow_zero, one_mul, NNReal.rpow_one, ciSup_const]

end TauCeti.SymmetricGauge
