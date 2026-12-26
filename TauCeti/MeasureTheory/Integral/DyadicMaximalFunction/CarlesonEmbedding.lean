/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.DyadicMaximalFunction.StrongType
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Carleson

/-!
# The dyadic Carleson embedding theorem

Let `a_Q ≥ 0` be weights on the dyadic cubes of `ℝⁿ = ι → ℝ` that satisfy the Carleson packing
condition `∑_{Q' ⊆ Q} a_{Q'} ≤ A |Q|` for every dyadic cube `Q`. Then the `ℓᵖ` norm, with weights
`a_Q`, of the averages of a function over the dyadic cubes is controlled by its `Lᵖ` norm.

## Main results

* `TauCeti.tsum_mul_setLAverage_enorm_rpow_le`: under this condition and for `1 < p < ∞`,
  `∑_Q a_Q (⨍_Q ‖f‖) ^ p ≤ (p / (p - 1)) ^ p A ∫ ‖f‖ ^ p`.
* `TauCeti.tsum_mul_enorm_setAverage_sq_le`: under this condition and for `g` with values in a real
  normed space, `∑_Q a_Q ‖⨍_Q g‖ ^ 2 ≤ 4 A ∫ ‖g‖ ^ 2`.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.2, for measures on the half-space.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι] {a : ℤ × (ι → ℤ) → ℝ≥0∞} {A : ℝ≥0∞}

/-- **The dyadic Carleson embedding theorem.** Let `a_Q ≥ 0` be weights on the dyadic cubes with
`∑_{Q' ⊆ Q} a_{Q'} ≤ A |Q|` for every dyadic cube `Q`. Then for every `1 < p < ∞` and every
function `f` on `ℝⁿ`, measurable or not,
`∑_Q a_Q (⨍_Q ‖f‖) ^ p ≤ (p / (p - 1)) ^ p A ∫ ‖f‖ ^ p`. -/
theorem tsum_mul_setLAverage_enorm_rpow_le {F : Type*} [ENorm F]
    (ha : ∀ k m, ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q ≤
      A * volume (dyadicCube k m)) (f : (ι → ℝ) → F) {p : ℝ} (hp : 1 < p) :
    ∑' q, a q * (⨍⁻ x in dyadicCube q.1 q.2, ‖f x‖ₑ) ^ p ≤
      ENNReal.ofReal (p / (p - 1)) ^ p * A * ∫⁻ x, ‖f x‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set μ := Measure.count.withDensity a
  let avg : ℤ × (ι → ℤ) → ℝ≥0∞ := fun q ↦ ⨍⁻ x in dyadicCube q.1 q.2, ‖f x‖ₑ
  have hlevel (t) : μ {q | t < avg q} ≤ (A • volume) {x | t < dyadicMaximalFunction f x} := by
    have hμ : μ {q | t < avg q} = ∑' q : {q | t < avg q}, a q := by
      rw [tsum_subtype, withDensity_apply _ .of_discrete, ← lintegral_indicator .of_discrete,
        lintegral_count]
    refine (hμ.trans_le (tsum_le_mul_volume_biUnion_dyadicCube ha _)).trans ?_
    rw [smul_apply, smul_eq_mul]
    gcongr
    refine iUnion₂_subset fun q hq x hx ↦ ?_
    rw [mem_ofPred_eq] at hq ⊢
    exact hq.trans_le (setLAverage_le_dyadicMaximalFunction f hx)
  calc ∑' q, a q * avg q ^ p = ∫⁻ q, avg q ^ p ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete, lintegral_count]
        simp only [Pi.mul_apply]
    _ ≤ _ := μ.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hp0
    _ ≤ ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          (A • volume) {x | ENNReal.ofReal t < dyadicMaximalFunction f x} *
            ENNReal.ofReal (t ^ (p - 1)) := by gcongr; exact hlevel _
    _ = A * ∫⁻ x, dyadicMaximalFunction f x ^ p := by
        rw [← lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul _
          (measurable_dyadicMaximalFunction f).aemeasurable hp0, lintegral_smul_measure,
          smul_eq_mul]
    _ ≤ _ := by
        rw [mul_comm _ A, mul_assoc]
        gcongr
        exact lintegral_dyadicMaximalFunction_rpow_le f hp

/-- **The `L²` dyadic Carleson embedding theorem.** Let `a_Q ≥ 0` be weights on the dyadic cubes
with `∑_{Q' ⊆ Q} a_{Q'} ≤ A |Q|` for every dyadic cube `Q`. Then for every function `g` on `ℝⁿ`
with values in a real normed space, `∑_Q a_Q ‖⨍_Q g‖ ^ 2 ≤ 4 A ∫ ‖g‖ ^ 2`. -/
theorem tsum_mul_enorm_setAverage_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ha : ∀ k m, ∑' q : {q : ℤ × (ι → ℤ) | dyadicCube q.1 q.2 ⊆ dyadicCube k m}, a q ≤
      A * volume (dyadicCube k m)) (g : (ι → ℝ) → E) :
    ∑' q, a q * ‖⨍ x in dyadicCube q.1 q.2, g x‖ₑ ^ 2 ≤ 4 * A * ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have h := tsum_mul_setLAverage_enorm_rpow_le ha g one_lt_two
  have hc : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by rw [ENNReal.rpow_two]; norm_num
  simp only [hc, ENNReal.rpow_two] at h
  exact (tsum_le_tsum fun q ↦ by gcongr; exact enorm_setAverage_le_setLAverage _ _ _).trans h

end TauCeti
