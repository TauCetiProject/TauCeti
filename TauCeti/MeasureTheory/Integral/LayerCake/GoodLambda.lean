/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Lebesgue.Supremum

/-!
# Good-`λ` inequalities on finite measure spaces

`TauCeti.lintegral_rpow_le_of_goodLambda` turns a good-`λ` inequality between two almost everywhere
measurable functions `M` and `B` with values in `[0, ∞]` into a bound of `∫ M ^ p` by `∫ B ^ p`,
provided that `∫ M ^ p` is finite. On a finite measure space this proviso is not needed if the
good-`λ` inequality compares the levels `θ t` and `t` with `1 ≤ θ`. The powers of the truncations
`min M n` have finite integrals, and `1 ≤ θ` ensures that the truncations satisfy the same good-`λ`
inequality.

If the good-`λ` inequality holds for `θ = 2` and every `δ`, with the factor `δ²`, then a suitable
choice of `δ` gives a constant which depends only on `p`.

## Main results

Here `M` and `B` are almost everywhere measurable and `p ≥ 0`.

* `AEMeasurable.lintegral_rpow_le_of_goodLambda_of_isFiniteMeasure`: for a finite measure and
  `1 ≤ θ`, the `Lᵖ` bound without the assumption that `∫ M ^ p` is finite.
* `AEMeasurable.lintegral_rpow_le_of_measure_two_mul_lt_le`: the bound
  `∫ M ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) ∫ B ^ p` for a finite measure, if
  `μ {M > 2 t, B ≤ δ t} ≤ δ² μ {M > t}` for all `δ` and all `t > 0`.

## References

* D. L. Burkholder and R. F. Gundy, *Extrapolation and interpolation of quasi-linear operators on
  martingales*, Acta Math. 124 (1970), 249–304.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

namespace AEMeasurable

/-- **Good-`λ` inequalities integrate to `Lᵖ` bounds on a finite measure space**, without assuming
that `∫ M ^ p` is finite. If `μ` is finite, `M` and `B` are almost everywhere measurable, `0 ≤ p`,
`1 ≤ θ < ∞`, `η θ ^ p < 1` and

`μ {M > θ t, B ≤ δ t} ≤ η μ {M > t}` for every `t > 0`,

then `∫ M ^ p ≤ (1 - η θ ^ p)⁻¹ (θ / δ) ^ p ∫ B ^ p`. -/
theorem lintegral_rpow_le_of_goodLambda_of_isFiniteMeasure [IsFiniteMeasure μ] {M B : α → ℝ≥0∞}
    (hM : AEMeasurable M μ) (hB : AEMeasurable B μ) {p : ℝ} (hp : 0 ≤ p) {θ δ η : ℝ≥0∞}
    (hθ₁ : 1 ≤ θ) (hθ : θ ≠ ∞)
    (h : ∀ t : ℝ≥0, 0 < t →
      μ {x | θ * t < M x ∧ B x ≤ δ * t} ≤ η * μ {x | (t : ℝ≥0∞) < M x})
    (hηθ : η * θ ^ p < 1) :
    ∫⁻ x, M x ^ p ∂μ ≤ (1 - η * θ ^ p)⁻¹ * (θ / δ) ^ p * ∫⁻ x, B x ^ p ∂μ := by
  have hlim : Tendsto (fun n : ℕ ↦ ∫⁻ x, Min.min (M x) n ^ p ∂μ) atTop (𝓝 (∫⁻ x, M x ^ p ∂μ)) := by
    simpa only [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq] using
      tendsto_lintegral_rpow_iSup (f := fun (n : ℕ) x ↦ Min.min (M x) n)
        (fun n ↦ hM.min aemeasurable_const)
        (.of_forall fun x m n hmn ↦ min_le_min_left _ (Nat.cast_le.2 hmn)) hp
  -- truncating `M` at a constant preserves the hypothesis because `1 ≤ θ`
  refine le_of_tendsto' hlim fun n ↦ TauCeti.lintegral_rpow_le_of_goodLambda
    (hM.min aemeasurable_const) hB hp (one_pos.trans_le hθ₁).ne' hθ (fun t ht ↦ ?_) hηθ ?_
  · rcases lt_or_ge (θ * t) n with hn | hn
    · have htn : (t : ℝ≥0∞) < n := (le_mul_of_one_le_left zero_le hθ₁).trans_lt hn
      simpa only [lt_min_iff, hn, htn, and_true] using h t ht
    · simp [lt_min_iff, hn.not_gt]
  · refine ((lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (min_le_right (M x) n) hp).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp (ENNReal.natCast_ne_top n))
      (measure_lt_top μ _)

/-- **From good-`λ` inequalities to moments, with an explicit constant.** Let `μ` be finite, let `M`
and `B` be almost everywhere measurable and `p ≥ 0`. If `μ {M > 2 t, B ≤ δ t} ≤ δ² μ {M > t}` for
all `δ` and all `t > 0`, then `∫ M ^ p ≤ 2 ^ ((p + 1) (p + 2) / 2) ∫ B ^ p`. Neither integral is
assumed to be finite. -/
theorem lintegral_rpow_le_of_measure_two_mul_lt_le [IsFiniteMeasure μ] {M B : α → ℝ≥0∞}
    (hM : AEMeasurable M μ) (hB : AEMeasurable B μ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ δ t : ℝ≥0, 0 < t → μ {x | (2 * t : ℝ≥0) < M x ∧ B x ≤ (δ * t : ℝ≥0)} ≤
      (δ ^ 2 : ℝ≥0) * μ {x | (t : ℝ≥0∞) < M x}) :
    ∫⁻ x, M x ^ p ∂μ ≤ 2 ^ ((p + 1) * (p + 2) / 2) * ∫⁻ x, B x ^ p ∂μ := by
  -- choose `δ` with `δ² 2 ^ p = 1 / 2`
  let δ : ℝ≥0 := 2 ^ (-(p + 1) / 2)
  have hδ : (δ : ℝ≥0∞) = 2 ^ (-(p + 1) / 2) := ENNReal.coe_rpow_of_ne_zero two_ne_zero _
  have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2' : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hη : (δ : ℝ≥0∞) ^ 2 * 2 ^ p = 2⁻¹ := by
    rw [hδ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ h2 h2',
      ← ENNReal.rpow_neg_one]
    congr 1
    push_cast
    ring
  have hdiv : (2 : ℝ≥0∞) / δ = 2 ^ (1 - -(p + 1) / 2) := by
    rw [hδ, ENNReal.rpow_sub _ _ h2 h2', ENNReal.rpow_one]
  have hexp : (p + 1) * (p + 2) / 2 = 1 + (1 - -(p + 1) / 2) * p := by ring
  have hC : (1 - (δ : ℝ≥0∞) ^ 2 * 2 ^ p)⁻¹ * ((2 : ℝ≥0∞) / δ) ^ p =
      2 ^ ((p + 1) * (p + 2) / 2) := by
    rw [hη, ENNReal.one_sub_inv_two, inv_inv, hdiv, hexp, ENNReal.rpow_add _ _ h2 h2',
      ENNReal.rpow_one, ENNReal.rpow_mul]
  rw [← hC]
  refine hM.lintegral_rpow_le_of_goodLambda_of_isFiniteMeasure hB hp one_le_two h2'
    (fun t ht ↦ ?_) (hη ▸ ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat] using h δ t ht

end AEMeasurable
