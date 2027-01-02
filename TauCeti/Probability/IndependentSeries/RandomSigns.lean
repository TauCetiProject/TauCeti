/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.Analysis.PSeries
import TauCeti.Probability.IndependentSeries.Hilbert
import TauCeti.Probability.RandomSums.MomentBound.Real

/-!
# Series with random signs in a Hilbert space

For independent fair signs `ε i` and vectors `x i` in a real Hilbert space, the series
`∑ ε i • x i` converges almost surely, in probability or in any positive finite moment
exactly when `∑ ‖x i‖²` is finite. This includes real and complex scalar tests of
vector-valued series. For coefficients `(i + 1) ^ (-α)` the threshold is `α > 1 / 2`.

For a specified limit in probability, even in an incomplete inner product space, the
second moment of the limit equals the sum of the squared norms. Conversely, in a complete
inner product space, square summability gives a limit in mean square even when the signs
are only pairwise independent.

These are the cases of fair signs in the criteria of
`TauCeti.Probability.IndependentSeries.Hilbert` for coefficient laws with comparable moments,
with Kahane's inequality as the comparison.

## References

* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Example 8.12.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Example 2.5.7.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open MeasureTheory.Measure (isUnitLaw_rademacherMeasure)
open TauCeti.Probability (partialSum rademacherMeasure)
open scoped ENNReal

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ε : ℕ → Ω → ℝ} {x : ℕ → H}

/-- **Second moment of a sign series.** For independent signs, convergence in probability
forces square summability of the coefficients, with sum equal to the second moment of
the limit. Neither completeness nor a moment assumption on the limit is required. -/
theorem ProbabilityTheory.iIndepFun.hasSum_norm_sq_of_tendstoInMeasure_partialSum_rademacher_smul
    (hi : iIndepFun ε μ) (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {S : Ω → H}
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (∫ ω, ‖S ω‖ ^ 2 ∂μ) := by
  obtain ⟨K, hK⟩ := TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := H)
    (.inl isUnitLaw_rademacherMeasure) two_ne_zero (ENNReal.ofNat_ne_top (n := 3))
  simpa only [isUnitLaw_rademacherMeasure.integral_norm_sq, one_mul] using
    hi.hasSum_norm_sq_of_tendstoInMeasure_partialSum_smul hε (HasLaw.id.memLp_rademacherMeasure 2)
      isUnitLaw_rademacherMeasure.integral_id (by norm_num) hK hc

variable [CompleteSpace H]

/-- Pairwise independent signs with square-summable Hilbert coefficients give an
unconditionally convergent family in mean square, even for an arbitrary index set. -/
theorem Pairwise.exists_tendsto_eLpNorm_finsetSum_rademacher_smul_sub
    {ι : Type*} {r : ι → Ω → ℝ} (hi : Pairwise fun i j ↦ IndepFun (r i) (r j) μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) {v : ι → H}
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ S : Ω → H, MemLp S 2 μ ∧ Tendsto
      (fun s : Finset ι ↦ eLpNorm ((fun ω ↦ ∑ i ∈ s, r i ω • v i) - S) 2 μ) atTop (𝓝 0) :=
  hi.exists_tendsto_eLpNorm_finsetSum_smul_sub_of_summable_norm_sq hr
    (HasLaw.id.memLp_rademacherMeasure 2) isUnitLaw_rademacherMeasure.integral_id hv

namespace ProbabilityTheory.iIndepFun

/-- A Hilbert-valued sign series has a limit in probability exactly when its coefficients
are square summable. -/
theorem exists_tendstoInMeasure_partialSum_rademacher_smul_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) :
    (∃ S, TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  obtain ⟨K, hK⟩ := TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := H)
    (.inl isUnitLaw_rademacherMeasure) two_ne_zero (ENNReal.ofNat_ne_top (n := 3))
  exact hi.exists_tendstoInMeasure_partialSum_smul_iff_summable_norm_sq hε
    isUnitLaw_rademacherMeasure.integral_id
    (isUnitLaw_rademacherMeasure.integral_norm_sq.trans_ne one_ne_zero) (by norm_num) hK

/-- For any positive finite exponent, including two, the existence of a limit in that
moment is equivalent to square summability of the Hilbert coefficients. -/
theorem exists_tendsto_eLpNorm_partialSum_rademacher_smul_sub_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    (∃ S : Ω → H, Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ ε i ω • x i) n - S) p μ) atTop (𝓝 0)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  obtain ⟨K, hK⟩ := TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := H)
    (.inl isUnitLaw_rademacherMeasure) two_ne_zero
    (max_lt ENNReal.ofNat_lt_top hp'.lt_top : max 3 p < ∞).ne
  exact hi.exists_tendsto_eLpNorm_partialSum_smul_sub_iff_summable_norm_sq hε
    isUnitLaw_rademacherMeasure.integral_id
    (isUnitLaw_rademacherMeasure.integral_norm_sq.trans_ne one_ne_zero)
    (lt_max_of_lt_left (by norm_num)) hK hp (le_max_right 3 p)

/-- **Almost sure convergence of a sign series in a Hilbert space.** Independent
Rademacher signs give almost sure convergence exactly for square-summable coefficients. -/
theorem ae_exists_tendsto_sum_rademacher_smul_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, ε i ω • x i) atTop (𝓝 l)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  obtain ⟨K, hK⟩ := TauCeti.exists_momentBound_of_isUnitLaw_or_isStandardGaussianLaw_real (E := H)
    (.inl isUnitLaw_rademacherMeasure) two_ne_zero (ENNReal.ofNat_ne_top (n := 3))
  exact hi.ae_exists_tendsto_sum_smul_iff_summable_norm_sq hε
    isUnitLaw_rademacherMeasure.integral_id
    (isUnitLaw_rademacherMeasure.integral_norm_sq.trans_ne one_ne_zero) (by norm_num) hK

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

/-- **Random signs on a power sequence.** For independent random signs `ε i` with the Rademacher
law, the series `∑ (i + 1) ^ (-α) ε i` converges almost surely if and only if `1 / 2 < α`. -/
theorem ae_exists_tendsto_sum_rpow_mul_rademacher_iff (ε : ℕ → Ω → ℝ) (hind : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) (α : ℝ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-α) * ε i ω) atTop (𝓝 l)) ↔
      1 / 2 < α := by
  have h := hind.ae_exists_tendsto_sum_rademacher_smul_iff hε
    (x := fun i ↦ ((i : ℝ) + 1) ^ (-α))
  simp only [smul_eq_mul, mul_comm (ε _ _), Real.norm_eq_abs, sq_abs] at h
  rw [h]
  have hsq (i : ℕ) : (((i : ℝ) + 1) ^ (-α)) ^ 2 = (((i + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    push_cast
    ring_nf
  simp only [hsq]
  rw [summable_nat_add_iff 1 (f := fun n : ℕ ↦ ((n : ℝ) ^ (2 * α))⁻¹), Real.summable_nat_rpow_inv]
  constructor <;> intro h <;> linarith

end TauCeti.Probability
