/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments.Rademacher
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Rademacher.SecondMoment
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.IndependentSeries.MeanSquare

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

## References

* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Example 8.12.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Example 2.5.7.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open TauCeti.Probability (partialSum partialSum_apply memLp_partialSum
  aestronglyMeasurable_partialSum rademacherMeasure integral_norm_sum_smul_sq_eq_sum_norm_sq)
open scoped ENNReal

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ε : ℕ → Ω → ℝ} {x : ℕ → H}

/-- **Second moment of a sign series.** For independent signs, convergence in probability
forces square summability of the coefficients, with sum equal to the second moment of
the limit. Neither completeness nor a moment assumption on the limit is required. -/
theorem ProbabilityTheory.iIndepFun.hasSum_norm_sq_of_tendstoInMeasure_rademacher_smul
    (hi : iIndepFun ε μ) (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {S : Ω → H}
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S) :
    HasSum (fun i ↦ ‖x i‖ ^ 2) (∫ ω, ‖S ω‖ ^ 2 ∂μ) := by
  obtain ⟨hS, ht⟩ := hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_tendstoInMeasure_rademacher
    hε hc two_ne_zero ENNReal.ofNat_ne_top
  have hm (n : ℕ) : MemLp (partialSum (fun i ω ↦ ε i ω • x i) n) 2 μ :=
    memLp_partialSum fun i _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
        (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp' ((hε i).memLp_rademacherMeasure 2)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ sq_nonneg _) _).2
    ((tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub hS hm ht).congr fun n ↦ ?_)
  simp only [partialSum_apply]
  exact integral_norm_sum_smul_sq_eq_sum_norm_sq
    (fun _ _ _ _ hij ↦ hi.indepFun hij) (fun i _ ↦ hε i) x

variable [CompleteSpace H]

/-- Pairwise independent signs with square-summable Hilbert coefficients give an
unconditionally convergent family in mean square, even for an arbitrary index set. -/
theorem Pairwise.exists_tendsto_eLpNorm_finsetSum_rademacher_smul_sub
    {ι : Type*} {r : ι → Ω → ℝ} (hi : Pairwise fun i j ↦ IndepFun (r i) (r j) μ)
    (hr : ∀ i, HasLaw (r i) rademacherMeasure μ) {v : ι → H}
    (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ S : Ω → H, MemLp S 2 μ ∧ Tendsto
      (fun s : Finset ι ↦ eLpNorm ((fun ω ↦ ∑ i ∈ s, r i ω • v i) - S) 2 μ) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, MemLp.zero, by simp [Finset.sum_of_isEmpty]⟩
  have := (hr i₀).isProbabilityMeasure
  borelize H
  let X (i : ι) (ω : Ω) := r i ω • v i
  have hind : Pairwise fun i j ↦ IndepFun (X i) (X j) μ := by
    intro i j hij
    simpa only [Function.comp_def, X] using
      (hi hij).comp (show Measurable fun z : ℝ ↦ z • v i by fun_prop)
        (show Measurable fun z : ℝ ↦ z • v j by fun_prop)
  refine hind.exists_tendsto_eLpNorm_finsetSum_sub_of_summable_integral_norm_sq
    (fun i ↦ ?_) (fun i ↦ ?_) (hv.congr fun i ↦ ?_)
  · simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, X] using
      (ContinuousLinearMap.toSpanSingleton ℝ (v i)).comp_memLp' ((hr i).memLp_rademacherMeasure 2)
  · simp only [X, integral_smul_const, (hr i).integral_rademacherMeasure, zero_smul]
  · simpa only [sum_singleton, X] using
      (integral_norm_sum_smul_sq_eq_sum_norm_sq (s := {i})
        (fun _ _ _ _ hij ↦ hi hij) (fun j _ ↦ hr j) v).symm

namespace ProbabilityTheory.iIndepFun

/-- A Hilbert-valued sign series has a limit in probability exactly when its coefficients
are square summable. -/
theorem exists_tendstoInMeasure_rademacher_smul_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) :
    (∃ S, TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  refine ⟨fun ⟨_, hc⟩ ↦ (hi.hasSum_norm_sq_of_tendstoInMeasure_rademacher_smul hε hc).summable,
    fun hx ↦ ?_⟩
  obtain ⟨S, -, ht⟩ := Pairwise.exists_tendsto_eLpNorm_finsetSum_rademacher_smul_sub
    (fun _ _ hij ↦ hi.indepFun hij) hε hx
  refine ⟨S, tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_⟩
  apply (ht.comp tendsto_finset_range).congr
  intro n
  rw [funext (partialSum_apply _ n)]
  rfl

/-- For any positive finite exponent, including two, the existence of a limit in that
moment is equivalent to square summability of the Hilbert coefficients. -/
theorem exists_tendsto_eLpNorm_rademacher_smul_sub_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    (∃ S : Ω → H, Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ ε i ω • x i) n - S) p μ) atTop (𝓝 0)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  rw [← hi.exists_tendstoInMeasure_rademacher_smul_iff hε]
  exact exists_congr fun S ↦ ⟨tendstoInMeasure_of_tendsto_eLpNorm hp, fun hc ↦
    (hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_tendstoInMeasure_rademacher hε hc hp hp').2⟩

/-- **Almost sure convergence of a sign series in a Hilbert space.** Independent
Rademacher signs give almost sure convergence exactly for square-summable coefficients. -/
theorem ae_exists_tendsto_rademacher_smul_iff (hi : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, ε i ω • x i) atTop (𝓝 l)) ↔
      Summable fun i ↦ ‖x i‖ ^ 2 := by
  have := hi.isProbabilityMeasure
  borelize H
  let X (i : ℕ) (ω : Ω) := ε i ω • x i
  have hm (i : ℕ) : AEStronglyMeasurable (X i) μ :=
    (hε i).aemeasurable.aestronglyMeasurable.smul_const (x i)
  rw [← hi.exists_tendstoInMeasure_rademacher_smul_iff hε]
  constructor
  · intro h
    have hs (n : ℕ) := aestronglyMeasurable_partialSum (n := n) fun i _ ↦ hm i
    simp only [← partialSum_apply (fun i ω ↦ ε i ω • x i)] at h
    obtain ⟨S, -, hS⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hs h
    exact ⟨S, tendstoInMeasure_of_tendsto_ae hs hS⟩
  · rintro ⟨S, hS⟩
    have hind : iIndepFun X μ := hi.comp (fun i z ↦ z • x i) fun i ↦ by fun_prop
    exact (hind.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hm hS).mono
      fun ω hω ↦ ⟨S ω, by simpa only [partialSum_apply, X] using hω⟩

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

/-- **Random signs on a power sequence.** For independent random signs `ε i` with the Rademacher
law, the series `∑ (i + 1) ^ (-α) ε i` converges almost surely if and only if `1 / 2 < α`. -/
theorem ae_exists_tendsto_sum_rpow_mul_rademacher_iff (ε : ℕ → Ω → ℝ) (hind : iIndepFun ε μ)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ) (α : ℝ) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-α) * ε i ω) atTop (𝓝 l)) ↔
      1 / 2 < α := by
  have h := hind.ae_exists_tendsto_rademacher_smul_iff hε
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
