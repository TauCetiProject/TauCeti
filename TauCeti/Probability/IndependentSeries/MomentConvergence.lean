/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.IndependentSeries.Reflection

/-!
# Moment convergence of independent symmetric series

For independent sign-symmetric random vectors whose partial sums converge in probability,
a uniform bound on their positive finite `p`-moment norms implies that the limit belongs
to `Lᵖ` and that the partial sums converge in `Lᵖ`. This includes exponents below one,
and requires neither completeness nor separability of the normed target.

In fact, membership of the limit in `Lᵖ` alone suffices. Reflecting a finite initial segment
preserves the law of the limit. The resulting copies of its norm to the power `p` are
uniformly integrable and control the corresponding powers of the approximation errors.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum aestronglyMeasurable_partialSum)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E} {p : ℝ≥0∞}

private theorem unifIntegrable_norm_partialSum_sub_rpow
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    (hS : MemLp S p μ) (hp : 0 < p) (hf : p ≠ ∞) :
    UnifIntegrable (fun n ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) 1 μ := by
  have := hi.isProbabilityMeasure
  let R : ℕ → Ω → E := fun n ω ↦ S ω - (2 : ℝ) • partialSum Z n ω
  have hd (n : ℕ) : IdentDistrib (R n) S μ μ :=
    hi.reflected_limit_law hZ hs hS.aestronglyMeasurable
      (fun L ↦ hc.uniformContinuous_comp L.uniformContinuous) n
  have hpow := hS.norm_rpow hp.ne' hf
  have hR0 : MemLp (fun ω ↦ ‖R 0 ω‖ ^ p.toReal) 1 μ := by
    simpa [R] using hpow
  have hUI := ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib
    le_rfl ENNReal.one_ne_top hR0
    (fun n ↦ ((hd n).trans (hd 0).symm).comp (measurable_norm.pow_const p.toReal))
  have hsum := (uniformIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top hpow).unifIntegrable.add
    hUI.unifIntegrable
  refine hsum.ae_mono (fun n ↦
    (((aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).sub
      hS.aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable) ?_
  intro n
  filter_upwards [] with ω
  have hmid : partialSum Z n ω - S ω = (- (2⁻¹ : ℝ)) • (S ω + R n ω) := by
    simp [R, smul_add, smul_sub, smul_smul]
    module
  have hnorm : ‖partialSum Z n ω - S ω‖ ≤ max ‖S ω‖ ‖R n ω‖ := by
    rw [hmid, norm_smul]
    have ht := norm_add_le (S ω) (R n ω)
    norm_num only [norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [le_max_left ‖S ω‖ ‖R n ω‖, le_max_right ‖S ω‖ ‖R n ω‖]
  have hb : ‖partialSum Z n ω - S ω‖ ^ p.toReal ≤
      ‖S ω‖ ^ p.toReal + ‖R n ω‖ ^ p.toReal := by
    rcases le_total ‖S ω‖ ‖R n ω‖ with h | h
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hnorm.trans_eq (max_eq_right h))
        p.toReal_nonneg).trans (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow (norm_nonneg _) (hnorm.trans_eq (max_eq_left h))
        p.toReal_nonneg).trans (le_add_of_nonneg_right (by positivity))
  simp only [Pi.add_apply, Function.comp_apply]
  rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (by positivity)]
  exact ENNReal.ofReal_le_ofReal hb

/-- Independent symmetric partial sums converging in probability to an `Lᵖ` random vector
converge in `Lᵖ`, for every positive finite exponent, including exponents below one. -/
theorem tendsto_eLpNorm_partialSum_sub_of_memLp
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    (hS : MemLp S p μ) (hp : 0 < p) (hf : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ partialSum Z n ω - S ω) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  have hpR := ENNReal.toReal_pos hp.ne' hf
  have hm (n : ℕ) : AEStronglyMeasurable (fun ω ↦ partialSum Z n ω - S ω) μ :=
    (aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).sub hS.aestronglyMeasurable
  have hpow (n : ℕ) : AEStronglyMeasurable
      (fun ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) μ :=
    ((hm n).norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hzero := hc.sub (tendstoInMeasure_const S)
  have ht := hzero.continuous_comp
    ((Real.continuous_rpow_const hpR.le).comp continuous_norm) (.of_forall hpow)
  have ht0 : TendstoInMeasure μ
      (fun n ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) atTop (fun _ ↦ (0 : ℝ)) := by
    simpa [Real.zero_rpow hpR.ne'] using ht
  have hLp := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hpow (MemLp.zero (p := 1))
    (hi.unifIntegrable_norm_partialSum_sub_rpow hZ hs hc hS hp hf) ht0
  have hroot := hLp.ennrpow_const (1 / p.toReal)
  simpa only [Pi.sub_apply, sub_zero, eLpNorm_norm_rpow _ (hm _) hpR, one_mul,
    ENNReal.ofReal_toReal hf, ← ENNReal.rpow_mul, mul_one_div_cancel hpR.ne',
    ENNReal.rpow_one, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / p.toReal)] using hroot

/-- **Moment strengthening of Itô–Nisio.** A uniform positive finite moment bound for
independent symmetric partial sums converging in probability gives membership of the
limit in `Lᵖ` and convergence in `Lᵖ`. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    (hp : 0 < p) (hf : p ≠ ∞)
    (hbd : (⨆ n, eLpNorm (partialSum Z n) p μ) < ∞) :
    MemLp S p μ ∧
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ partialSum Z n ω - S ω) p μ) atTop (𝓝 0) := by
  have hS : MemLp S p μ := by
    apply (memLp_iff_eLpNorm_of_ne_zero hp.ne').2
    exact (eLpNorm_le_of_tendstoInMeasure (p := p)
      (.of_forall fun n ↦ le_iSup (fun k ↦ eLpNorm (partialSum Z k) p μ) n) hc
        (fun _ ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i))).trans_lt hbd
  exact ⟨hS, hi.tendsto_eLpNorm_partialSum_sub_of_memLp hZ hs hc hS hp hf⟩

end ProbabilityTheory.iIndepFun
