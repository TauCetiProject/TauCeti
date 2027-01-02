/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.Reflection
import TauCeti.Analysis.Normed.Module.Midpoint
import TauCeti.MeasureTheory.Function.LpSeminorm.BoundedFamily
import TauCeti.Probability.IndependentSeries.LevyEquivalence

/-!
# Moment convergence of independent series

For independent sign-symmetric random vectors whose partial sums converge in probability,
a uniform bound on their positive finite `p`-moment norms implies that the limit belongs
to `Lᵖ` and that the partial sums converge in `Lᵖ`. This includes exponents below one,
and requires neither completeness nor separability of the normed target.

In fact, membership of the limit in `Lᵖ` alone suffices. Reflecting a finite initial segment
preserves the law of the limit. The resulting copies of its norm to the power `p` are
uniformly integrable and control the corresponding powers of the approximation errors.
Vitali's convergence theorem at exponent one then gives convergence of the `p`-th powers.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_eLpNorm_partialSum_sub_of_memLp`: convergence in `Lᵖ`
  when the limit belongs to `Lᵖ`.
* `ProbabilityTheory.iIndepFun.memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded`: a
  uniform bound on the `p`-moment norms of the partial sums gives both conclusions.
* `ProbabilityTheory.iIndepFun.memLp_and_tendsto_eLpNorm_partialSum_sub_of_eLpNorm_le_mul`:
  a uniform comparison with a higher moment suffices even without symmetry.

The comparison argument follows the Gaussian series proofs in `GaussianExpSquare/Bound.lean`,
`iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw` and
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum aestronglyMeasurable_partialSum memLp_partialSum)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E} {p : ℝ≥0∞}

/-- The `p`-th powers of the approximation errors of independent symmetric partial sums
converging in probability to an `Lᵖ` limit are uniformly integrable. -/
private theorem unifIntegrable_norm_partialSum_sub_rpow
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    (hS : MemLp S p μ) (hp : 0 < p) (hf : p ≠ ∞) :
    UnifIntegrable (fun n ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) 1 μ := by
  have := hi.isProbabilityMeasure
  -- The reflected sums `S - 2 • Sₙ` all have the law of `S`.
  let R : ℕ → Ω → E := fun n ω ↦ S ω - (2 : ℝ) • partialSum Z n ω
  have hd (n : ℕ) : IdentDistrib (R n) S μ μ :=
    hi.reflected_limit_law hZ hs hS.aestronglyMeasurable
      (fun L ↦ hc.uniformContinuous_comp L.uniformContinuous) n
  have hpow := hS.norm_rpow hp.ne' hf
  have hR0 : MemLp (fun ω ↦ ‖R 0 ω‖ ^ p.toReal) 1 μ := by
    simpa only [R, TauCeti.Probability.partialSum_zero, Pi.zero_apply, smul_zero, sub_zero]
      using hpow
  -- Hence the `p`-th powers of their norms are uniformly integrable, and so is the sum with
  -- the constant family `‖S‖ ^ p`, which dominates the errors pointwise.
  have hUI := MemLp.uniformIntegrable_of_identDistrib le_rfl ENNReal.one_ne_top hR0
    (fun n ↦ ((hd n).trans (hd 0).symm).comp (measurable_norm.pow_const p.toReal))
  have hsum := (uniformIntegrable_const (ι := ℕ) le_rfl ENNReal.one_ne_top hpow).unifIntegrable.add
    hUI.unifIntegrable
  refine hsum.ae_mono (fun n ↦
    (((aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).sub
      hS.aestronglyMeasurable).norm.aemeasurable.pow_const _).aestronglyMeasurable)
    fun n ↦ .of_forall fun ω ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply]
  rw [Real.eNorm_eq_ofReal (by positivity), Real.eNorm_eq_ofReal (by positivity)]
  have hmid : (2⁻¹ : ℝ) • (S ω + R n ω) = -(partialSum Z n ω - S ω) := by
    dsimp only [R]
    module
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [midpoint_eq_smul_add, invOf_eq_inv, hmid, norm_neg] using
      TauCeti.norm_midpoint_rpow_le (S ω) (R n ω) ENNReal.toReal_nonneg)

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
  -- The `p`-th powers of the errors tend to zero in measure.
  have ht0 : TendstoInMeasure μ
      (fun n ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) atTop (fun _ ↦ (0 : ℝ)) := by
    have ht := (hc.sub (tendstoInMeasure_const S)).continuous_comp
      ((Real.continuous_rpow_const hpR.le).comp continuous_norm) (.of_forall hpow)
    simpa only [Function.comp_def, Pi.sub_apply, sub_self, norm_zero,
      Real.zero_rpow hpR.ne'] using ht
  -- Vitali's theorem at exponent one, with uniform integrability from the reflected laws.
  have hLp := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hpow (MemLp.zero (p := 1))
    (hi.unifIntegrable_norm_partialSum_sub_rpow hZ hs hc hS hp hf) ht0
  -- The exponent-one norm of the `p`-th power is the `p`-th power of the `Lᵖ` norm.
  have hid (n : ℕ) : eLpNorm
      ((fun ω ↦ ‖partialSum Z n ω - S ω‖ ^ p.toReal) - 0) 1 μ =
      eLpNorm (fun ω ↦ partialSum Z n ω - S ω) p μ ^ p.toReal := by
    rw [sub_zero, eLpNorm_norm_rpow _ (hm n) hpR, one_mul, ENNReal.ofReal_toReal hf]
  simp only [hid] at hLp
  simpa only [ENNReal.rpow_rpow_inv hpR.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hpR)]
    using hLp.ennrpow_const p.toReal⁻¹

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
    refine (memLp_iff_eLpNorm_of_ne_zero hp.ne').2 ?_
    exact (eLpNorm_le_of_tendstoInMeasure
      (.of_forall fun n ↦ le_iSup (fun k ↦ eLpNorm (partialSum Z k) p μ) n) hc
        (fun _ ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i))).trans_lt hbd
  exact ⟨hS, hi.tendsto_eLpNorm_partialSum_sub_of_memLp hZ hs hc hS hp hf⟩

omit [NormedSpace ℝ E] in
/-- For independent summands in `Lᵖ`, suppose the `Lᵠ` norms of the partial sums
are bounded by a fixed multiple of their `Lᵖ` norms for some `q > p`. Then convergence
in probability implies convergence in `Lᵖ` to the same limit, which belongs to `Lᵖ`. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_eLpNorm_le_mul
    (hi : iIndepFun Z μ) (hZ : ∀ i, MemLp (Z i) p μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S)
    {q : ℝ≥0∞} (hpq : p < q) {K : ℝ≥0}
    (hK : ∀ n, eLpNorm (partialSum Z n) q μ ≤ K * eLpNorm (partialSum Z n) p μ) :
    MemLp S p μ ∧
      Tendsto (fun n ↦ eLpNorm (partialSum Z n - S) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  have hm (i : ℕ) := (hZ i).aestronglyMeasurable
  have ht := hi.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable hm hc
  have hbd := iSup_eLpNorm_lt_top_of_eLpNorm_le_mul_of_ae_bounded hpq
    (fun n ↦ memLp_partialSum fun i _ ↦ hZ i) hK (by
      filter_upwards [ht] with ω hω
      obtain ⟨M, hM⟩ := hω.norm.bddAbove_range
      exact ⟨M, fun n ↦ hM (Set.mem_range_self n)⟩)
  -- The comparison gives the same uniform higher-moment bound for the sums and their limit.
  let C : ℝ≥0∞ := K * (⨆ n, eLpNorm (partialSum Z n) p μ)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hbd.ne
  have hq (n : ℕ) : eLpNorm (partialSum Z n) q μ ≤ C :=
    (hK n).trans (mul_le_mul_right (le_iSup (fun k ↦ eLpNorm (partialSum Z k) p μ) n) _)
  have hS := eLpNorm_le_of_tendstoInMeasure (.of_forall hq) hc
    (fun _ ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hm i))
  have hSq : MemLp S q μ :=
    (memLp_iff_eLpNorm_of_ne_zero (bot_le.trans_lt hpq).ne').2 (hS.trans_lt hC.lt_top)
  refine ⟨hSq.mono_exponent hpq.le, tendsto_eLpNorm_zero_of_eLpNorm_le_of_ae_tendsto hpq
    (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne (ENNReal.add_ne_top.mpr ⟨hC, hC⟩)) ?_ ?_⟩
  · exact fun n ↦ (eLpNorm_sub_le' q).trans (mul_le_mul_right (add_le_add (hq n) hS) _)
  · filter_upwards [ht] with ω hω
    simpa only [Pi.sub_apply, sub_self] using hω.sub_const (S ω)

end ProbabilityTheory.iIndepFun
