/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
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
Vitali's convergence theorem at exponent one then gives convergence of the `p`-th powers.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_eLpNorm_partialSum_sub_of_memLp`: convergence in `Lᵖ`
  when the limit belongs to `Lᵖ`.
* `ProbabilityTheory.iIndepFun.memLp_and_tendsto_eLpNorm_partialSum_sub_of_bounded`: a
  uniform bound on the `p`-moment norms of the partial sums gives both conclusions.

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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The error `u - s` is minus the midpoint of `s` and its reflection `s - 2 • u`, so its
`r`-th power is dominated by the `r`-th powers of these two vectors. -/
private theorem norm_sub_rpow_le_add_norm_reflect_rpow (u s : E) {r : ℝ} (hr : 0 ≤ r) :
    ‖u - s‖ ^ r ≤ ‖s‖ ^ r + ‖s - (2 : ℝ) • u‖ ^ r := by
  have hmid : u - s = (-(2⁻¹ : ℝ)) • (s + (s - (2 : ℝ) • u)) := by module
  have hle : ‖u - s‖ ≤ max ‖s‖ ‖s - (2 : ℝ) • u‖ := by
    rw [hmid, norm_smul, norm_neg, norm_inv, Real.norm_two]
    linarith [norm_add_le s (s - (2 : ℝ) • u), le_max_left ‖s‖ ‖s - (2 : ℝ) • u‖,
      le_max_right ‖s‖ ‖s - (2 : ℝ) • u‖]
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hle hr
  rcases max_choice ‖s‖ ‖s - (2 : ℝ) • u‖ with h | h <;> rw [h] at hpow <;>
    linarith [Real.rpow_nonneg (norm_nonneg s) r,
      Real.rpow_nonneg (norm_nonneg (s - (2 : ℝ) • u)) r]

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
  exact ENNReal.ofReal_le_ofReal
    (norm_sub_rpow_le_add_norm_reflect_rpow _ _ ENNReal.toReal_nonneg)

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

end ProbabilityTheory.iIndepFun
