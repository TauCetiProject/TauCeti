/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.BrownianMotion.Integral.Ito.Isometry
import TauCeti.Probability.Finance.SimpleStrategy.ContinuousApproximation

/-!
# Left-point Riemann sums of Itô integrals

For an Itô integral `I` of an integrand `H` against a filtered pre-Brownian motion `W`, the
left-point stochastic Riemann sums

`∑ⱼ H(tⱼ) (W(tⱼ₊₁) - W(tⱼ))`

over deterministic grids `0 = t₀ ≤ ⋯ ≤ tₙ = t` with vanishing mesh converge in probability to
`I t`, provided almost every path of `H` is bounded on `[0, t]` and left-continuous at every
positive time up to `t` (`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`).
This applies in particular to integrands with almost surely continuous paths, such as `f' (W)`
for a `C¹` function `f`, with no moment assumption on the integrand. It identifies the
stochastic-integral term in the partition proof of Itô's formula.

The left-sampled holdings approximate `H` in square energy pathwise, by dominated convergence
on each good path (`TauCeti.Finance.tendsto_lintegral_enorm_simpleHolding_sub_sq`), hence in
probability; the convergence of their elementary integrals is then
`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_simpleGains`. The grids may repeat dates and
need not be nested, and the family may be indexed by any countably generated filter. Neither
path continuity of `W` nor usual conditions on the filtration are used.

If the mean-square distance of the integrand at a time `t` from its value at the left endpoint of
the cell of `t` is at most `c`, the mean-square error on `[0, T]` is at most `c T`
(`TauCeti.Probability.IsItoIntegral.eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2 and §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability.IsItoIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

/-- **Left-point Riemann sums converge to the Itô integral.** Against a pre-Brownian motion
relative to the filtration, if almost every path of the integrand is bounded on `[0, t]` and
left-continuous at every positive time up to `t`, then the left-point Riemann sums over
deterministic grids of `[0, t]` with vanishing mesh converge in probability to the Itô integral
at `t`. The grids may repeat dates and need not be nested. -/
theorem tendstoInMeasure_sum_mul_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {t : ℝ≥0} {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N : ι → ℕ} {grid : ι → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (hzero : ∀ k, grid k 0 = 0) (hlast : ∀ k, grid k (N k) = t)
    {δ : ι → ℝ} (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ Ioc 0 t, ContinuousWithinAt (H · ω) (Iic s) s)
    (hbdd : ∀ᵐ ω ∂P, BddAbove ((fun s ↦ ‖H s ω‖) '' Icc 0 t)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k),
      H (grid k j) ω * (W (grid k (j + 1)) ω - W (grid k j) ω)) l (I t) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH := hI.isStronglyPredictable
  have hHm : Measurable (Function.uncurry H) := (hH.mono ℱ.predictable_le_prod).measurable
  let E (k : ι) (ω : Ω) : ℝ≥0∞ := ∫⁻ s,
    ‖Finance.simpleHolding (grid k) (N k) (fun j ↦ H (grid k j)) s ω - H s ω‖ₑ ^ 2
      ∂timeMeasure t
  have hEm (k : ι) : Measurable (E k) :=
    (((Finance.isStronglyPredictable_simpleHolding fun j (_ : j < N k) ↦
      hH.stronglyAdapted (grid k j)).sub hH).mono ℱ.predictable_le_prod).measurable.eNorm.pow_const
      2 |>.lintegral_prod_left'
  -- The square energies of the left-sampled holdings vanish on almost every path.
  have hEae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ E k ω) l (𝓝 0) := by
    filter_upwards [hcont, hbdd] with ω hc hb
    obtain ⟨C, hC⟩ := hb
    exact Finance.tendsto_lintegral_enorm_simpleHolding_sub_sq hgrid hzero hlast hmesh hδ ω
      (hHm.comp (measurable_id.prodMk measurable_const)) hc fun s hs ↦ hC ⟨s, hs, rfl⟩
  -- Hence they vanish in probability along every sequence in the index filter.
  have hE (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun k ↦ P {ω | ε ≤ E k ω}) l (𝓝 0) := by
    have h := tendsto_measure_compl_of_ae_eventually_mem (l := l) (G := fun k ↦ {ω | E k ω < ε})
      (fun k ↦ measurableSet_lt (hEm k) measurable_const)
      (hEae.mono fun ω hω ↦ (tendsto_order.1 hω).2 ε hε)
    simpa only [compl_ofPred, not_lt] using h
  intro ε hε
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hgains := hI.tendstoInMeasure_simpleGains hW (σ := fun m ↦ grid (u m))
    (m := fun m ↦ N (u m)) (b := fun m j ↦ H (grid (u m) j)) (fun m ↦ hgrid (u m))
    (fun m j _ ↦ hH.stronglyAdapted (grid (u m) j)) fun ε hε ↦ (hE ε hε).comp hu
  refine (hgains.congr_left fun m ↦ ae_of_all _ fun ω ↦ ?_) ε hε
  -- On a grid of `[0, t]`, the elementary integral at `t` is the left-point Riemann sum.
  rw [Finance.simpleGains_def]
  refine sum_congr rfl fun j hj ↦ ?_
  have hle (i : ℕ) (hi : i ≤ N (u m)) : grid (u m) i ≤ t := by
    simpa [hlast (u m)] using hgrid (u m) hi self_mem_Iic hi
  rw [min_eq_left (hle _ (mem_range.mp hj)), min_eq_left (hle _ (mem_range.mp hj).le)]

/-- **Mean-square error of left-point Riemann sums.** Let `I` be the Itô integral against `W` of a
predictable process `H` that agrees with `V` on `(0, T]`, where the values of `V` at the points of a
grid of `[0, T]` are square integrable and known at these times. If the mean-square distance of
`V t` from the value at the left endpoint of the cell of `t` is at most `c`, then the left-point
Riemann sum of `∫_(0, T] V dW` has mean-square error at most `c T`. -/
theorem eLpNorm_sum_mul_sub_sub_sq_le_of_lintegral_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    {V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hHV : Function.uncurry V =ᵐ[(timeMeasure T).prod P] Function.uncurry H)
    {c : ℝ≥0∞} {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : MonotoneOn τ (Set.Iic n)) (h0 : τ 0 = 0)
    (hn : τ n = T) (hVa : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (V (τ j)))
    (hV₂ : ∀ j < n, MemLp (V (τ j)) 2 P)
    (hc : ∀ j < n, ∀ t ∈ Set.Ioc (τ j) (τ (j + 1)), ∫⁻ ω, ‖V (τ j) ω - V t ω‖ₑ ^ 2 ∂P ≤ c) :
    eLpNorm (fun ω ↦ ∑ j ∈ Finset.range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω)
      2 P ^ 2 ≤ c * T := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hgains : (fun ω ↦ ∑ j ∈ Finset.range n, V (τ j) ω * (W (τ (j + 1)) ω - W (τ j) ω) - I T ω) =
      Finance.simpleGains τ n (fun j ↦ V (τ j)) W T - I T := by
    ext ω
    rw [Pi.sub_apply, ← hn, Finance.simpleGains_apply_eq_sum hτ le_rfl]
  have hhold : StronglyMeasurable
      (Function.uncurry (Finance.simpleHolding τ n fun j ↦ V (τ j))) :=
    (Finance.isStronglyPredictable_simpleHolding hVa).mono ℱ.predictable_le_prod
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2) ((timeMeasure T).prod P) :=
    (hhold.sub (hI.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
  have hcongr : (fun p : ℝ≥0 × Ω ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2)
      =ᵐ[(timeMeasure T).prod P] fun p ↦
      Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - V p.1 p.2 :=
    hHV.mono fun p hp ↦ congrArg (_ - ·) hp.symm
  have hlint : ∫⁻ p, ‖Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - H p.1 p.2‖ₑ ^ 2
      ∂(timeMeasure T).prod P =
      ∫⁻ p, ‖Finance.simpleHolding τ n (fun j ↦ V (τ j)) p.1 p.2 - V p.1 p.2‖ₑ ^ 2
      ∂(timeMeasure T).prod P := lintegral_congr_ae (hcongr.fun_comp (‖·‖ₑ ^ 2))
  rw [hgains, eLpNorm_simpleGains_sub_eq hW hH hI hτ hVa hV₂ T,
    eLpNorm_two_sq_eq_lintegral hm, hlint,
    lintegral_prod _ ((hm.congr hcongr).aemeasurable.eNorm.pow_const 2)]
  refine lintegral_timeMeasure_le fun t ht ↦ ?_
  obtain ⟨j, hj, htj⟩ := exists_lt_mem_Ioc_of_mem_Ioc (τ := τ) (n := n) (by rwa [h0, hn])
  simpa only [Finance.simpleHolding_of_mem_Ioc hτ hj htj] using hc j hj t htj

end TauCeti.Probability.IsItoIntegral
