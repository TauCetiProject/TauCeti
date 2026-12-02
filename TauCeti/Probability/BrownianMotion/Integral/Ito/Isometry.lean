/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Simple
import TauCeti.Algebra.Group.Indicator
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.BrownianMotion.Integral.Ito.Substitution
import TauCeti.Probability.BrownianMotion.Integral.Process
import TauCeti.Probability.Finance.SimpleStrategy.Energy
import TauCeti.Probability.Martingale.ContinuousLimit

/-!
# Existence of the Itô integral for square-integrable integrands and the Itô isometry

For a pre-Brownian motion `W` relative to a filtration and a predictable integrand `H` with
finite expected square energy on every finite horizon (`TauCeti.BrownianIntegrable`), this file
constructs the Itô integral of `H` against `W`, identifies it with the terminal `L²` integral
`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`, and proves the Itô isometry.

* `TauCeti.BrownianIntegrable.exists_isItoIntegral_approx` and
  `TauCeti.BrownianIntegrable.exists_isItoIntegral`: when `W` has almost surely continuous paths,
  `H` has an Itô integral which is a predictable martingale, approximated simultaneously on every
  finite horizon by one sequence of bounded simple strategies in `L²`, uniformly in probability on
  `[0, T]`, and along a subsequence a.s. uniformly on `[0, T]`.
* `TauCeti.Probability.IsItoIntegral.ae_eq_l2Integral`,
  `TauCeti.Probability.IsItoIntegral.toLp_eq_l2Integral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_l2Integral`, and
  `TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_mul_sub_of_isItoIntegral_indicator_Ioc`:
  every Itô integral of `H` agrees almost surely (and in `L²(P)`) at each horizon `T` with
  `hW.l2Integral T` (requiring square integrability only up to horizon `T`), characterizing
  `IsItoIntegral` for `BrownianIntegrable` integrands, together with the fixed-time `L²`
  `ℱ s`-measurable multiplier rule on `(s, u]`.
* `TauCeti.Probability.IsItoIntegral.martingale`: every adapted Itô integral of `H` is a
  martingale.
* `TauCeti.Probability.IsItoIntegral.memLp`, `TauCeti.Probability.IsItoIntegral.eLpNorm_eq`,
  `TauCeti.Probability.IsItoIntegral.integral_sq`, `eLpNorm_sub_eq`,
  `eLpNorm_simpleGains_sub_eq`, `integral_mul`, `memLp_sub_restrict`, `setIntegral_sub_sq`,
  `integral_sub_sq`, `predictableMeasure_withDensity_Ioc_prod`,
  `predictableMeasure_withDensity_Ioc_prod_min`, `eq_predictableMeasure_withDensity_iff`,
  `condExp_sub_sq`: `L²(P)` membership (including restricted `(s, t]`-increment membership), the
  Itô isometry (in `L²` norm, Bochner square, polarized, `(s, t]`-increment, set-integral,
  conditional-expectation, and elementary-strategy comparison forms) under finite-horizon square
  integrability, and the weighted predictable-measure rectangle formula (both bounded and
  horizon-clipped) and uniqueness characterization of
  `(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)` by its increment energy on
  predictable rectangles.

The integral is the limit of the elementary integrals of bounded simple holdings approximating
`H` in `L²` of the trimmed predictable measure on every finite horizon, identified via
`hW.l2Integral`. Their elementary integrals converge in `L²(P)` at every time to `hW.l2Integral`,
and, when `W` has continuous paths, `MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp`
selects a predictable version with almost surely continuous paths and uniform approximation on
compact horizons. Any Itô integral agrees almost surely at each time with `hW.l2Integral` by
`TauCeti.Probability.IsItoIntegral.ae_eq_of_tendstoInMeasure`, which yields the isometry and,
combined with `TauCeti.Probability.IsFilteredPreBrownianReal.exists_martingale_l2Integral`
for an adapted limit, the martingale property.

Neither usual conditions on the filtration nor path continuity of `W` are needed for the
isometry, `l2Integral` identification, and martingale property; only existence uses continuous
paths. Adaptedness is needed for the martingale property because an Itô integral is determined
only up to indistinguishability, and an arbitrary indistinguishable version need not be adapted to
a raw filtration.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B (Proposition 3.2.10) and §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

private structure ItoIntegralApprox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (W H : ℝ≥0 → Ω → ℝ)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) where
  I : ℝ≥0 → Ω → ℝ
  approx : SimpleHoldingApprox ℱ P W H hW hH
  isItoIntegral : IsItoIntegral ℱ P W H I
  isStronglyPredictable : IsStronglyPredictable ℱ I
  martingale : Martingale I ℱ P
  tendsto_l2_gains : ∀ T : ℝ≥0, Tendsto (fun m ↦
    eLpNorm ((approx.elem m).integral W T - I T) 2 P) atTop (𝓝 0)
  tendsto_unif_inMeasure : ∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦ P {ω | ∃ t ≤ T,
    (ε : ℝ) < ‖(approx.elem m).integral W t ω - I t ω‖}) atTop (𝓝 0)
  subseq : ℕ → ℕ
  strictMono_subseq : StrictMono subseq
  ae_tendstoUniformlyOn : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, TendstoUniformlyOn (fun m t ↦
    (approx.elem (subseq m)).integral W t ω) (fun t ↦ I t ω) atTop (Iic T)

private theorem isItoIntegral_of_tendstoInMeasure
    {hW : IsFilteredPreBrownianReal ℱ W P} {hH : BrownianIntegrable ℱ P H}
    (h : SimpleHoldingApprox ℱ P W H hW hH) (hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω)
    (hT : ∀ T : ℝ≥0, TendstoInMeasure P (fun m ↦ Finance.simpleGains (h.elem m).dates
      (h.elem m).n (h.elem m).positions W T) atTop (I T)) :
    IsItoIntegral ℱ P W H I :=
  ⟨hH.isStronglyPredictable, hIcont, fun T ↦
    ⟨fun m ↦ (h.elem m).n, fun m ↦ (h.elem m).dates, fun m ↦ (h.elem m).positions,
      fun m ↦ (h.strictMonoOn_dates m).monotoneOn, fun m ↦ (h.elem m).measurable_positions,
      fun ε hε ↦ by
        simpa only [ElementaryIntegrand.toProcess_eq_simpleHolding] using h.tendsto_energy T ε hε,
      hT T⟩⟩

private theorem exists_itoIntegralApprox
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    Nonempty (ItoIntegralApprox ℱ P W H hW hH) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  obtain ⟨I, hIm, hIp, hIlim, hIunif, φ, hφ, hIpath⟩ :=
    exists_continuous_martingale_of_cauchySeq_Lp h.martingale
      (fun m ↦ hcont.mono fun _ hω ↦ (h.elem m).continuous_integral hω)
      h.memLp fun T ↦ (h.tendsto_l2Integral T).cauchySeq
  have hIto : IsItoIntegral ℱ P W H I :=
    isItoIntegral_of_tendstoInMeasure h (hIpath.mono fun _ hpath ↦ hpath.1) fun t ↦ by
      simpa only [ElementaryIntegrand.integral_eq_simpleGains] using
        tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hIlim t).2
  exact ⟨⟨I, h, hIto, hIp, hIm, fun T ↦ (hIlim T).2, hIunif, φ, hφ,
    hIpath.mono fun _ hpath ↦ hpath.2⟩⟩

/-- **Existence and uniform approximation of the `L²` Brownian Itô integral**: every
`BrownianIntegrable` integrand against a filtered pre-Brownian motion `W` with a.s. continuous
paths admits a predictable continuous martingale Itô integral `I` on the raw filtration, together
with a `SimpleHoldingApprox` sequence approximating `I` in `L²(P)` at every horizon `T`,
uniformly in probability on `[0, T]`, and along a subsequence a.s. uniformly on `[0, T]`. -/
theorem _root_.TauCeti.BrownianIntegrable.exists_isItoIntegral_approx
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    ∃ (I : ℝ≥0 → Ω → ℝ) (h : SimpleHoldingApprox ℱ P W H hW hH),
      IsItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I ∧ Martingale I ℱ P ∧
      (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm ((h.elem m).integral W T - I T) 2 P) atTop (𝓝 0)) ∧
      (∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦
        P {ω | ∃ t ≤ T, (ε : ℝ) < ‖(h.elem m).integral W t ω - I t ω‖}) atTop (𝓝 0)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun m t ↦ (h.elem (φ m)).integral W t ω)
          (fun t ↦ I t ω) atTop (Iic T) := by
  obtain ⟨h⟩ := exists_itoIntegralApprox hW hcont hH
  exact ⟨h.I, h.approx, h.isItoIntegral, h.isStronglyPredictable, h.martingale,
    h.tendsto_l2_gains, h.tendsto_unif_inMeasure, h.subseq, h.strictMono_subseq,
    h.ae_tendstoUniformlyOn⟩

/-- **Existence of the Itô integral for square-integrable integrands.** Against a pre-Brownian
motion relative to the filtration with almost surely continuous paths, every predictable
integrand with finite expected square energy on every finite horizon has an Itô integral which
is a predictable martingale. No usual conditions on the filtration are assumed. -/
theorem _root_.TauCeti.BrownianIntegrable.exists_isItoIntegral (hH : BrownianIntegrable ℱ P H)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω) :
    ∃ I, IsItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I ∧ Martingale I ℱ P := by
  obtain ⟨h⟩ := exists_itoIntegralApprox hW hWc hH
  exact ⟨h.I, h.isItoIntegral, h.isStronglyPredictable, h.martingale⟩

/-- Every Itô integral agrees `P`-a.s. at horizon `T` with `hW.l2Integral T`, requiring square
integrability of `H` only through horizon `T` and without assuming path continuity of `W`. -/
theorem IsItoIntegral.ae_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    I T =ᵐ[P] hW.l2Integral T
      (((ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hH).toLp
        (Function.uncurry H)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let K : ℝ≥0 → Ω → ℝ :=
    fun u ω ↦ (Ioc 0 T ×ˢ (univ : Set Ω)).indicator (Function.uncurry H) (u, ω)
  have hK_bi : BrownianIntegrable ℱ P K :=
    brownianIntegrable_indicator_of_subset_Ioc_prod hI.isStronglyPredictable
      (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ) Subset.rfl
      (hH.mono_measure Measure.restrict_le_self)
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hK_bi
  have hKH_prod : Function.uncurry K =ᵐ[(timeMeasure T).prod P] Function.uncurry H :=
    (ae_mem_Ioc_timeMeasure_prod P T).mono fun ⟨u, ω⟩ hu ↦ by simp [K, hu]
  have henergy (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun m ↦ P {ω | ε ≤ ∫⁻ s,
      ‖(h.elem m).toProcess s ω - H s ω‖ₑ ^ 2 ∂timeMeasure T})
      atTop (𝓝 0) :=
    MeasureTheory.tendsto_measure_lintegral_enorm_sub_sq_of_ae_prod hKH_prod
      (h.tendsto_energy T ε hε)
  have hLp : (hK_bi.memLp_predictableMeasure T).toLp (Function.uncurry K) =
      ((ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hH).toLp
        (Function.uncurry H) :=
    MemLp.toLp_congr _ _ ((ℱ.ae_eq_predictableMeasure_iff P hK_bi.isStronglyPredictable.measurable
      hI.isStronglyPredictable.measurable T).2 hKH_prod)
  simpa only [hLp] using hI.ae_eq_of_tendstoInMeasure hW
    (fun m ↦ (h.strictMonoOn_dates m).monotoneOn) (fun m ↦ (h.elem m).measurable_positions)
    (fun ε hε ↦ by
      simpa only [ElementaryIntegrand.toProcess_eq_simpleHolding] using henergy ε hε)
    (by
      simpa only [ElementaryIntegrand.integral_eq_simpleGains, hLp] using
        h.tendstoInMeasure_l2Integral T)

/-- **Multiplier rule on `(s, u]` (fixed-time `L²` form).** For a square-integrable
`ℱ s`-measurable random variable `ξ` (in particular any bounded `ℱ s`-measurable random variable),
any Itô integral of `(Ioc s u).indicator (fun _ ↦ ξ ω)` agrees almost surely at each time `t`
with `ξ * (W (min u t) - W (min s t))`. Path continuity of `W` is not required. -/
theorem IsFilteredPreBrownianReal.ae_eq_mul_sub_of_isItoIntegral_indicator_Ioc
    (hW : IsFilteredPreBrownianReal ℱ W P)
    {s u : ℝ≥0} (hsu : s ≤ u) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ s] ξ)
    (hξ₂ : MemLp ξ 2 P)
    (hI : IsItoIntegral ℱ P W (fun t ω ↦ (Ioc s u).indicator (fun _ ↦ ξ ω) t) I) (t : ℝ≥0) :
    I t =ᵐ[P] fun ω ↦ ξ ω * (W (min u t) ω - W (min s t) ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi := TauCeti.brownianIntegrable_indicator_Ioc hξ hξ₂ (ℱ := ℱ) (P := P) (s := s) (u := u)
  have hL := (hI.ae_eq_l2Integral hW (hbi.memLp_timeMeasure t)).trans
    (hW.coeFn_l2Integral_indicator_Ioc t s u hξ (hbi.memLp_predictableMeasure t))
  filter_upwards [hL] with ω hω
  rw [hω]
  by_cases hst : s ≤ t
  · simp [min_eq_left hst, max_eq_right (le_min hsu hst)]
  · have hts : t ≤ s := (not_le.mp hst).le
    simp [min_eq_right hts, min_eq_right (hts.trans hsu), max_eq_left hts]

/-- **L² characterization of Itô integrals.** For a Brownian-integrable integrand `H`, an almost
surely continuous process `I` is an Itô integral of `H` if and only if `I T` agrees almost surely
with the terminal `L²` integral `hW.l2Integral T` at every horizon `T`. Path continuity of `W` is
not required. -/
theorem IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_l2Integral
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω)) :
    IsItoIntegral ℱ P W H I ↔
      ∀ T : ℝ≥0, I T =ᵐ[P]
        hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) := by
  refine ⟨fun hI T ↦ hI.ae_eq_l2Integral hW (hH.memLp_timeMeasure T), fun hT ↦ ?_⟩
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  exact isItoIntegral_of_tendstoInMeasure h hIcont fun T ↦ by
    simpa only [ElementaryIntegrand.integral_eq_simpleGains] using
      (h.tendstoInMeasure_l2Integral T).congr_right (hT T).symm

/-- **The martingale property of the Itô integral.** Against a pre-Brownian motion relative to
the filtration, an adapted Itô integral of a Brownian-integrable integrand is a martingale.
Neither path continuity of the integrator nor usual conditions on the filtration are needed. -/
theorem IsItoIntegral.martingale (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIa : StronglyAdapted ℱ I) : Martingale I ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨Z, hZ, hZeq, -⟩ := hW.exists_martingale_l2Integral hH.memLp_predictableMeasure
  exact hZ.congr hIa fun t ↦ (hZeq t).trans (hI.ae_eq_l2Integral hW (hH.memLp_timeMeasure t)).symm

/-- An Itô integral is square integrable at horizon `t` whenever the integrand has finite expected
square energy through horizon `t`. -/
theorem IsItoIntegral.memLp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P)) :
    MemLp (I t) 2 P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (Lp.memLp _).ae_eq (hI.ae_eq_l2Integral hW hH).symm

/-- **The Itô isometry**, in `L²` norms. Against a pre-Brownian motion relative to the
filtration, the `L²(P)` norm at time `t` of an Itô integral of an integrand square-integrable
through `t` is the `L²` norm of the integrand for Lebesgue time on `(0,t]` times `P`. -/
theorem IsItoIntegral.eLpNorm_eq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P)) :
    eLpNorm (I t) 2 P = eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHp := (ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable t 2).mpr hH
  rw [eLpNorm_congr_ae (hI.ae_eq_l2Integral hW hH)]
  exact hW.eLpNorm_l2Integral t hI.isStronglyPredictable hHp

/-- **The Itô isometry.** Against a pre-Brownian motion relative to the filtration, an Itô
integral `I` of an integrand square-integrable through `t` satisfies
`E[I_t²] = E ∫_(0,t] H_s² ds`. -/
theorem IsItoIntegral.integral_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P)) :
    ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  have hH₂ : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure t).prod P) :=
    (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have h := congrArg (fun x ↦ x.toReal ^ 2) (hI.eLpNorm_eq hW hH)
  simp only [← integral_norm_sq_eq_toReal_eLpNorm_sq (hI.memLp hW hH).aestronglyMeasurable,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq hH₂, Real.norm_eq_abs, sq_abs] at h
  exact h

namespace IsItoIntegral

variable {K J : ℝ≥0 → Ω → ℝ}

/-- At horizon `T`, the `L²(P)` class of `I T` equals `hW.l2Integral T` applied to `H`,
requiring square integrability only through horizon `T` and without assuming path continuity of
`W`. -/
theorem toLp_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P)) :
    (hI.memLp hW hH).toLp (I T) =
      hW.l2Integral T
        (((ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hH).toLp
          (Function.uncurry H)) :=
  Lp.ext ((hI.memLp hW hH).coeFn_toLp.trans (hI.ae_eq_l2Integral hW hH))

private theorem memLp_indicator_Ioc_prod (ℱ : Filtration ℝ≥0 mΩ) {s t : ℝ≥0} {A : Set Ω}
    (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    MemLp (Function.uncurry fun u ω ↦ (Ioc s t ×ˢ A).indicator (Function.uncurry H) (u, ω)) 2
      ((timeMeasure t).prod P) :=
  (memLp_indicator_iff_restrict
    ((measurableSet_Ioc (a := s) (b := t)).prod (ℱ.le s A hA)).nullMeasurableSet).2 hH

/-- **`(s, t]`-increment `L²`-seminorm Itô isometry**: for `s ≤ t`, `eLpNorm (I t - I s) 2 P` equals
the `L²((timeMeasure t).prod P)` seminorm of `H · 1_{(s, t]}`, requiring square integrability only
on `(s, t]` and without path continuity of `W`. -/
theorem eLpNorm_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ univ))) :
    eLpNorm (I t - I s) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (Ioc s t).indicator (H · p.2) p.1) 2
        ((timeMeasure t).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have heq := (hI.indicator_Ioc_prod hW hst MeasurableSet.univ).eLpNorm_eq hW
    (memLp_indicator_Ioc_prod ℱ MeasurableSet.univ hH)
  have hL : (fun ω ↦ (univ : Set Ω).indicator (fun ω ↦ I (min t t) ω - I (min s t) ω) ω) =
      I t - I s := by
    simp [min_eq_left hst, Pi.sub_def]
  have hR : (Function.uncurry fun u ω ↦
      (Ioc s t ×ˢ (univ : Set Ω)).indicator (Function.uncurry H) (u, ω)) =
      fun p : ℝ≥0 × Ω ↦ (Ioc s t).indicator (H · p.2) p.1 := by
    ext ⟨u, ω⟩
    exact Set.indicator_prod_univ (Ioc s t) (Function.uncurry H) u ω
  simpa only [hL, hR] using heq

/-- The `L²(P)` distance between the elementary gains of a left-measurable simple strategy on a
nondecreasing grid and an Itô integral of `K` equals the `L²((timeMeasure T).prod P)` distance
between their integrands, requiring square integrability only of the holding and `K` through
horizon `T` and without assuming path continuity of `W`. -/
theorem eLpNorm_simpleGains_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W K I)
    {n : ℕ} {γ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} (hγ : MonotoneOn γ (Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (γ j)] (a j))
    {T : ℝ≥0}
    (haH : MemLp (Function.uncurry (Finance.simpleHolding γ n a)) 2 ((timeMeasure T).prod P))
    (hK : MemLp (Function.uncurry K) 2 ((timeMeasure T).prod P)) :
    eLpNorm (Finance.simpleGains γ n a W T - I T) 2 P =
      eLpNorm (fun p ↦ Finance.simpleHolding γ n a p.1 p.2 - K p.1 p.2) 2
        ((timeMeasure T).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pred : MemLp (Function.uncurry (Finance.simpleHolding γ n a)) 2
      (ℱ.predictableMeasure P T) :=
    (ℱ.memLp_predictableMeasure_iff P (Finance.isStronglyPredictable_simpleHolding ha) T 2).mpr haH
  have hK_pred : MemLp (Function.uncurry K) 2 (ℱ.predictableMeasure P T) :=
    (ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hK
  rw [eLpNorm_congr_ae
    ((hW.coeFn_l2Integral_simpleHolding hγ ha T ha_pred).symm.sub
      (hI.ae_eq_l2Integral hW hK))]
  simpa only [Function.uncurry_def, Pi.sub_def] using
    hW.eLpNorm_l2Integral_sub T (Finance.isStronglyPredictable_simpleHolding ha)
      hI.isStronglyPredictable ha_pred hK_pred

/-- **Polarized Itô isometry**: `E[I T · J T] = E[∫_{(0, T]} H K]` for integrands
square-integrable through horizon `T`, without assuming path continuity of `W`. -/
theorem integral_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (hK : MemLp (Function.uncurry K) 2 ((timeMeasure T).prod P)) :
    ∫ ω, I T ω * J T ω ∂P = ∫ p, H p.1 p.2 * K p.1 p.2 ∂(timeMeasure T).prod P := by
  have hHp := (ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hH
  have hKp := (ℱ.memLp_predictableMeasure_iff P hJ.isStronglyPredictable T 2).mpr hK
  have hmap := (hW.l2Integral T).inner_map_map (hKp.toLp (Function.uncurry K))
    (hHp.toLp (Function.uncurry H))
  have hRHS : ⟪hKp.toLp (Function.uncurry K), hHp.toLp (Function.uncurry H)⟫_ℝ =
      ∫ p, ⟪K p.1 p.2, H p.1 p.2⟫_ℝ ∂ℱ.predictableMeasure P T := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact L2.toLp_inner_of_ae_eq hKp hHp.coeFn_toLp
  rw [← hJ.toLp_eq_l2Integral hW hK, ← hI.toLp_eq_l2Integral hW hH,
    L2.toLp_inner_of_ae_eq (hJ.memLp hW hK) (hI.memLp hW hH).coeFn_toLp, hRHS] at hmap
  simp only [RCLike.inner_apply, conj_trivial] at hmap
  exact hmap.trans (ℱ.integral_predictableMeasure P
    (hI.isStronglyPredictable.mul hJ.isStronglyPredictable) T)

/-- **`(s, t]`-increment square integrability on `ℱ s`-events**: for `s ≤ t` and any
`ℱ s`-measurable event `A`, `I t - I s` is square integrable on `P.restrict A` whenever `H`
is square integrable on `(s, t] × A`, without assuming path continuity of `W` or adaptedness of
`I`. -/
theorem memLp_sub_restrict (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    MemLp (fun ω ↦ I t ω - I s ω) 2 (P.restrict A) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem := (hI.indicator_Ioc_prod hW hst hA).memLp hW (memLp_indicator_Ioc_prod ℱ hA hH)
  simp only [min_self, min_eq_left hst] at hmem
  exact (memLp_indicator_iff_restrict (ℱ.le s A hA).nullMeasurableSet).1 hmem

/-- **Set-integral increment energy of the Brownian Itô integral**: for `s ≤ t` and any `ℱ s`-
measurable event `A`, the set integral of `(I t - I s)²` over `A` equals the expected square energy
of `H` over `(s, t] × A`, requiring square integrability only on `(s, t] × A` and without
assuming path continuity of `W` or adaptedness of `I`. -/
theorem setIntegral_sub_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    ∫ ω in A, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p in Ioc s t ×ˢ A, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsq := (hI.indicator_Ioc_prod hW hst hA).integral_sq hW (memLp_indicator_Ioc_prod ℱ hA hH)
  have hL : (fun ω ↦ A.indicator (fun ω ↦ I (min t t) ω - I (min s t) ω) ω ^ 2) =
      A.indicator (fun ω ↦ (I t ω - I s ω) ^ 2) := by
    simp only [min_self, min_eq_left hst]
    exact (Set.indicator_comp_of_zero (g := fun x : ℝ ↦ x ^ 2) (s := A) (f := fun ω ↦ I t ω - I s ω)
      (zero_pow two_ne_zero)).symm
  rw [hL, integral_indicator (ℱ.le s A hA)] at hsq
  rw [hsq, ← integral_indicator ((measurableSet_Ioc (a := s) (b := t)).prod (ℱ.le s A hA))]
  congr 1
  exact (Set.indicator_comp_of_zero (g := fun x : ℝ ↦ x ^ 2) (s := Ioc s t ×ˢ A)
    (f := Function.uncurry H) (zero_pow two_ne_zero)).symm

/-- **`(s, t]`-increment Bochner-integral Itô isometry**: for `s ≤ t`,
`E[(I t - I s)²] = E[∫_{(s, t]} H²]`, requiring square integrability only on `(s, t]` and without
assuming path continuity of `W`. -/
theorem integral_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ univ))) :
    ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioc s t).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
  have h := hI.setIntegral_sub_sq hW hst MeasurableSet.univ hH
  rw [setIntegral_univ, ← integral_indicator
    ((measurableSet_Ioc (a := s) (b := t)).prod MeasurableSet.univ)] at h
  refine h.trans (integral_congr_ae (.of_forall fun ⟨u, ω⟩ ↦ ?_))
  exact (Set.indicator_prod_univ (Ioc s t) (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) u ω).trans
    (congrFun (Set.indicator_comp_of_zero (g := fun x : ℝ ↦ x ^ 2) (s := Ioc s t) (f := (H · ω))
      (zero_pow two_ne_zero)) u)

/-- For `s ≤ t ≤ T` and any `ℱ s`-measurable event `A`, the weighted predictable measure
`(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)` assigns to the predictable
rectangle `(s, t] ×ˢ A` the increment energy `ENNReal.ofReal (∫ ω in A, (I t ω - I s ω) ^ 2 ∂P)`,
requiring square integrability only on `(s, t] × A` and without assuming path continuity of `W`.
-/
theorem predictableMeasure_withDensity_Ioc_prod (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {T s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A))) :
    ((ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)) (Ioc s t ×ˢ A) =
      ENNReal.ofReal (∫ ω in A, (I t ω - I s ω) ^ 2 ∂P) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hres_time : (timeMeasure T).restrict (Ioc s t) = (timeMeasure t).restrict (Ioc s t) := by
    rw [← timeMeasure_restrict_of_le ht,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_left zero_le)]
  have hres : ((timeMeasure T).prod P).restrict (Ioc s t ×ˢ A) =
      ((timeMeasure t).prod P).restrict (Ioc s t ×ˢ A) := by
    rw [← Measure.prod_restrict (Ioc s t) A, ← Measure.prod_restrict (Ioc s t) A, hres_time]
  have hint : IntegrableOn (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2) (Ioc s t ×ˢ A)
      ((timeMeasure t).prod P) :=
    hH.integrable_sq
  have hS : MeasurableSet[ℱ.predictable] (Ioc s t ×ˢ A) := measurableSet_predictable_Ioc_prod s t hA
  have hm : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ₑ ^ 2) :=
    hI.isStronglyPredictable.measurable.eNorm.pow_const 2
  rw [withDensity_apply _ hS, ℱ.predictableMeasure_def,
    setLIntegral_trim_ae ℱ.predictable_le_prod hm.aemeasurable hS, hres]
  simp_rw [Real.enorm_sq_eq_ofReal_sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _),
    hI.setIntegral_sub_sq hW hst hA hH]

/-- For any `s ≤ t`, `T : ℝ≥0`, and `ℱ s`-measurable event `A`, the weighted predictable measure
`(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)` assigns to the predictable
rectangle `(s, t] ×ˢ A` the clipped increment energy
`ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P)`, requiring square
integrability only on `((timeMeasure T).prod P).restrict (Ioc s t ×ˢ A)` and without assuming path
continuity of `W`. -/
theorem predictableMeasure_withDensity_Ioc_prod_min (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure T).prod P).restrict (Ioc s t ×ˢ A))) :
    ((ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)) (Ioc s t ×ˢ A) =
      ENNReal.ofReal (∫ ω in A, (I (min t T) ω - I (min s T) ω) ^ 2 ∂P) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hν_ae : ∀ᵐ p ∂((ℱ.predictableMeasure P T).withDensity fun p ↦ ‖H p.1 p.2‖ₑ ^ 2),
      p ∈ Ioc 0 T ×ˢ (univ : Set Ω) :=
    withDensity_absolutelyContinuous _ _ (ℱ.ae_mem_Ioc_prod_predictableMeasure P T)
  rw [← Measure.measure_inter_eq_of_ae hν_ae, Set.prod_inter_prod, univ_inter, Set.Ioc_inter_Ioc,
    max_eq_right zero_le, min_comm T t]
  rcases le_or_gt s T with hsT | hTs
  · rw [min_eq_left hsT]
    refine hI.predictableMeasure_withDensity_Ioc_prod hW (le_min hst hsT) (min_le_right t T) hA ?_
    exact hH.mono_measure (Measure.restrict_mono (prod_mono (Ioc_subset_Ioc_right (min_le_left t T))
      Subset.rfl) (Measure.prod_mono (timeMeasure_mono (min_le_right t T)) le_rfl))
  · simp only [min_eq_right hTs.le, min_eq_right (hTs.le.trans hst),
      Ioc_eq_empty_of_le hTs.le, empty_prod, measure_empty, sub_self,
      zero_pow (by norm_num : 2 ≠ 0), integral_zero, ENNReal.ofReal_zero]

/-- **Predictable-measure characterization of the Brownian Itô integral**: on the predictable
σ-algebra up to horizon `T`, `(ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)`
is the unique measure assigning zero mass to `{0} ×ˢ univ` and `(T, ∞) ×ˢ univ` and assigning to
every predictable rectangle `(s, t] ×ˢ A` (`s ≤ t ≤ T`, `A ∈ ℱ s`) the increment energy
`∫ ω in A, (I t ω - I s ω) ^ 2 ∂P`. -/
theorem eq_predictableMeasure_withDensity_iff (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {T : ℝ≥0}
    (hH : MemLp (Function.uncurry H) 2 ((timeMeasure T).prod P))
    (μ : @Measure (ℝ≥0 × Ω) ℱ.predictable) :
    μ = (ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2) ↔
      μ ({0} ×ˢ univ) = 0 ∧ μ (Ioi T ×ˢ univ) = 0 ∧
        ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ s] A →
          μ (Ioc s t ×ˢ A) = ENNReal.ofReal (∫ ω in A, (I t ω - I s ω) ^ 2 ∂P) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ν : @Measure (ℝ≥0 × Ω) ℱ.predictable :=
    (ℱ.predictableMeasure P T).withDensity (fun p ↦ ‖H p.1 p.2‖ₑ ^ 2)
  have hH_pred : MemLp (Function.uncurry H) 2 (ℱ.predictableMeasure P T) :=
    (ℱ.memLp_predictableMeasure_iff P hI.isStronglyPredictable T 2).mpr hH
  have : IsFiniteMeasure ν := by
    simpa only [ν, Real.enorm_sq_eq_ofReal_sq, Function.uncurry_def] using
      isFiniteMeasure_withDensity_ofReal hH_pred.integrable_sq.hasFiniteIntegral
  have hcompl : (Ioc 0 T ×ˢ (univ : Set Ω))ᶜ = ({0} ×ˢ univ) ∪ (Ioi T ×ˢ univ) := by
    ext ⟨u, ω⟩
    simp only [mem_compl_iff, mem_prod, mem_Ioc, mem_univ, and_true, not_and_or, not_lt, not_le,
      nonpos_iff_eq_zero, mem_union, mem_singleton_iff, mem_Ioi]
  have hν_compl : ν (Ioc 0 T ×ˢ (univ : Set Ω))ᶜ = 0 :=
    mem_ae_iff.1 <| (withDensity_absolutelyContinuous _ _).ae_le
      (ℱ.ae_mem_Ioc_prod_predictableMeasure P T)
  obtain ⟨hν0, hνT⟩ := measure_union_null_iff.1 (hcompl ▸ hν_compl)
  have hνIoc : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ ⦃A : Set Ω⦄, MeasurableSet[ℱ s] A →
      ν (Ioc s t ×ˢ A) = ENNReal.ofReal (∫ ω in A, (I t ω - I s ω) ^ 2 ∂P) :=
    fun s t hst ht A hA ↦ hI.predictableMeasure_withDensity_Ioc_prod hW hst ht hA
      (hH.mono_measure (Measure.restrict_le_self.trans (Measure.prod_mono (timeMeasure_mono ht)
        le_rfl)))
  constructor
  · rintro rfl
    exact ⟨hν0, hνT, hνIoc⟩
  · rintro ⟨hμ0, hμT, hμIoc⟩
    have hμ_compl : μ (Ioc 0 T ×ˢ (univ : Set Ω))ᶜ = 0 :=
      hcompl ▸ measure_union_null_iff.2 ⟨hμ0, hμT⟩
    symm
    exact ℱ.ext_predictable_of_Ioc_prod hν_compl hμ_compl fun s t hst ht A hA ↦
      (hνIoc hst ht hA).trans (hμIoc hst ht hA).symm

/-- **Conditional increment isometry of the Brownian Itô integral**: for `s ≤ t`,
`E[(I t - I s)² | ℱ s] = E[∫_(s, t] H u ^ 2 du | ℱ s]` almost surely, requiring square
integrability only on `(s, t]` and without assuming path continuity of `W` or adaptedness of `I`.
-/
theorem condExp_sub_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    (hH : MemLp (Function.uncurry H) 2 (((timeMeasure t).prod P).restrict (Ioc s t ×ˢ univ))) :
    P[fun ω ↦ (I t ω - I s ω) ^ 2 | ℱ s] =ᵐ[P]
      P[fun ω ↦ ∫ u in Ioc s t, H u ω ^ 2 ∂timeMeasure t | ℱ s] := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hI_mem : MemLp (fun ω ↦ I t ω - I s ω) 2 P := by
    simpa only [Measure.restrict_univ] using hI.memLp_sub_restrict hW hst MeasurableSet.univ hH
  have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
      (((timeMeasure t).restrict (Ioc s t)).prod P) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hH.integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    hI_mem.integrable_sq (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hA_int : Integrable (fun p : ℝ≥0 × Ω ↦ H p.1 p.2 ^ 2)
      (((timeMeasure t).restrict (Ioc s t)).prod (P.restrict A)) :=
    hprod_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [setIntegral_condExp (ℱ.le s) hprod_int.integral_prod_right hA,
    hI.setIntegral_sub_sq hW hst hA
      (hH.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl (subset_univ A)) le_rfl)),
    ← Measure.prod_restrict (Ioc s t) A, integral_prod_symm _ hA_int]

end IsItoIntegral

end TauCeti.Probability
