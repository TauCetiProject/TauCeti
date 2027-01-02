/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
public import TauCeti.Probability.BrownianMotion.Integral.Simple
import TauCeti.Analysis.SpecialFunctions.Pow.ENorm
import TauCeti.Analysis.MeanInequalities.Pow
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.Probability.BrownianMotion.Integral.Process
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Finance.SimpleStrategy.Energy
import TauCeti.Probability.Martingale.ContinuousLimit
import TauCeti.Probability.Martingale.MaximalInequality.Lp

/-!
# Existence of the Itô integral for square-integrable integrands and the Itô isometry

For a pre-Brownian motion `W` relative to a filtration and a predictable integrand `H` with
finite expected square energy on every finite horizon (`TauCeti.BrownianIntegrable`), this file
constructs the Itô integral of `H` against `W`, identifies it with the terminal `L²` integral
`TauCeti.Probability.IsFilteredPreBrownianReal.l2Integral`, and proves the Itô isometry.

* `TauCeti.BrownianIntegrable.exists_isItoIntegral`: `H` has an Itô integral which is a predictable
  martingale. When `W` has almost surely continuous paths,
  `TauCeti.BrownianIntegrable.exists_isItoIntegral_approx` approximates it simultaneously on every
  finite horizon by one sequence of bounded simple strategies in `L²`, uniformly in probability on
  `[0, T]`, and along a subsequence a.s. uniformly on `[0, T]`.
* `TauCeti.Probability.IsItoIntegral.ae_eq_l2Integral`,
  `TauCeti.Probability.IsItoIntegral.toLp_eq_l2Integral`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_ae_eq_l2Integral`, and
  `TauCeti.Probability.IsFilteredPreBrownianReal.ae_eq_mul_sub_of_isItoIntegral_indicator_Ioc`:
  every Itô integral of `H` agrees almost surely (and in `L²(P)`) at each horizon `T` with
  `hW.l2Integral T`, characterizing `IsItoIntegral` for `BrownianIntegrable` integrands, together
  with the fixed-time `L²` `ℱ s`-measurable multiplier rule on `(s, u]`.
* `TauCeti.Probability.IsItoIntegral.martingale`: every adapted Itô integral of `H` is a
  martingale. `TauCeti.Probability.IsItoIntegral.condExp_ae_eq` is its conditional form, without
  adaptedness.
* `TauCeti.Probability.IsItoIntegral.memLp`, `TauCeti.Probability.IsItoIntegral.eLpNorm_eq`,
  `TauCeti.Probability.IsItoIntegral.integral_sq`, `eLpNorm_sub_eq`,
  `eLpNorm_simpleGains_sub_eq`, `integral_mul`, `integral_sub_sq`: `L²(P)` membership, the Itô
  isometry (in `L²` norm, Bochner square, polarized, `(s, t]`-increment, and elementary-strategy
  comparison forms).
* `TauCeti.Probability.IsItoIntegral.exists_brownianIntegrable_cutoff`: if the energy of `H` on
  `(0, t]` is finite, an Itô integral of `H` agrees on `[0, t]` with one of a Brownian-integrable
  integrand.
* `TauCeti.Probability.IsItoIntegral.lintegral_eNorm_sq_le`: the Itô isometry as an inequality, for
  integrands whose energy may be infinite. For an integrand bounded by `C` it gives
  `E|I_t|² ≤ C² t` (`TauCeti.Probability.IsItoIntegral.lintegral_eNorm_sq_le_of_bound`).
* `TauCeti.Probability.IsItoIntegral.lintegral_eNorm_integral_add_sq_le`: a bound for the second
  moment of `∫_(0,t] β ds + I_t` by the energies of `β` and `H` on `(0, t]`.
* `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_sq_le` and
  `TauCeti.Probability.IsItoIntegral.lintegral_iSup_eNorm_add_integral_add_sq_le`: the corresponding
  bounds for `sup_(s ≤ t) |I_s|` and for the running maximum of an Itô process with an initial
  value.
* `TauCeti.Probability.IsItoIntegral.integral_mul_eq_inner_l2Integral`: for Itô integrals `I`
  against `W` and `J` against a second pre-Brownian motion `W'` relative to the same filtration,
  `E[I T · J T]` is the `L²(P)` inner product of the two terminal `L²` integrals.

The integral is the limit of the elementary integrals of bounded simple holdings approximating
`H` in `L²` of the trimmed predictable measure on every finite horizon, identified via
`hW.l2Integral`. Their elementary integrals converge in `L²(P)` at every time to `hW.l2Integral`,
and, when `W` has continuous paths, `MeasureTheory.exists_continuous_martingale_of_cauchySeq_Lp`
selects a predictable version with almost surely continuous paths and uniform approximation on
compact horizons. In general `W` is replaced by a modification with almost surely continuous paths,
which has the same Itô integrals. Any Itô integral agrees almost surely at each time with
`hW.l2Integral` by `TauCeti.Probability.IsItoIntegral.ae_eq_of_tendstoInMeasure`, which yields the
isometry and, combined with
`TauCeti.Probability.IsFilteredPreBrownianReal.exists_martingale_l2Integral` for an adapted limit,
the martingale property.

Neither usual conditions on the filtration nor path continuity of `W` are needed for existence, the
isometry, `l2Integral` identification, and martingale property; only the uniform approximation uses
continuous paths. Adaptedness is needed for the martingale property because an Itô integral is
determined only up to indistinguishability, and an arbitrary indistinguishable version need not be
adapted to a raw filtration.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.B (Proposition 3.2.10) and §3.2.D.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology InnerProductSpace TauCeti.SimpleProcess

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
    eLpNorm ((approx.elem m ● W) T - I T) 2 P) atTop (𝓝 0)
  tendsto_unif_inMeasure : ∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦ P {ω | ∃ t ≤ T,
    (ε : ℝ) < ‖(approx.elem m ● W) t ω - I t ω‖}) atTop (𝓝 0)
  subseq : ℕ → ℕ
  strictMono_subseq : StrictMono subseq
  ae_tendstoUniformlyOn : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, TendstoUniformlyOn (fun m t ↦
    (approx.elem (subseq m) ● W) t ω) (fun t ↦ I t ω) atTop (Iic T)

private theorem isItoIntegral_of_tendstoInMeasure
    {hW : IsFilteredPreBrownianReal ℱ W P} {hH : BrownianIntegrable ℱ P H}
    (h : SimpleHoldingApprox ℱ P W H hW hH) (hIcont : ∀ᵐ ω ∂P, Continuous fun t ↦ I t ω)
    (hT : ∀ T : ℝ≥0, TendstoInMeasure P (fun m ↦ (h.elem m ● W) T) atTop (I T)) :
    IsItoIntegral ℱ P W H I :=
  isItoIntegral_of_exists_simpleProcess_approx hH.isStronglyPredictable hIcont
    fun T ↦ ⟨h.elem, h.tendsto_energy T, hT T⟩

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
    isItoIntegral_of_tendstoInMeasure h (hIpath.mono fun _ hpath ↦ hpath.1) fun t ↦
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (hIlim t).2
  exact ⟨⟨I, h, hIto, hIp, hIm, fun T ↦ (hIlim T).2,
    fun T ε hε ↦ tendstoUcp_iff_tendsto_measure_exists_lt_norm.1 hIunif T ε hε, φ, hφ,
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
      (∀ T : ℝ≥0, Tendsto (fun m ↦ eLpNorm ((h.elem m ● W) T - I T) 2 P) atTop (𝓝 0)) ∧
      (∀ (T : ℝ≥0) (ε : ℝ≥0), 0 < ε → Tendsto (fun m ↦
        P {ω | ∃ t ≤ T, (ε : ℝ) < ‖(h.elem m ● W) t ω - I t ω‖}) atTop (𝓝 0)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
        TendstoUniformlyOn (fun m t ↦ (h.elem (φ m) ● W) t ω)
          (fun t ↦ I t ω) atTop (Iic T) := by
  obtain ⟨h⟩ := exists_itoIntegralApprox hW hcont hH
  exact ⟨h.I, h.approx, h.isItoIntegral, h.isStronglyPredictable, h.martingale,
    h.tendsto_l2_gains, h.tendsto_unif_inMeasure, h.subseq, h.strictMono_subseq,
    h.ae_tendstoUniformlyOn⟩

/-- **Existence of the Itô integral for square-integrable integrands.** Against a pre-Brownian
motion relative to the filtration, every predictable integrand with finite expected square energy on
every finite horizon has an Itô integral which is a predictable martingale. Neither path continuity
of `W` nor usual conditions on the filtration are assumed. -/
theorem _root_.TauCeti.BrownianIntegrable.exists_isItoIntegral (hH : BrownianIntegrable ℱ P H)
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    ∃ I, IsItoIntegral ℱ P W H I ∧ IsStronglyPredictable ℱ I ∧ Martingale I ℱ P := by
  -- Integrate against a modification of `W` with almost surely continuous paths.
  obtain ⟨V, -, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_ae_eq
  obtain ⟨h⟩ := exists_itoIntegralApprox hV hVB.cont hH
  exact ⟨h.I, h.isItoIntegral.congr_integrator hVW, h.isStronglyPredictable, h.martingale⟩

/-- Every Itô integral of a `BrownianIntegrable` integrand agrees `P`-a.s. at horizon `T`
with `hW.l2Integral T`, without assuming path continuity of `W`. -/
theorem IsItoIntegral.ae_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    I T =ᵐ[P] hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  choose n τ a hτ ha hb _ helem using h.exists_elem_eq_ofGridSeq
  exact hI.ae_eq_of_tendstoInMeasure hW (fun m ↦ (hτ m).monotoneOn) ha
    (fun ε hε ↦ by simpa only [helem, SimpleProcess.coe_ofGridSeq] using h.tendsto_energy T ε hε)
    (by simpa only [helem, SimpleProcess.integral_ofGridSeq] using h.tendstoInMeasure_l2Integral T)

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
  have hL := (hI.ae_eq_l2Integral hW hbi t).trans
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
  refine ⟨fun hI T ↦ hI.ae_eq_l2Integral hW hH T, fun hT ↦ ?_⟩
  obtain ⟨h⟩ := hW.exists_simpleHoldingApprox hH
  exact isItoIntegral_of_tendstoInMeasure h hIcont fun T ↦
    (h.tendstoInMeasure_l2Integral T).congr_right (hT T).symm

/-- The conditional expectation of an Itô integral of a Brownian-integrable integrand, given an
earlier time, is its value at that time. The integral need not be adapted. -/
theorem IsItoIntegral.condExp_ae_eq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) {s t : ℝ≥0}
    (hst : s ≤ t) : P[I t | ℱ s] =ᵐ[P] I s := by
  obtain ⟨Z, hZ, hZL, -⟩ :=
    hW.exists_martingale_l2Integral fun t ↦ hH.memLp_predictableMeasure t
  have h (t : ℝ≥0) : I t =ᵐ[P] Z t := (hI.ae_eq_l2Integral hW hH t).trans (hZL t).symm
  exact (condExp_congr_ae (h t)).trans ((hZ.condExp_ae_eq hst).trans (h s).symm)

/-- **The martingale property of the Itô integral.** Against a pre-Brownian motion relative to
the filtration, an adapted Itô integral of a Brownian-integrable integrand is a martingale.
Neither path continuity of the integrator nor usual conditions on the filtration are needed. -/
theorem IsItoIntegral.martingale (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H)
    (hIa : StronglyAdapted ℱ I) : Martingale I ℱ P :=
  ⟨hIa, fun hst ↦ hI.condExp_ae_eq hW hH hst⟩

/-- An Itô integral of a Brownian-integrable integrand against a pre-Brownian motion relative to
the filtration is square integrable at every time. -/
theorem IsItoIntegral.memLp (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (I t) 2 P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact (Lp.memLp _).ae_eq (hI.ae_eq_l2Integral hW hH t).symm

/-- **The Itô isometry**, in `L²` norms. Against a pre-Brownian motion relative to the
filtration, the `L²(P)` norm at time `t` of an Itô integral of a Brownian-integrable integrand is
the `L²` norm of the integrand for Lebesgue time on `(0,t]` times `P`. -/
theorem IsItoIntegral.eLpNorm_eq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    eLpNorm (I t) 2 P = eLpNorm (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
  rw [eLpNorm_congr_ae (hI.ae_eq_l2Integral hW hH t)]
  exact hW.eLpNorm_l2Integral t hH.isStronglyPredictable (hH.memLp_predictableMeasure t)

/-- **The Itô isometry.** Against a pre-Brownian motion relative to the filtration, an Itô
integral `I` of a Brownian-integrable integrand `H` satisfies `E[I_t²] = E ∫_(0,t] H_s² ds`. -/
theorem IsItoIntegral.integral_sq (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∫ ω, I t ω ^ 2 ∂P = ∫ p, H p.1 p.2 ^ 2 ∂(timeMeasure t).prod P := by
  have hH₂ : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure t).prod P) :=
    (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have h := congrArg (fun x ↦ x.toReal ^ 2) (hI.eLpNorm_eq hW hH t)
  simp only [← integral_norm_sq_eq_toReal_eLpNorm_sq (hI.memLp hW hH t).aestronglyMeasurable,
    ← integral_norm_sq_eq_toReal_eLpNorm_sq hH₂, Real.norm_eq_abs, sq_abs] at h
  exact h

/-- Let `W` be a pre-Brownian motion relative to the filtration. If the energy of `H` on `(0, t]` is
finite, then an Itô integral of `H` against `W` agrees on `[0, t]` with an Itô integral of a
Brownian-integrable integrand whose energy on `(0, t]` is not larger. -/
theorem IsItoIntegral.exists_brownianIntegrable_cutoff (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0}
    (h : ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P ≠ ∞) :
    ∃ K J, BrownianIntegrable ℱ P K ∧ IsItoIntegral ℱ P W K J ∧ (∀ s ≤ t, J s = I s) ∧
      eLpNorm (Function.uncurry K) 2 ((timeMeasure t).prod P) ^ 2 ≤
        ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHm : AEStronglyMeasurable (Function.uncurry H) ((timeMeasure t).prod P) :=
    (hI.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hHt : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P) :=
    hHm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 h)
  let K : ℝ≥0 → Ω → ℝ := H - fun s ω ↦ (Ioi t).indicator (H · ω) s
  have hJ : IsItoIntegral ℱ P W K (I - fun s ω ↦ I s ω - I (min t s) ω) :=
    hI.sub (hI.indicator_Ioi hW t)
  have hKH : Function.uncurry K = (Iic t ×ˢ univ).indicator (Function.uncurry H) := by
    ext ⟨s, ω⟩
    by_cases hs : s ≤ t
    · simp [K, hs, not_lt.2 hs]
    · simp [K, hs, not_le.1 hs]
  refine ⟨K, _, ⟨hJ.isStronglyPredictable, fun T ↦ ?_⟩, hJ, fun s hs ↦ by ext; simp [hs], ?_⟩
  · rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def, hKH,
      memLp_indicator_iff_restrict (measurableSet_Iic.prod .univ).nullMeasurableSet,
      ← Measure.prod_restrict, Measure.restrict_univ, timeMeasure_restrict_Iic]
    exact hHt.mono_measure (Measure.prod_mono (timeMeasure_mono (min_le_left _ _)) le_rfl)
  · refine le_of_le_of_eq ?_ (eLpNorm_two_sq_eq_lintegral hHm)
    rw [hKH]
    exact pow_le_pow_left
      (eLpNorm_indicator_le _ (measurableSet_Iic.prod .univ).nullMeasurableSet) 2

/-- **The Itô isometry as an inequality.** For every Itô integral `I` of an integrand `H` against a
pre-Brownian motion relative to the filtration, `E|I_t|² ≤ E ∫_(0,t] |H_s|² ds`. The energy of `H`
need not be finite, neither up to `t` nor on longer horizons. -/
theorem IsItoIntegral.lintegral_eNorm_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P := by
  rcases eq_or_ne (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P) ∞ with h | h
  · exact h ▸ le_top
  obtain ⟨K, J, hK, hJ, hJI, hKH⟩ := hI.exists_brownianIntegrable_cutoff hW h
  rwa [← eLpNorm_two_sq_eq_lintegral (hI.aestronglyMeasurable hW.adapted t), ← hJI t le_rfl,
    hJ.eLpNorm_eq hW hK t]

/-- The second moment at time `t` of an Itô integral whose integrand is bounded by `C` almost
everywhere on `(0, t] × Ω` is at most `C ^ 2 * t`. -/
theorem IsItoIntegral.lintegral_eNorm_sq_le_of_bound (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) {t : ℝ≥0} {C : ℝ}
    (hC : ∀ᵐ p ∂(timeMeasure t).prod P, ‖H p.1 p.2‖ ≤ C) :
    ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C ^ 2 * t) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P ≤ ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P :=
        hI.lintegral_eNorm_sq_le hW t
    _ ≤ ∫⁻ _, ENNReal.ofReal (C ^ 2) ∂(timeMeasure t).prod P := by
        refine lintegral_mono_ae (hC.mono fun p hp ↦ ?_)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hp 2)
    _ = ENNReal.ofReal (C ^ 2 * t) := by
        rw [lintegral_const, ← univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ,
          mul_one, ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_coe_nnreal]

/-- **Doob's maximal inequality for Itô integrals.** For every Itô integral `I` of an integrand `H`
against a pre-Brownian motion relative to the filtration,
`E sup_(s ≤ t) |I_s|² ≤ 4 E ∫_(0,t] |H_s|² ds`. The energy of `H` may be infinite, and `I` need not
be adapted. -/
theorem IsItoIntegral.lintegral_iSup_eNorm_sq_le (hI : IsItoIntegral ℱ P W H I)
    (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0) :
    ∫⁻ ω, (⨆ s ≤ t, ‖I s ω‖ₑ) ^ 2 ∂P ≤
      4 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases eq_or_ne (∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P) ∞ with h | h
  · simp [h]
  obtain ⟨K, J, hK, hJ, hJI, hKH⟩ := hI.exists_brownianIntegrable_cutoff hW h
  -- Along countably many times, `J` agrees with the martingale `E[J_t | ℱ_s]`.
  obtain ⟨S, hS, hSt, hsup⟩ := exists_countable_subset_Iic_iSup_eNorm_ae_eq (T := t)
    (hI.ae_continuous.mono fun ω hω s _ ↦ hω.continuousWithinAt)
  have hM : Martingale (fun s ↦ P[J t | ℱ s]) ℱ P := martingale_condExp _ _ _
  have hSM : ∀ᵐ ω ∂P, ∀ s ∈ S, I s ω = P[J t | ℱ s] ω :=
    (ae_ball_iff hS).2 fun s hs ↦ by
      rw [← hJI s (hSt hs)]
      exact (hJ.condExp_ae_eq hW hK (hSt hs)).symm
  have hsup' : (fun ω ↦ ⨆ s ≤ t, ‖I s ω‖ₑ) =ᵐ[P] fun ω ↦ ⨆ s ∈ S, ‖P[J t | ℱ s] ω‖ₑ := by
    filter_upwards [hsup, hSM] with ω h1 h2
    rw [h1]
    exact biSup_congr fun s hs ↦ by rw [h2 s hs]
  have hD := hM.eLpNorm_biSup_eNorm_le hS (T := t) (fun s hs ↦ hSt hs) ENNReal.one_lt_two
    ENNReal.ofNat_ne_top
  rw [eLpNorm_congr_ae (hJ.condExp_ae_eq hW hK le_rfl), hJ.eLpNorm_eq hW hK t] at hD
  calc ∫⁻ ω, (⨆ s ≤ t, ‖I s ω‖ₑ) ^ 2 ∂P
      = eLpNorm (fun ω ↦ ⨆ s ∈ S, ‖P[J t | ℱ s] ω‖ₑ) 2 P ^ 2 := by
        rw [← eLpNorm_two_sq_eq_lintegral_sq (hI.aemeasurable_iSup_eNorm hW.adapted t),
          eLpNorm_congr_ae hsup']
    _ ≤ (2 / (2 - 1) * eLpNorm (Function.uncurry K) 2 ((timeMeasure t).prod P)) ^ 2 := by gcongr
    _ = 4 * eLpNorm (Function.uncurry K) 2 ((timeMeasure t).prod P) ^ 2 := by
        rw [mul_pow, ← one_add_one_eq_two, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
        norm_num
    _ ≤ _ := by gcongr

/-- **The energy estimate for an Itô process.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration, and let `β` be a jointly measurable drift. Then
`E|∫_(0,t] β_s ds + I_t|² ≤ 2 (t E ∫_(0,t] |β_s|² ds + E ∫_(0,t] |H_s|² ds)`, by the
Cauchy–Schwarz inequality in time and the Itô isometry. The right-hand side may be infinite. -/
theorem IsItoIntegral.lintegral_eNorm_integral_add_sq_le {β : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0)
    (hβ : AEMeasurable (Function.uncurry β) ((timeMeasure t).prod P)) :
    ∫⁻ ω, ‖(∫ s, β s ω ∂timeMeasure t) + I t ω‖ₑ ^ 2 ∂P ≤
      2 * (t * ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P +
        ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  calc ∫⁻ ω, ‖(∫ s, β s ω ∂timeMeasure t) + I t ω‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, 2 * (t * ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t + ‖I t ω‖ₑ ^ 2) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        refine le_trans (by gcongr; exact eNorm_add_le _ _) ((ENNReal.add_sq_le _ _).trans ?_)
        gcongr
        simpa using TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero
          (μ := timeMeasure t) (S := univ) (g := (β · ω)) (by simp)
    _ = 2 * (t * ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P + ∫⁻ ω, ‖I t ω‖ₑ ^ 2 ∂P) := by
        have hm : AEMeasurable (fun ω ↦ ‖I t ω‖ₑ ^ 2) P :=
          (hI.aestronglyMeasurable hW.adapted t).aemeasurable.eNorm.pow_const 2
        have hβ' : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖β p.1 p.2‖ₑ ^ 2) ((timeMeasure t).prod P) :=
          hβ.eNorm.pow_const 2
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right' _ hm,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_prod_symm _ hβ']
    _ ≤ _ := by gcongr; exact hI.lintegral_eNorm_sq_le hW t

/-- **The maximal energy estimate for an Itô process.** Let `I` be an Itô integral of `H` against a
pre-Brownian motion relative to the filtration, let `β` be a jointly measurable drift and `ζ` an
initial value. Then
`E sup_(s ≤ t) |ζ + ∫_(0,s] β_r dr + I_s|² ≤
  3 (E|ζ|² + t E ∫_(0,t] |β_s|² ds + 4 E ∫_(0,t] |H_s|² ds)`,
by the Cauchy–Schwarz inequality in time, Doob's inequality and the Itô isometry. The right-hand
side may be infinite, and `ζ` need not be measurable. -/
theorem IsItoIntegral.lintegral_iSup_eNorm_add_integral_add_sq_le {ζ : Ω → ℝ} {β : ℝ≥0 → Ω → ℝ}
    (hI : IsItoIntegral ℱ P W H I) (hW : IsFilteredPreBrownianReal ℱ W P) (t : ℝ≥0)
    (hβ : AEMeasurable (Function.uncurry β) ((timeMeasure t).prod P)) :
    ∫⁻ ω, (⨆ s ≤ t, ‖ζ ω + (∫ r, β r ω ∂timeMeasure s) + I s ω‖ₑ) ^ 2 ∂P ≤
      3 * (∫⁻ ω, ‖ζ ω‖ₑ ^ 2 ∂P + t * ∫⁻ p, ‖β p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P +
        4 * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂(timeMeasure t).prod P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hpath (ω : Ω) : (⨆ s ≤ t, ‖ζ ω + (∫ r, β r ω ∂timeMeasure s) + I s ω‖ₑ) ^ 2 ≤
      3 * (‖ζ ω‖ₑ ^ 2 + t * ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t + (⨆ s ≤ t, ‖I s ω‖ₑ) ^ 2) := by
    rw [ENNReal.iSup₂_pow_of_ne_zero _ two_ne_zero]
    refine iSup₂_le fun s hs ↦ ?_
    have h3 (a b c : ℝ) : ‖a + b + c‖ₑ ^ 2 ≤ 3 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2 + ‖c‖ₑ ^ 2) := by
      simp only [eNorm_eq_nnNorm]
      exact_mod_cast norm_add_add_sq_le_three_mul a b c
    refine (h3 _ _ _).trans ?_
    gcongr
    · refine (TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero
        (S := univ) (by simp)).trans ?_
      rw [timeMeasure_univ, Measure.restrict_univ]
      gcongr
      exact timeMeasure_mono hs
    · exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖I s ω‖ₑ) s hs
  have hm := (hI.aemeasurable_iSup_eNorm hW.adapted t).pow_const 2
  have hβ' : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖β p.1 p.2‖ₑ ^ 2) ((timeMeasure t).prod P) :=
    hβ.eNorm.pow_const 2
  have hβ'' : AEMeasurable (fun ω ↦ ∫⁻ s, ‖β s ω‖ₑ ^ 2 ∂timeMeasure t) P :=
    hβ'.lintegral_prod_left'
  refine (lintegral_mono hpath).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_right' _ hm,
    lintegral_add_right' _ (hβ''.const_mul _),
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_prod_symm _ hβ']
  gcongr
  exact hI.lintegral_iSup_eNorm_sq_le hW t

namespace IsItoIntegral

variable {K J : ℝ≥0 → Ω → ℝ}

/-- At every horizon `T`, the `L²(P)` class of `I T` equals `hW.l2Integral T` applied to `H`,
without assuming path continuity of `W`. -/
theorem toLp_eq_l2Integral (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) (T : ℝ≥0) :
    (hI.memLp hW hH T).toLp (I T) =
      hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)) :=
  Lp.ext ((hI.memLp hW hH T).coeFn_toLp.trans (hI.ae_eq_l2Integral hW hH T))

/-- **`(s, t]`-increment `L²`-seminorm Itô isometry**: for `s ≤ t`, `eLpNorm (I t - I s) 2 P` equals
the `L²((timeMeasure t).prod P)` seminorm of `H · 1_{(s, t]}`, without path continuity of `W`. -/
theorem eLpNorm_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) :
    eLpNorm (I t - I s) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (Ioc s t).indicator (H · p.2) p.1) 2
        ((timeMeasure t).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsub : eLpNorm (I t - I s) 2 P =
      eLpNorm (fun p : ℝ≥0 × Ω ↦ (Ioi s).indicator (H · p.2) p.1) 2 ((timeMeasure t).prod P) := by
    simpa only [Pi.sub_def, Function.uncurry_def, min_eq_left hst] using
      (hI.indicator_Ioi hW s).eLpNorm_eq hW (hH.indicator_Ioi s) t
  exact hsub.trans (eLpNorm_congr_ae (indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod H s t))

/-- The `L²(P)` distance between the elementary gains of a left-measurable `L²` simple strategy on
a nondecreasing grid and an Itô integral of `K` equals the `L²((timeMeasure T).prod P)` distance
between their integrands, without assuming path continuity of `W`. -/
theorem eLpNorm_simpleGains_sub_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hK : BrownianIntegrable ℱ P K) (hI : IsItoIntegral ℱ P W K I)
    {n : ℕ} {γ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ} (hγ : MonotoneOn γ (Iic n))
    (ha : ∀ j < n, StronglyMeasurable[ℱ (γ j)] (a j))
    (ha₂ : ∀ j < n, MemLp (a j) 2 P) (T : ℝ≥0) :
    eLpNorm (Finance.simpleGains γ n a W T - I T) 2 P =
      eLpNorm (fun p ↦ Finance.simpleHolding γ n a p.1 p.2 - K p.1 p.2) 2
        ((timeMeasure T).prod P) := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hHm := Finance.memLp_simpleHolding_predictableMeasure ha ha₂ T
  rw [eLpNorm_congr_ae
    ((hW.coeFn_l2Integral_simpleHolding hγ ha T hHm).symm.sub
      (hI.ae_eq_l2Integral hW hK T))]
  simpa only [Function.uncurry_def, Pi.sub_def] using
    hW.eLpNorm_l2Integral_sub T (Finance.isStronglyPredictable_simpleHolding ha)
      hK.isStronglyPredictable hHm (hK.memLp_predictableMeasure T)

/-- At every horizon `T`, an Itô integral `I` of `H` against `W` and an Itô integral `J` of `K`
against a second pre-Brownian motion `W'` relative to the same filtration satisfy
`E[I T · J T] = ⟪hW.l2Integral T H, hW'.l2Integral T K⟫` in `L²(P)`, without assuming path
continuity of `W` or `W'`. -/
theorem integral_mul_eq_inner_l2Integral {W' : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW' : IsFilteredPreBrownianReal ℱ W' P)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W' K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P =
      ⟪hW.l2Integral T ((hH.memLp_predictableMeasure T).toLp (Function.uncurry H)),
        hW'.l2Integral T ((hK.memLp_predictableMeasure T).toLp (Function.uncurry K))⟫_ℝ := by
  rw [← hI.toLp_eq_l2Integral hW hH T, ← hJ.toLp_eq_l2Integral hW' hK T,
    L2.toLp_inner_of_ae_eq (hI.memLp hW hH T) (hJ.memLp hW' hK T).coeFn_toLp]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Polarized Itô isometry**: `E[I T · J T] = E[∫_{(0, T]} H K]` for `BrownianIntegrable`
integrands `H` and `K`, without assuming path continuity of `W`. -/
theorem integral_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    (hI : IsItoIntegral ℱ P W H I) (hJ : IsItoIntegral ℱ P W K J) (T : ℝ≥0) :
    ∫ ω, I T ω * J T ω ∂P = ∫ p, H p.1 p.2 * K p.1 p.2 ∂(timeMeasure T).prod P := by
  rw [hI.integral_mul_eq_inner_l2Integral hW hW hH hK hJ T, (hW.l2Integral T).inner_map_map]
  -- The predictable measure lives on the predictable σ-algebra, not the product instance.
  let := ℱ.predictable
  rw [L2.toLp_inner_of_ae_eq (hH.memLp_predictableMeasure T)
    (hK.memLp_predictableMeasure T).coeFn_toLp]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  exact ℱ.integral_predictableMeasure P (hH.isStronglyPredictable.mul hK.isStronglyPredictable) T

/-- **`(s, t]`-increment Bochner-integral Itô isometry**: for `s ≤ t`,
`E[(I t - I s)²] = E[∫_{(s, t]} H²]`, without assuming path continuity of `W`. -/
theorem integral_sub_sq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hH : BrownianIntegrable ℱ P H) (hI : IsItoIntegral ℱ P W H I) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioc s t).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
  let := (hW.hasLaw_eval 0).isProbabilityMeasure
  have heq : ∫ ω, (I t ω - I s ω) ^ 2 ∂P =
      ∫ p, (Ioi s).indicator (H · p.2) p.1 ^ 2 ∂(timeMeasure t).prod P := by
    simpa only [min_eq_left hst] using
      (hI.indicator_Ioi hW s).integral_sq hW (hH.indicator_Ioi s) t
  exact heq.trans (integral_congr_ae
    ((indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod H s t).mono fun _ hp ↦
      congrArg (· ^ 2) hp))

/-- The mean square of the stochastic integral of `g (X) - g x₀` is of second order in time. -/
theorem lintegral_eNorm_sq_le_of_sub_const {E : Type*} [SeminormedAddGroup E]
    {X : ℝ≥0 → Ω → E} {g : E → ℝ} {x₀ : E} {L T : ℝ≥0}
    {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral ℱ P W (fun t ω ↦ H t ω - g x₀) N)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hgL : ∀ x, |g x - g x₀| ≤ L * ‖x - x₀‖)
    (hH : ∀ᵐ q ∂(timeMeasure T).prod P, g (X q.1 q.2) = H q.1 q.2) {C : ℝ≥0}
    (hC : ∀ t ≤ T, ∫⁻ ω, (⨆ s ≤ t, ‖X s ω - x₀‖ₑ) ^ 2 ∂P ≤ C * t) {t : ℝ≥0} (ht : t ≤ T) :
    ∫⁻ ω, ‖N t ω‖ₑ ^ 2 ∂P ≤ (L ^ 2 * C : ℝ≥0) * (t : ℝ≥0∞) ^ 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine (hN.lintegral_eNorm_sq_le hW t).trans (lintegral_timeMeasure_prod_le (k := 1)
    (f := fun s ω ↦ ‖H s ω - g x₀‖ₑ ^ 2) ?_)
  filter_upwards [ae_mem_Ioc_timeMeasure t,
    Measure.ae_ae_of_ae_prod (ae_mono (Measure.prod_mono (timeMeasure_mono ht) le_rfl) hH)]
    with s hs hHs
  calc ∫⁻ ω, ‖H s ω - g x₀‖ₑ ^ 2 ∂P
      ≤ ∫⁻ ω, (L : ℝ≥0∞) ^ 2 * (⨆ r ≤ s, ‖X r ω - x₀‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono_ae (hHs.mono fun ω hω ↦ ?_)
        rw [← hω, ← mul_pow]
        gcongr
        calc ‖g (X s ω) - g x₀‖ₑ ≤ L * ‖X s ω - x₀‖ₑ := by
              apply (enorm_le_coe_mul_enorm_iff _ _ _).2
              rw [Real.norm_eq_abs]
              exact hgL (X s ω)
          _ ≤ _ := by
              gcongr
              exact le_iSup₂ (f := fun r (_ : r ≤ s) ↦ ‖X r ω - x₀‖ₑ) s le_rfl
    _ ≤ (L : ℝ≥0∞) ^ 2 * (C * s) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        exact hC s (hs.2.trans ht)
    _ = _ := by
        push_cast
        ring

end IsItoIntegral

end TauCeti.Probability
