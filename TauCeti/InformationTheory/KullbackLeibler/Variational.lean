/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.MeasureTheory.Integral.Lebesgue.MeasurableMinorant
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The Donsker–Varadhan variational formula for relative entropy

For finite measures `μ` and `ν`, Mathlib's relative entropy `klDiv μ ν` is the `I`-divergence
`∫ klFun (dμ/dν) dν`, where `klFun x = x log x + 1 - x`, and it carries the mass correction
`ν univ - μ univ`. The convex conjugate of `klFun` is `y ↦ exp y - 1`, and integrating the
Fenchel–Young inequality gives a variational formula with the mass correction built in:
`klDiv μ ν = sup_f (∫ f dμ - ∫ (exp f - 1) dν)`, the supremum running over bounded measurable
functions. On a normal Borel space with weakly regular `μ + ν`, the bounded continuous
functions already give the supremum; finite measures on pseudometrizable Borel spaces satisfy
these hypotheses. For probability measures the formula takes the classical Donsker–Varadhan form
`klDiv μ ν = sup_f (∫ f dμ - log ∫ exp f dν)`.

Each functional `(μ, ν) ↦ ∫ f dμ - ∫ (exp f - 1) dν` with `f` bounded and continuous is continuous
for the weak topology, so the continuous form of the formula makes `klDiv` jointly lower
semicontinuous on pairs of finite measures, and on pairs of probability measures. This is the
lower semicontinuity used by stability and limit theorems for entropic optimal transport, where
both the coupling and the reference measure move.

## Main statements

* `TauCeti.mul_sub_exp_sub_one_le_klFun`: the Fenchel–Young inequality
  `x * y - (exp y - 1) ≤ klFun x` for `x ≥ 0`.
* `TauCeti.mul_sub_exp_sub_one_eq_klFun_iff`: its equality case, `x = exp y`.
* `TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv` and
  `TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`: the variational lower bounds, for
  every integrable `f` with integrable `exp ∘ f`.
* `TauCeti.neg_log_lintegral_le_neg_integral_log_add_klDiv` and
  `TauCeti.neg_log_lintegral_eq_neg_integral_log_add_klDiv_iff`: for a weight `h ≥ 0`, possibly
  with zeros or not measurable for `ν`, `-log ∫ h dν ≤ -∫ log h dμ + klDiv μ ν`, with equality
  exactly at the normalised measure `μ = (h / ∫ h dν) · ν`.
* `TauCeti.integrable_of_integrable_exp_of_klDiv_ne_top`: a nonnegative function with an
  exponential moment under `μ` is integrable under every σ-finite measure of finite relative
  entropy with respect to `μ`.
* `TauCeti.integral_sub_integral_indicator_exp_sub_one_eq` and
  `TauCeti.ae_mul_sub_indicator_exp_sub_one_le_klFun`: for `μ ≪ ν`, the truncated objective as a
  single `ν`-integral against the density, and the pointwise Fenchel–Young bound on its integrand.
* `TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv`: the first bound with
  `exp ∘ f` truncated to a set carrying `μ`, which reads `f` as `-∞` off that set.
* `TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff`: the truncated bound
  is an equality exactly when the truncated `exp ∘ f` is the density of `μ` with respect to `ν`.
* `TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one` and
  `TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp`: the variational formulas over bounded
  measurable functions, on an arbitrary measurable space.
* `TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one` and
  `TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp`: the same
  formulas over bounded continuous functions, on a normal Borel space with weakly regular sum.
* `TauCeti.lowerSemicontinuous_klDiv_finiteMeasure` and
  `TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure`: joint weak lower semicontinuity.
* `TauCeti.ofReal_mul_measureReal_sub_le_klDiv`: the entropy inequality
  `t μ(s) - (exp t - 1) ν(s) ≤ klDiv μ ν` for arbitrary sets.
* `TauCeti.isTightMeasureSet_setOf_klDiv_le`: sublevel sets of `klDiv · ν` are tight when `ν` is.

## References

* M. D. Donsker and S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time. IV*, Comm. Pure Appl. Math. 36 (1983), 183–212.
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press, 2025, Chapter 4 (variational characterizations and lower semicontinuity of divergence).
-/

public section

open MeasureTheory Real InformationTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-- The **Fenchel–Young inequality** for `klFun`: the convex conjugate of
`klFun x = x log x + 1 - x` on `[0, ∞)` is `y ↦ exp y - 1`. -/
theorem mul_sub_exp_sub_one_le_klFun {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * y - (exp y - 1) ≤ klFun x := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hx
  · simp [(exp_pos y).le]
  · -- `exp (y - log x) ≥ 1 + y - log x`, multiplied by `x`.
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log x)) hx.le
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h
    linarith

/-- The equality case of the Fenchel–Young inequality for `klFun`:
`x * y - (exp y - 1) = klFun x` exactly when `x = exp y`. -/
theorem mul_sub_exp_sub_one_eq_klFun_iff {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    x * y - (exp y - 1) = klFun x ↔ x = exp y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, klFun_apply, log_exp]; ring⟩
  rw [klFun_apply] at h
  rcases hx.eq_or_lt with rfl | hx
  · linarith [exp_pos y]
  · -- `x * (exp (y - log x) - 1 - (y - log x))` is the gap, which vanishes only at `y = log x`.
    by_contra hne
    have hyx : y - log x ≠ 0 := fun h0 ↦ hne (by rw [sub_eq_zero.1 h0, exp_log hx])
    have h' := mul_lt_mul_of_pos_left (add_one_lt_exp hyx) hx
    rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at h'
    linarith

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α} {f : α → ℝ}

/-- For `μ ≪ ν`, the variational objective with the truncated exponential `s.indicator (exp ∘ f)`
is a single `ν`-integral against the density. -/
theorem integral_sub_integral_indicator_exp_sub_one_eq [SigmaFinite μ]
    [IsFiniteMeasure ν] {s : Set α} (hμν : μ ≪ ν) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν =
      ∫ x, ((μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1)) ∂ν := by
  have hef' : Integrable (fun x ↦ s.indicator (fun x ↦ exp (f x)) x - 1) ν :=
    hef.sub (integrable_const 1)
  rw [integral_sub ((integrable_toReal_rnDeriv_mul_iff hμν).2 hf) hef',
    integral_toReal_rnDeriv_mul hμν]

/-- Off `s` the density vanishes, so the integrand of the truncated variational objective is
`1 = klFun 0` there; on `s` it is bounded by the Fenchel–Young inequality. -/
theorem ae_mul_sub_indicator_exp_sub_one_le_klFun {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) :
    ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1) ≤
      klFun (μ.rnDeriv ν x).toReal := by
  have hs' : ∀ᵐ x ∂ν.withDensity (μ.rnDeriv ν), x ∈ s :=
    Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le μ ν) hs
  filter_upwards [(ae_withDensity_iff (Measure.measurable_rnDeriv μ ν)).1 hs'] with x hx
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs]
    exact mul_sub_exp_sub_one_le_klFun ENNReal.toReal_nonneg _
  · simp [Set.indicator_of_notMem hxs, not_ne_iff.1 (mt hx hxs), klFun_zero]

/-- **Variational lower bound with a truncated exponential.** If `μ` is concentrated on `s`,
then `∫ f dμ - ∫ (s.indicator (exp ∘ f) - 1) dν ≤ klDiv μ ν`. The truncation reads `f` as `-∞`
off `s`, where `exp (-∞) = 0`. -/
theorem ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν) ≤
      klDiv μ ν := by
  by_cases h : klDiv μ ν = ∞
  · simp [h]
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 h
  rw [klDiv_eq_integral_klFun, ite_eq_left ⟨hμν, hllr⟩,
    integral_sub_integral_indicator_exp_sub_one_eq hμν hf hef]
  exact ENNReal.ofReal_le_ofReal (integral_mono_ae
    (((integrable_toReal_rnDeriv_mul_iff hμν).2 hf).sub (hef.sub (integrable_const 1)))
    ((integrable_klFun_rnDeriv_iff hμν).2 hllr) (ae_mul_sub_indicator_exp_sub_one_le_klFun hs))

/-- **Variational lower bound** for relative entropy between finite measures, with the mass
correction built in: `∫ f dμ - ∫ (exp f - 1) dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_integral_exp_sub_one_le_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) ≤ klDiv μ ν := by
  simpa only [indicator_univ] using
    ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv (s := univ)
      (ae_of_all _ (mem_univ ·)) hf (by simpa only [indicator_univ] using hef)

/-- **The equality case of the variational lower bound.** For finite measures with
`klDiv μ ν < ∞` and `μ` concentrated on `s`, the bound
`∫ f dμ - ∫ (s.indicator (exp ∘ f) - 1) dν ≤ klDiv μ ν` is an equality exactly when
`s.indicator (exp ∘ f)` is the density of `μ` with respect to `ν`. Taking `s = Set.univ` gives
the equality case of `ofReal_integral_sub_integral_exp_sub_one_le_klDiv`. -/
theorem integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {s : Set α} (hs : ∀ᵐ x ∂μ, x ∈ s) (hf : Integrable f μ)
    (hef : Integrable (s.indicator fun x ↦ exp (f x)) ν) (h : klDiv μ ν ≠ ∞) :
    ∫ x, f x ∂μ - ∫ x, (s.indicator (fun x ↦ exp (f x)) x - 1) ∂ν = (klDiv μ ν).toReal ↔
      μ = ν.withDensity fun x ↦ ENNReal.ofReal (s.indicator (fun x ↦ exp (f x)) x) := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 h
  have hlow : Integrable (fun x ↦
      (μ.rnDeriv ν x).toReal * f x - (s.indicator (fun x ↦ exp (f x)) x - 1)) ν :=
    ((integrable_toReal_rnDeriv_mul_iff hμν).2 hf).sub (hef.sub (integrable_const 1))
  have hup := (integrable_klFun_rnDeriv_iff hμν).2 hllr
  -- The gap `klFun ρ - (ρ f - (s.indicator (exp ∘ f) - 1))` is nonnegative, so it has zero
  -- integral exactly when it vanishes `ν`-a.e.
  rw [toReal_klDiv_eq_integral_klFun hμν,
    integral_sub_integral_indicator_exp_sub_one_eq hμν hf hef, eq_comm, ← sub_eq_zero]
  rw [← integral_sub hup hlow, integral_eq_zero_iff_of_nonneg_ae
      ((ae_mul_sub_indicator_exp_sub_one_le_klFun hs).mono fun _ hx ↦ sub_nonneg.2 hx)
      (hup.sub hlow)]
  have hdens : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (s.indicator (fun x ↦ exp (f x)) x)) ↔
      μ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (s.indicator (fun x ↦ exp (f x)) x) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμν]
    exact withDensity_eq_iff_of_sigmaFinite (Measure.measurable_rnDeriv μ ν).aemeasurable
      hef.aemeasurable.ennreal_ofReal
  rw [hdens]
  refine Filter.eventually_congr (((Measure.rnDeriv_lt_top μ ν).and
    (Measure.ae_rnDeriv_ne_zero_imp_of_ae ν hs)).mono fun x ⟨hx, hx0⟩ ↦ ?_)
  simp only [Pi.zero_apply]
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, sub_eq_zero, eq_comm,
      mul_sub_exp_sub_one_eq_klFun_iff ENNReal.toReal_nonneg, ← ENNReal.ofReal_eq_ofReal_iff
        ENNReal.toReal_nonneg (exp_pos _).le, ENNReal.ofReal_toReal hx.ne]
  · simp [Set.indicator_of_notMem hxs, not_ne_iff.1 (mt hx0 hxs), klFun_zero]

/-- Against a probability measure, the mass-corrected objective is at most the
Donsker–Varadhan objective, since `log z ≤ z - 1`. -/
private lemma integral_sub_integral_exp_sub_one_le_integral_sub_log_integral_exp
    [IsProbabilityMeasure ν] (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν ≤ ∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν) := by
  rw [integral_sub hef (integrable_const 1)]
  have := log_le_sub_one_of_pos (integral_exp_pos hef)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- The **Donsker–Varadhan lower bound** (Gibbs variational inequality) for probability measures:
`∫ f dμ - log ∫ exp f dν ≤ klDiv μ ν`. -/
theorem ofReal_integral_sub_log_integral_exp_le_klDiv [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hf : Integrable f μ) (hef : Integrable (fun x ↦ exp (f x)) ν) :
    ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)) ≤ klDiv μ ν := by
  set Z := ∫ x, exp (f x) ∂ν
  have hZ : 0 < Z := integral_exp_pos hef
  have hexp : (fun x ↦ exp (f x - log Z)) = fun x ↦ exp (f x) / Z := by
    ext x; rw [exp_sub, exp_log hZ]
  have hef' : Integrable (fun x ↦ exp (f x - log Z)) ν := hexp ▸ hef.div_const Z
  have hf' : Integrable (fun x ↦ f x - log Z) μ := hf.sub (integrable_const _)
  convert ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf' hef' using 2
  rw [integral_sub hf (integrable_const _), integral_sub hef' (integrable_const _), hexp,
    integral_div, div_self hZ.ne']
  simp

section Weight

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : α → ℝ≥0}

/-- A weight `h` with `0 < ∫ h dν < ∞`, divided by its integral, is the exponential of
`log h - log ∫ h dν` truncated to `{h ≠ 0}`; it is integrable, and its mass correction vanishes. -/
private lemma weight_div_lintegral (hh : AEMeasurable h ν) (hZ0 : ∫⁻ x, h x ∂ν ≠ 0)
    (hZ : ∫⁻ x, h x ∂ν ≠ ∞) :
    let d := {x | h x ≠ 0}.indicator fun x ↦ exp (log (h x) - log (∫⁻ y, h y ∂ν).toReal)
    (∀ x, ENNReal.ofReal (d x) = h x / ∫⁻ y, h y ∂ν) ∧ Integrable d ν ∧ ∫ x, (d x - 1) ∂ν = 0 := by
  intro d
  set Z := ∫⁻ y, h y ∂ν with hZdef
  have hZpos : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZ
  have hd : d = fun x ↦ (h x : ℝ) / Z.toReal := by
    ext x
    by_cases hx : h x = 0
    · simp [d, hx]
    · have hx' : (0 : ℝ) < h x := by positivity
      simp [d, hx, exp_sub, exp_log hx', ← hZdef, exp_log hZpos]
  have hhi : Integrable (fun x ↦ (h x : ℝ)) ν :=
    (integrable_toReal_of_lintegral_ne_top hh.coe_nnreal_ennreal hZ)
  have hint : ∫ x, (h x : ℝ) ∂ν = Z.toReal :=
    integral_toReal hh.coe_nnreal_ennreal (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)
  refine ⟨fun x ↦ ?_, hd ▸ hhi.div_const _, ?_⟩
  · simp [hd, ENNReal.ofReal_div_of_pos hZpos, ENNReal.ofReal_toReal hZ]
  · simp_rw [hd]
    rw [integral_sub (hhi.div_const _) (integrable_const 1), integral_div, hint,
      div_self hZpos.ne']
    simp

omit [IsProbabilityMeasure ν] in
/-- A probability measure that charges only `{h ≠ 0}` is not absolutely continuous with respect
to a measure under which `h` has integral zero. -/
private lemma not_absolutelyContinuous_of_lintegral_eq_zero (hh : AEMeasurable h ν)
    (hh0 : ∀ᵐ x ∂μ, h x ≠ 0) (hZ0 : ∫⁻ x, h x ∂ν = 0) : ¬ μ ≪ ν := fun hac ↦ by
  have h0 := hac.ae_le ((lintegral_eq_zero_iff' hh.coe_nnreal_ennreal).1 hZ0)
  obtain ⟨x, hx, hx'⟩ := (hh0.and h0).exists
  exact hx (by simpa using hx')

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- A weight that is nonzero `μ`-almost everywhere, with `log h` `μ`-integrable, can be replaced by
a measurable one that is equal to it `μ`-almost everywhere and has the same integrals for `ν`. -/
private lemma exists_measurable_weight [SFinite ν] (hh0 : ∀ᵐ x ∂μ, h x ≠ 0)
    (hlog : Integrable (fun x ↦ log (h x)) μ) :
    ∃ g : α → ℝ≥0, Measurable g ∧ g =ᵐ[μ] h ∧ ∀ s, ∫⁻ x in s, h x ∂ν = ∫⁻ x in s, g x ∂ν := by
  have hh : AEMeasurable h μ := hlog.aemeasurable.exp.real_toNNReal.congr <| hh0.mono fun x hx ↦ by
    simp [exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx))]
  obtain ⟨g, hg, hgh, hgμ, hgs⟩ :=
    hh.coe_nnreal_ennreal.exists_measurable_le_ae_eq_forall_setLIntegral_eq ν
  lift g to α → ℝ≥0 using fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hgh x)
  exact ⟨g, measurable_coe_nnreal_ennreal_iff.1 hg, hgμ.mono fun x hx ↦ ENNReal.coe_injective hx,
    hgs⟩

/-- **The Gibbs variational inequality for a weight.** For probability measures `μ` and `ν` and a
weight `h ≥ 0` with `Z = ∫ h dν < ∞`, nonzero `μ`-almost everywhere and with `log h`
`μ`-integrable, the free energy `-∫ log h dμ + klDiv μ ν` is at least `-log Z`. The weight may
vanish on a set that `μ` does not charge, and it need not be measurable for `ν`: then `∫ h dν` is
the lower integral. For the equality case see
`TauCeti.neg_log_lintegral_eq_neg_integral_log_add_klDiv_iff`. -/
theorem neg_log_lintegral_le_neg_integral_log_add_klDiv
    (hh0 : ∀ᵐ x ∂μ, h x ≠ 0) (hlog : Integrable (fun x ↦ log (h x)) μ)
    (hZ : ∫⁻ x, h x ∂ν ≠ ∞) :
    ((-log (∫⁻ x, h x ∂ν).toReal : ℝ) : EReal) ≤
      ((-∫ x, log (h x) ∂μ : ℝ) : EReal) + klDiv μ ν := by
  by_cases hkl : klDiv μ ν = ∞
  · simp [hkl]
  wlog hh : Measurable h generalizing h
  · obtain ⟨g, hg, hgh, hgs⟩ := exists_measurable_weight (ν := ν) hh0 hlog
    have hlog' : (fun x ↦ log (g x)) =ᵐ[μ] fun x ↦ log (h x) :=
      hgh.mono fun x hx ↦ by simp only [hx]
    have hgZ : ∫⁻ x, h x ∂ν = ∫⁻ x, g x ∂ν := by simpa using hgs univ
    rw [hgZ] at hZ ⊢
    rw [← integral_congr_ae hlog']
    exact this (hgh.symm.rw (fun _ y ↦ y ≠ 0) hh0) (hlog.congr hlog'.symm) hZ hg
  have hZ0 : ∫⁻ x, h x ∂ν ≠ 0 := fun hZ0 ↦
    not_absolutelyContinuous_of_lintegral_eq_zero hh.aemeasurable hh0 hZ0 (klDiv_ne_top_iff.1 hkl).1
  obtain ⟨-, hdi, hd1⟩ := weight_div_lintegral hh.aemeasurable hZ0 hZ
  have hle := ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv hh0
    (hlog.sub (integrable_const (log (∫⁻ y, h y ∂ν).toReal))) hdi
  simp only [Pi.sub_apply] at hle
  rw [hd1, sub_zero, integral_sub hlog (integrable_const _), integral_const, probReal_univ,
    one_smul, ENNReal.ofReal_le_iff_le_toReal hkl] at hle
  rw [← EReal.coe_ennreal_toReal hkl, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **The equality case of the Gibbs variational inequality for a weight.** For probability
measures `μ` and `ν` and a weight `h ≥ 0` with `Z = ∫ h dν < ∞`, nonzero `μ`-almost everywhere and
with `log h` `μ`-integrable, the free energy `-∫ log h dμ + klDiv μ ν` takes its minimum `-log Z`
exactly at `μ = (h / Z) · ν`. -/
theorem neg_log_lintegral_eq_neg_integral_log_add_klDiv_iff
    (hh0 : ∀ᵐ x ∂μ, h x ≠ 0) (hlog : Integrable (fun x ↦ log (h x)) μ)
    (hZ : ∫⁻ x, h x ∂ν ≠ ∞) :
    ((-log (∫⁻ x, h x ∂ν).toReal : ℝ) : EReal) =
        ((-∫ x, log (h x) ∂μ : ℝ) : EReal) + klDiv μ ν ↔
      μ = ν.withDensity fun x ↦ h x / ∫⁻ y, h y ∂ν := by
  by_cases hac : μ ≪ ν
  swap
  · rw [klDiv_of_not_ac hac, EReal.coe_ennreal_top, EReal.coe_add_top]
    exact iff_of_false (EReal.coe_ne_top _) fun hμ ↦ hac (hμ ▸ withDensity_absolutelyContinuous _ _)
  wlog hh : Measurable h generalizing h
  · obtain ⟨g, hg, hgh, hgs⟩ := exists_measurable_weight (ν := ν) hh0 hlog
    have hlog' : (fun x ↦ log (g x)) =ᵐ[μ] fun x ↦ log (h x) :=
      hgh.mono fun x hx ↦ by simp only [hx]
    have hgZ : ∫⁻ x, h x ∂ν = ∫⁻ x, g x ∂ν := by simpa using hgs univ
    have hh0' : ∀ᵐ x ∂μ, g x ≠ 0 := hgh.symm.rw (fun _ y ↦ y ≠ 0) hh0
    have hZ0 : ∫⁻ x, h x ∂ν ≠ 0 := fun hZ0 ↦
      not_absolutelyContinuous_of_lintegral_eq_zero hg.aemeasurable hh0' (hgZ ▸ hZ0) hac
    have hd : (ν.withDensity fun x ↦ h x / ∫⁻ y, h y ∂ν) =
        ν.withDensity fun x ↦ g x / ∫⁻ y, g y ∂ν := by
      ext s hs
      simp_rw [withDensity_apply _ hs, div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hZ0), hgs, hgZ,
        lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hgZ ▸ hZ0))]
    rw [hd]
    rw [hgZ] at hZ ⊢
    rw [← integral_congr_ae hlog']
    exact this hh0' (hlog.congr hlog'.symm) hZ hg
  have hZ0 : ∫⁻ x, h x ∂ν ≠ 0 := fun hZ0 ↦
    not_absolutelyContinuous_of_lintegral_eq_zero hh.aemeasurable hh0 hZ0 hac
  obtain ⟨hd, hdi, hd1⟩ := weight_div_lintegral hh.aemeasurable hZ0 hZ
  have hf := hlog.sub (integrable_const (log (∫⁻ y, h y ∂ν).toReal))
  by_cases hkl : klDiv μ ν = ∞
  · rw [hkl, EReal.coe_ennreal_top, EReal.coe_add_top]
    refine iff_of_false (EReal.coe_ne_top _) fun hμ ↦ absurd hkl ?_
    -- the log-likelihood ratio of `(h / Z) · ν` is `log h - log Z`
    refine klDiv_ne_top hac (hf.congr ?_)
    have hrn : μ.rnDeriv ν =ᵐ[ν] fun x ↦ h x / ∫⁻ y, h y ∂ν := by
      conv_lhs => rw [hμ]
      exact Measure.rnDeriv_withDensity ν (hh.coe_nnreal_ennreal.div_const _)
    filter_upwards [hh0, hac.ae_le hrn] with x hx hxr
    have hZpos := ENNReal.toReal_pos hZ0 hZ
    simp only [llr_def, Pi.sub_apply, hxr, ENNReal.toReal_div, ENNReal.coe_toReal]
    rw [log_div (by exact_mod_cast hx) hZpos.ne']
  have h := integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff hh0 hf hdi hkl
  simp only [Pi.sub_apply] at h
  rw [hd1, sub_zero, integral_sub hlog (integrable_const _), integral_const, probReal_univ,
    one_smul, funext hd] at h
  rw [← h, ← EReal.coe_ennreal_toReal hkl, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  constructor <;> intro h' <;> linarith

end Weight

/-- **Finite relative entropy preserves integrability under an exponential moment.** If
`exp f` is integrable with respect to a measure `μ`, then a function `f` that is almost everywhere
nonnegative for a σ-finite measure `ν` of finite relative entropy with respect to `μ` is
`ν`-integrable. -/
theorem integrable_of_integrable_exp_of_klDiv_ne_top [SigmaFinite ν] {f : α → ℝ} (hf : 0 ≤ᵐ[ν] f)
    (hef : Integrable (fun x ↦ exp (f x)) μ) (hν : klDiv ν μ ≠ ∞) : Integrable f ν := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.1 hν
  have : SigmaFinite μ := Measure.sigmaFinite_of_integrable_exp hef
  have hfμ : AEMeasurable f μ := by
    simpa only [log_exp] using hef.aemeasurable.log
  -- with `ρ = dν/dμ`, `f = log (exp f / ρ) + log ρ ≤ exp f / ρ + |log ρ|`
  have hint : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal⁻¹ * exp (f x)) ν := by
    refine (integrable_toReal_rnDeriv_mul_iff hac).1 (hef.mono' ?_ (ae_of_all _ fun x ↦ ?_))
    · have hρ := (ν.measurable_rnDeriv μ).ennreal_toReal.aemeasurable (μ := μ)
      exact (hρ.mul (hρ.inv.mul hfμ.exp)).aestronglyMeasurable
    rw [← mul_assoc, norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (exp_pos _).le mul_inv_le_one
  refine (hint.add hllr.abs).mono' (hfμ.mono_ac hac).aestronglyMeasurable ?_
  filter_upwards [hf, Measure.rnDeriv_pos hac, hac.ae_le (ν.rnDeriv_lt_top μ)] with x hx h0 ht
  have hρ := ENNReal.toReal_pos h0.ne' ht.ne
  have h := log_le_self (x := (ν.rnDeriv μ x).toReal⁻¹ * exp (f x)) (by positivity)
  rw [log_mul (inv_pos.2 hρ).ne' (exp_pos _).ne', log_inv, log_exp] at h
  rw [norm_of_nonneg hx, Pi.add_apply, llr_def]
  linarith [le_abs_self (log (ν.rnDeriv μ x).toReal)]
/-- The **entropy inequality** for a set `s`: for finite measures and every real `t`,
`t μ(s) - (exp t - 1) ν(s) ≤ klDiv μ ν`. A set of small `ν`-measure therefore has small
`μ`-measure, uniformly over a sublevel set of `klDiv · ν`. -/
theorem ofReal_mul_measureReal_sub_le_klDiv [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set α}
    (t : ℝ) : ENNReal.ofReal (t * μ.real s - (exp t - 1) * ν.real s) ≤ klDiv μ ν := by
  obtain ⟨u, -, hu, hμu, hνu⟩ := exists_measurable_superset₂ μ ν s
  -- Test the bound on `u.indicator t`, whose exponential minus one is `u.indicator (exp t - 1)`.
  have hexp : (fun x ↦ exp (u.indicator (fun _ ↦ t) x) - 1) = u.indicator fun _ ↦ exp t - 1 := by
    ext x
    by_cases hx : x ∈ u <;> simp [hx]
  have hef : Integrable (fun x ↦ exp (u.indicator (fun _ ↦ t) x)) ν :=
    (((integrable_const (μ := ν) (exp t - 1)).indicator hu).add (integrable_const 1)).congr
      (ae_of_all _ fun x ↦ by simp [← congrFun hexp x])
  have h := ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    ((integrable_const (μ := μ) t).indicator hu) hef
  -- The test integrals are `t μ(u)` and `(exp t - 1) ν(u)`, and `u` has the measures of `s`.
  simpa [hexp, integral_indicator_const _ hu, measureReal_def, hμu, hνu, mul_comm] using h

/-- Off the absolutely continuous case, the objectives along `n • 1_s`, for a `ν`-null measurable
set `s` of positive `μ`-measure, are unbounded. -/
private lemma exists_seq_of_not_absolutelyContinuous [IsFiniteMeasure μ]
    (hμν : ¬ μ ≪ ν) :
    ∃ g : ℕ → α → ℝ, (∀ n, Measurable (g n)) ∧ (∀ n, ∃ C, ∀ x, |g n x| ≤ C) ∧
      klDiv μ ν ≤ ⨆ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) := by
  obtain ⟨t, ht, hνt, hμt⟩ : ∃ t, MeasurableSet t ∧ ν t = 0 ∧ μ t ≠ 0 := by
    by_contra! h
    exact hμν (.mk h)
  replace hμt : 0 < μ.real t := ENNReal.toReal_pos hμt (measure_ne_top μ t)
  refine ⟨fun n ↦ t.indicator fun _ ↦ (n : ℝ), fun n ↦ measurable_const.indicator ht,
    fun n ↦ ⟨n, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ t <;> simp [hx]
  rw [klDiv_of_not_ac hμν]
  refine (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_).ge
  obtain ⟨n, hn⟩ := exists_nat_ge ((r : ℝ) / μ.real t)
  refine le_trans ?_ (le_iSup _ n)
  have hν0 : ∀ᵐ x ∂ν, exp (t.indicator (fun _ ↦ (n : ℝ)) x) - 1 = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνt] with x hx
    simp [hx]
  rw [integral_congr_ae hν0, integral_zero, sub_zero, integral_indicator_const _ ht,
    smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by rwa [div_le_iff₀ hμt, mul_comm] at hn)

/-- The density `r` clamped to `[(n + 1)⁻¹, n + 1]`, which lies between `1` and `r`. -/
private lemma clamp_spec (r : ℝ) (n : ℕ) :
    0 < max (min r (n + 1)) (1 / (n + 1)) ∧
      0 ≤ (max (min r (n + 1)) (1 / (n + 1)) - 1) * (r - max (min r (n + 1)) (1 / (n + 1))) ∧
      |log (max (min r (n + 1)) (1 / (n + 1)))| ≤ log (n + 1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ n + 1 := by simp
  have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 hn1
  set c := max (min r (n + 1)) (1 / (n + 1)) with hc
  have hc0 : 0 < c := lt_max_of_lt_right (by positivity)
  have hcle : c ≤ n + 1 := max_le (min_le_right _ _) (hinv.trans hn1)
  have hcge : 1 / ((n : ℝ) + 1) ≤ c := le_max_right _ _
  refine ⟨hc0, ?_, abs_le.2 ⟨?_, log_le_log hc0 hcle⟩⟩
  · rcases le_or_gt 1 r with h1 | h1
    · have hmin : 1 ≤ min r (n + 1) := le_min h1 hn1
      rw [hc, max_eq_left (hinv.trans hmin)]
      exact mul_nonneg (by linarith) (by linarith [min_le_left r (n + 1)])
    · rw [hc, min_eq_left (h1.le.trans hn1)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [max_le h1.le hinv])
        (by linarith [le_max_left r (1 / (n + 1))])
  · have := log_le_log (by positivity) hcge
    rw [one_div, log_inv] at this
    linarith

/-- `r log c - (c - 1) ≥ 0` when `c > 0` lies between `1` and `r`. -/
private lemma mul_log_sub_sub_one_nonneg {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c)
    (h : 0 ≤ (c - 1) * (r - c)) : 0 ≤ r * log c - (c - 1) := by
  have h1 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hc) hr
  have h2 : r * (1 - c⁻¹) - (c - 1) = (c - 1) * (r - c) / c := by field_simp
  have h3 : 0 ≤ (c - 1) * (r - c) / c := div_nonneg h hc.le
  linarith

/-- The clamped densities converge to `r`. -/
private lemma tendsto_clamp {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ max (min r (n + 1)) (1 / (n + 1))) atTop (𝓝 r) := by
  have hmin : Tendsto (fun n : ℕ ↦ min r (n + 1)) atTop (𝓝 r) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈r⌉₊).mono fun n hn ↦
      (min_eq_left ((Nat.le_ceil r).trans (by exact_mod_cast hn.trans (Nat.le_succ n)))).symm
  simpa [max_eq_left hr] using hmin.max (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The objectives along the logarithms of the clamped densities `dμ/dν` converge to
`klDiv μ ν`, by Fatou's lemma; only the resulting inequality is recorded. Together with the
non-absolutely-continuous case, every finite pair has a sequence of bounded measurable functions
whose objectives reach `klDiv μ ν`. -/
private lemma exists_seq_klDiv_le_iSup [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ g : ℕ → α → ℝ, (∀ n, Measurable (g n)) ∧ (∀ n, ∃ C, ∀ x, |g n x| ≤ C) ∧
      klDiv μ ν ≤ ⨆ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) := by
  by_cases hμν : μ ≪ ν
  swap; · exact exists_seq_of_not_absolutelyContinuous hμν
  set ρ : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hρ : Measurable ρ := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ ENNReal.toReal_nonneg
  set c : ℕ → α → ℝ := fun n x ↦ max (min (ρ x) (n + 1)) (1 / (n + 1))
  have hcm : ∀ n, Measurable (c n) := fun n ↦
    (hρ.min measurable_const).max measurable_const
  set g : ℕ → α → ℝ := fun n x ↦ log (c n x)
  have hgm : ∀ n, Measurable (g n) := fun n ↦ (hcm n).log
  have hgC : ∀ n x, |g n x| ≤ log (n + 1) := fun n x ↦ (clamp_spec (ρ x) n).2.2
  refine ⟨g, hgm, fun n ↦ ⟨_, hgC n⟩, ?_⟩
  -- The integrand of the `n`-th objective against `ν`, which is nonnegative.
  set h : ℕ → α → ℝ := fun n x ↦ ρ x * log (c n x) - (c n x - 1)
  have hh0 : ∀ n x, 0 ≤ h n x := fun n x ↦
    mul_log_sub_sub_one_nonneg (hρ0 x) (clamp_spec (ρ x) n).1 (clamp_spec (ρ x) n).2.1
  have hval : ∀ n, ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν) =
      ∫⁻ x, ENNReal.ofReal (h n x) ∂ν := fun n ↦ by
    -- `g n` lies in `[-log (n + 1), log (n + 1)]`, so it and its exponential are integrable.
    have hgi : Integrable (g n) μ :=
      .of_mem_Icc _ _ (hgm n).aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hgC n x))
    have hegi' : Integrable (fun x ↦ exp (g n x)) ν := .of_mem_Icc 0 _ (hgm n).exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hgC n x))⟩)
    have heq : (fun x ↦ ρ x * g n x - (exp (g n x) - 1)) = h n := by
      ext x
      simp only [h, g]
      rw [exp_log (show 0 < c n x from (clamp_spec (ρ x) n).1)]
    have hobj := integral_sub_integral_indicator_exp_sub_one_eq (s := univ) hμν hgi
      (by simpa only [indicator_univ] using hegi')
    simp only [indicator_univ] at hobj
    rw [hobj, heq,
      ofReal_integral_eq_lintegral_ofReal (heq ▸
        ((integrable_toReal_rnDeriv_mul_iff hμν).2 hgi).sub
          (hegi'.sub (integrable_const 1))) (ae_of_all _ (hh0 n))]
  -- Pointwise, the integrands converge to `klFun ρ`.
  have hlim : ∀ x, Tendsto (fun n ↦ ENNReal.ofReal (h n x)) atTop
      (𝓝 (ENNReal.ofReal (klFun (ρ x)))) := fun x ↦ by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    rw [klFun_apply, show ρ x * log (ρ x) + 1 - ρ x = ρ x * log (ρ x) - (ρ x - 1) by ring]
    refine Tendsto.sub ?_ ((tendsto_clamp (hρ0 x)).sub_const 1)
    rcases (hρ0 x).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact ((continuousAt_log h0.ne').tendsto.comp (tendsto_clamp (hρ0 x))).const_mul _
  calc klDiv μ ν = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop ∂ν := by
        rw [klDiv_eq_lintegral_klFun_of_ac hμν]
        exact lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (h n x) ∂ν) atTop :=
        lintegral_liminf_le fun n ↦ ENNReal.measurable_ofReal.comp
          ((hρ.mul (hcm n).log).sub ((hcm n).sub_const 1))
    _ ≤ ⨆ n, ∫⁻ x, ENNReal.ofReal (h n x) ∂ν := le_trans liminf_le_limsup limsup_le_iSup
    _ = _ := by simp_rw [hval]

/-- The **variational formula** for the relative entropy of finite measures, with the mass
correction built in: `klDiv μ ν` is the supremum of `∫ f dμ - ∫ (exp f - 1) dν` over bounded
measurable functions `f`. -/
theorem klDiv_eq_iSup_integral_sub_integral_exp_sub_one [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = ⨆ (f : α → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
      ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) := by
  -- A function with values in `[-C, C]` and its exponential, in `(0, exp C]`, are integrable.
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
    ofReal_integral_sub_integral_exp_sub_one_le_klDiv
      (.of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC x)))
      (.of_mem_Icc 0 (exp C) hf.exp.aemeasurable
        (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hC x))⟩)))
  obtain ⟨g, hgm, hgC, hle⟩ := exists_seq_klDiv_le_iSup (μ := μ) (ν := ν)
  exact hle.trans (iSup_le fun n ↦ le_iSup₂_of_le (g n) (hgm n) (le_iSup_of_le (hgC n) le_rfl))

/-- The **Donsker–Varadhan variational formula**: for probability measures, `klDiv μ ν` is the
supremum of `∫ f dμ - log ∫ exp f dν` over bounded measurable functions `f`. -/
theorem klDiv_eq_iSup_integral_sub_log_integral_exp [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    klDiv μ ν = ⨆ (f : α → ℝ) (_ : Measurable f) (_ : ∃ C, ∀ x, |f x| ≤ C),
      ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)) := by
  -- The exponential of a function with values in `[-C, C]` has values in `(0, exp C]`.
  have hexp {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
      Integrable (fun x ↦ exp (f x)) ν := .of_mem_Icc 0 (exp C) hf.exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hC x))⟩)
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦
    ofReal_integral_sub_log_integral_exp_le_klDiv
      (.of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC x))) (hexp hf hC))
  rw [klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  exact iSup₂_mono fun f hf ↦ iSup_mono fun ⟨C, hC⟩ ↦ ENNReal.ofReal_le_ofReal
    (integral_sub_integral_exp_sub_one_le_integral_sub_log_integral_exp (hexp hf hC))

section Topological

variable [TopologicalSpace α]

section Normal

variable [NormalSpace α] [BorelSpace α]

/-- A bounded measurable function `f ≤ C` is approximated, in the variational objective, by a
bounded continuous function: approximate `f` in `L¹(μ + ν)` and truncate at `C`, using that
`exp` is `exp C`-Lipschitz on `(-∞, C]`. -/
private lemma exists_boundedContinuousFunction_le [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [(μ + ν).WeaklyRegular]
    (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : α →ᵇ ℝ, ∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν - ε ≤
      ∫ x, g x ∂μ - ∫ x, (exp (g x) - 1) ∂ν := by
  have hδ : 0 < ε / (1 + exp C) := by positivity
  have hfi : Integrable f (μ + ν) :=
    .of_mem_Icc (-C) C hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC x))
  obtain ⟨g₀, hg₀, -⟩ := hfi.exists_boundedContinuous_integral_sub_le hδ
  set g : α →ᵇ ℝ := g₀ ⊓ BoundedContinuousFunction.const α C
  have hg : ∀ x, g x = min (g₀ x) C := fun x ↦ by simp [g]
  have hgC : ∀ x, g x ≤ C := fun x ↦ (hg x).trans_le (min_le_right _ _)
  have hdist : ∀ x, |f x - g x| ≤ ‖f x - g₀ x‖ := fun x ↦ by
    simpa [hg, min_eq_left (le_of_abs_le (hC x))] using abs_min_sub_min_le_max (f x) C (g₀ x) C
  have hexp : ∀ x, exp (g x) - exp (f x) ≤ exp C * ‖f x - g₀ x‖ := fun x ↦ by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (f x - g x)) (exp_pos (g x)).le
    rw [exp_sub, mul_div_cancel₀ _ (exp_pos _).ne'] at h1
    have h2 : exp (g x) ≤ exp C := exp_le_exp.2 (hgC x)
    have h3 := (le_abs_self (g x - f x)).trans ((abs_sub_comm _ _).trans_le (hdist x))
    nlinarith [exp_pos (g x), norm_nonneg (f x - g₀ x)]
  -- Integrability of everything in sight: `f` and `g` are bounded, and `exp f, exp g ≤ exp C`.
  have hfμ := (integrable_add_measure.1 hfi).1
  have hgμ := g.integrable μ
  have hefν : Integrable (fun x ↦ exp (f x)) ν := .of_mem_Icc 0 (exp C) hf.exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (le_of_abs_le (hC x))⟩)
  have hegν : Integrable (fun x ↦ exp (g x)) ν := .of_mem_Icc 0 (exp C)
    g.continuous.measurable.exp.aemeasurable
    (ae_of_all _ fun x ↦ ⟨(exp_pos _).le, exp_le_exp.2 (hgC x)⟩)
  have hD : Integrable (fun x ↦ ‖f x - g₀ x‖) (μ + ν) := (hfi.sub (g₀.integrable _)).norm
  obtain ⟨hDμ, hDν⟩ := integrable_add_measure.1 hD
  rw [integral_add_measure hDμ hDν] at hg₀
  have hA : ∫ x, f x ∂μ - ∫ x, g x ∂μ ≤ ∫ x, ‖f x - g₀ x‖ ∂μ := by
    rw [← integral_sub hfμ hgμ]
    exact integral_mono (hfμ.sub hgμ) hDμ fun x ↦ (le_abs_self _).trans (hdist x)
  have hB : ∫ x, (exp (g x) - 1) ∂ν - ∫ x, (exp (f x) - 1) ∂ν ≤
      exp C * ∫ x, ‖f x - g₀ x‖ ∂ν := by
    have hg1 : Integrable (fun x ↦ exp (g x) - 1) ν := hegν.sub (integrable_const 1)
    have hf1 : Integrable (fun x ↦ exp (f x) - 1) ν := hefν.sub (integrable_const 1)
    rw [← integral_sub hg1 hf1, ← integral_const_mul]
    exact integral_mono (hg1.sub hf1) (hDν.const_mul _) fun x ↦ by
      dsimp only
      linarith [hexp x]
  have hDμ0 : 0 ≤ ∫ x, ‖f x - g₀ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hDν0 : 0 ≤ ∫ x, ‖f x - g₀ x‖ ∂ν := integral_nonneg fun _ ↦ norm_nonneg _
  -- `hg₀` without its denominator: `(1 + exp C) * (∫ ‖f - g₀‖ ∂μ + ∫ ‖f - g₀‖ ∂ν) ≤ ε`.
  have h1 := (le_div_iff₀' (by positivity)).1 hg₀
  have h2 := mul_nonneg (exp_pos C).le hDμ0
  exact ⟨g, by linarith⟩

/-- The **variational formula** for the relative entropy of finite measures on a normal Borel
space, when `μ + ν` is weakly regular: `klDiv μ ν` is the supremum of
`∫ f dμ - ∫ (exp f - 1) dν` over bounded continuous functions `f`. -/
theorem klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [(μ + ν).WeaklyRegular] :
    klDiv μ ν = ⨆ f : α →ᵇ ℝ, ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν) := by
  -- A bounded continuous `f` is integrable, and `exp f` has values in `(0, exp ‖f‖]`.
  refine le_antisymm ?_ (iSup_le fun f ↦ ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    (f.integrable μ) (.of_mem_Icc 0 (exp ‖f‖) f.continuous.measurable.exp.aemeasurable
      (ae_of_all _ fun x ↦ ⟨(exp_pos _).le,
        exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))⟩)))
  obtain ⟨g, hgm, hgC, hle⟩ := exists_seq_klDiv_le_iSup (μ := μ) (ν := ν)
  refine hle.trans (iSup_le fun n ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  obtain ⟨C, hC⟩ := hgC n
  obtain ⟨h, hh⟩ := exists_boundedContinuousFunction_le (μ := μ) (ν := ν) (hgm n) hC
    (NNReal.coe_pos.2 hε)
  calc ENNReal.ofReal (∫ x, g n x ∂μ - ∫ x, (exp (g n x) - 1) ∂ν)
      ≤ ENNReal.ofReal ((∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν) + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ENNReal.ofReal (∫ x, h x ∂μ - ∫ x, (exp (h x) - 1) ∂ν) + ε := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun f : α →ᵇ ℝ ↦
          ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (exp (f x) - 1) ∂ν)) h

/-- The **Donsker–Varadhan variational formula** on a normal Borel space: for probability
measures with weakly regular sum, `klDiv μ ν` is the supremum of
`∫ f dμ - log ∫ exp f dν` over bounded continuous functions `f`. -/
theorem klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [(μ + ν).WeaklyRegular] :
    klDiv μ ν = ⨆ f : α →ᵇ ℝ, ENNReal.ofReal (∫ x, f x ∂μ - log (∫ x, exp (f x) ∂ν)) := by
  -- The exponential of a bounded continuous `f` has values in `(0, exp ‖f‖]`.
  have hexp (f : α →ᵇ ℝ) : Integrable (fun x ↦ exp (f x)) ν :=
    .of_mem_Icc 0 (exp ‖f‖) f.continuous.measurable.exp.aemeasurable (ae_of_all _ fun x ↦
      ⟨(exp_pos _).le, exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))⟩)
  refine le_antisymm ?_ (iSup_le fun f ↦
    ofReal_integral_sub_log_integral_exp_le_klDiv (f.integrable μ) (hexp f))
  rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one]
  exact iSup_mono fun f ↦ ENNReal.ofReal_le_ofReal
    (integral_sub_integral_exp_sub_one_le_integral_sub_log_integral_exp (hexp f))

end Normal

variable [TopologicalSpace.PseudoMetrizableSpace α] [BorelSpace α]

/-- **Lower semicontinuity of relative entropy**: `(μ, ν) ↦ klDiv μ ν` is jointly lower
semicontinuous for the weak topology on pairs of finite measures. -/
theorem lowerSemicontinuous_klDiv_finiteMeasure :
    LowerSemicontinuous fun p : FiniteMeasure α × FiniteMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α) := by
  simp_rw [klDiv_eq_iSup_boundedContinuousFunction_integral_sub_integral_exp_sub_one]
  refine lowerSemicontinuous_iSup fun f ↦ Continuous.lowerSemicontinuous ?_
  -- `x ↦ exp (f x) - 1` is again bounded and continuous.
  obtain ⟨e, he⟩ : ∃ e : α →ᵇ ℝ, ∀ x, e x = exp (f x) - 1 :=
    ⟨.ofNormedAddCommGroup (fun x ↦ exp (f x) - 1) (by fun_prop) (exp ‖f‖) fun x ↦ by
      have := exp_le_exp.2 ((Real.le_norm_self _).trans (f.norm_coe_le_norm x))
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [exp_pos (f x), one_le_exp (norm_nonneg f)], fun _ ↦ rfl⟩
  simp_rw [← he]
  exact ENNReal.continuous_ofReal.comp
    (((FiniteMeasure.continuous_integral f).comp continuous_fst).sub
      ((FiniteMeasure.continuous_integral e).comp continuous_snd))

/-- **Lower semicontinuity of relative entropy**: `(μ, ν) ↦ klDiv μ ν` is jointly lower
semicontinuous for the weak topology on pairs of probability measures. -/
theorem lowerSemicontinuous_klDiv_probabilityMeasure :
    LowerSemicontinuous fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      klDiv (p.1 : Measure α) (p.2 : Measure α) :=
  lowerSemicontinuous_klDiv_finiteMeasure.comp
    (ProbabilityMeasure.toFiniteMeasure_continuous.prodMap
      ProbabilityMeasure.toFiniteMeasure_continuous)

end Topological

section Tight

variable [TopologicalSpace α]

/-- **Sublevel sets of relative entropy are tight.** If a finite measure `ν` is tight, then so is
the set of finite measures `μ` with `klDiv μ ν ≤ C`, for every finite `C`. -/
theorem isTightMeasureSet_setOf_klDiv_le [IsFiniteMeasure ν] (hν : IsTightMeasureSet {ν})
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    IsTightMeasureSet {μ : Measure α | IsFiniteMeasure μ ∧ klDiv μ ν ≤ C} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hν ⊢
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hε'
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
  -- With `t = (C + 1) / ε`, the entropy inequality gives `μ(s) ≤ ε` once `ν(s) ≤ exp (-t)`.
  set t := (C.toReal + 1) / ε.toReal with ht_def
  have hC1 : 0 < C.toReal + 1 := by positivity
  have ht : 0 < t := div_pos hC1 he
  obtain ⟨K, hK, hνK⟩ := hν (ENNReal.ofReal (exp (-t))) (ENNReal.ofReal_pos.2 (exp_pos _))
  refine ⟨K, hK, fun μ ⟨hμ, hkl⟩ ↦ ?_⟩
  set s := Kᶜ
  have hνs : ν.real s ≤ exp (-t) := ENNReal.toReal_le_of_le_ofReal (exp_pos _).le (hνK ν rfl)
  have h1 : (exp t - 1) * ν.real s ≤ 1 :=
    calc (exp t - 1) * ν.real s ≤ exp t * exp (-t) :=
          mul_le_mul (sub_le_self _ zero_le_one) hνs measureReal_nonneg (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : t * μ.real s - (exp t - 1) * ν.real s ≤ C.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hC).1 ((ofReal_mul_measureReal_sub_le_klDiv t).trans hkl)
  have h3 : μ.real s ≤ ε.toReal := by
    rw [← div_div_cancel₀ (a := C.toReal + 1) (b := ε.toReal) hC1.ne', ← ht_def, le_div_iff₀ ht]
    linarith
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ s) hε').1 h3

end Tight

end TauCeti
