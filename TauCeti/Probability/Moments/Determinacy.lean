/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Analytic.Order
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Moment determinacy of finite measures with finite exponential moments

A finite measure on `ℝ` whose exponential moments are finite in a neighbourhood of the origin is
determined, among finite measures that also have finite exponential moments near the origin, by
its sequence of polynomial moments `∫ xⁿ dμ`.  This is the analytic engine behind
completeness of polynomials in weighted `L²` spaces: the `ae_eq_zero_of_forall_moment_eq_zero`
lemmas of `TauCeti.Probability.Moments.VanishingMoments` rest on the fact that "vanishing moments"
pins a distribution down, which for finite measures is exactly the determinacy result proved here.

The mechanism: the (complex) moment-generating function is analytic on a strip around the
imaginary axis, and its Taylor coefficients at `0` are the moments, so matching moments force the
two functions to agree, hence the characteristic functions agree and the measures coincide.  The
proof stays inside Mathlib's `ProbabilityTheory.complexMGF` /
`MeasureTheory.charFun` API:

* `ProbabilityTheory.analyticAt_complexMGF` and `analyticOnNhd_complexMGF` supply the analyticity
  on the strip `{z | z.re ∈ interior (integrableExpSet id μ)}`;
* `ProbabilityTheory.iteratedDeriv_complexMGF` identifies the `n`-th derivative at `0` with the
  `n`-th complex moment;
* the identity principle (`analyticOrderAt_eq_top`,
  `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) propagates equality from `0` to the whole
  strip, in particular to the imaginary axis;
* `ProbabilityTheory.complexMGF_id_mul_I` turns the imaginary-axis values into `charFun`, and
  `MeasureTheory.Measure.ext_of_charFun` concludes.

Both routes share one strip-propagation core, adapted from Mathlib's
`ProbabilityTheory.eqOn_complexMGF_of_mgf'` (`Mathlib/Probability/Moments/ComplexMGF.lean`): it
reuses the same analyticity strip and the same
`convex_integrableExpSet.interior.…linear_preimage Complex.reLm |>.isPreconnected`
identity-principle idiom.  That file's `## TODO` note ("once we know that equal `mgf` implies equal
distributions …")
records the determinacy fact as an open gap in Mathlib; the results here complete it for finite
measures, both via the polynomial-moment route and directly from the moment-generating function.

This file also records determinacy directly from the moment-generating function: a measure on `ℝ`
with finite exponential moments near `0` is determined among finite measures by the values its
moment-generating function takes on an arbitrarily small neighbourhood of the origin.

## Main declarations

* `TauCeti.charFun_eq_of_forall_integral_pow_eq`: matching moments (and finite exponential moments
  near `0`) give equal characteristic functions.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq`: matching moments determine a finite measure on
  `ℝ` with exponential moments near `0`, among such measures.
* `TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp`: the same conclusion from
  the exponential-moment hypothesis `∃ a > 0, Integrable (fun x => exp (a * |x|)) μ`,
  which already puts `0` in the interior of the integrability strip.  This is the form the
  completeness argument consumes: the hypothesis holds for Gaussian decay and automatically for
  compactly supported measures.
* `TauCeti.charFun_eq_of_mgf_eq` and `TauCeti.Measure.ext_of_mgf`: the same two conclusions from an
  equality of moment-generating functions near `0` instead of an equality of moments.
* `TauCeti.Measure.ext_of_cgf`: a nonzero measure with exponential moments near `0` is determined,
  among such measures, by its cumulant-generating function near `0`.
* `MeasureTheory.Measure.IsMomentDeterminate`: a measure on `ℝ` with finite moments that is the
  only measure with these moments. This is the hypothesis on the limit in the method of moments.
  `MeasureTheory.Measure.isMomentDeterminate_iff` unfolds it, and
  `MeasureTheory.Measure.IsMomentDeterminate.isFiniteMeasure` records that such a measure is
  finite.
* `MeasureTheory.Measure.IsMomentDeterminate.of_integrable_exp_mul_abs` and
  `MeasureTheory.Measure.IsMomentDeterminate.of_isCompact_of_measure_compl_eq_zero`: a finite
  exponential moment `∫ e^{a|x|} dμ` for some `a > 0`, in particular compact support, makes a
  measure moment-determinate among *all* measures with finite moments, not only among those with
  exponential moments. The exponential moment passes to every measure with the same moments by
  `TauCeti.integrable_exp_mul_abs_of_integral_pow_le`.
* `MeasureTheory.Measure.IsMomentDeterminate.smul`: finite multiples of a moment-determinate
  measure are moment-determinate.

## References

* P. Billingsley, *Probability and Measure*, 3rd ed., Wiley (1995), Theorem 30.1.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

variable {μ ν : Measure ℝ}

/-! ### The shared strip-propagation core -/

/-- **The identity principle on the strip shared by two measures with exponential moments near
`0`.** Complex moment-generating functions that agree frequently near `0` agree on the whole
shared strip, in particular on the imaginary axis, where they are the characteristic functions. -/
private theorem charFun_eq_of_frequently_complexMGF_eq
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (heq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF id μ z = complexMGF id ν z) :
    charFun μ = charFun ν := by
  set U : Set ℂ :=
    Complex.reLm ⁻¹' (interior (integrableExpSet id μ) ∩ interior (integrableExpSet id ν))
    with hUdef
  have hUconn : IsPreconnected U :=
    ((convex_integrableExpSet.interior.inter
      convex_integrableExpSet.interior).linear_preimage Complex.reLm).isPreconnected
  have hAμU : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    analyticOnNhd_complexMGF.mono fun _ hz => hz.1
  have hAνU : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    analyticOnNhd_complexMGF.mono fun _ hz => hz.2
  -- The imaginary axis lies in the strip, and there the values are the characteristic functions.
  have hmemU : ∀ z : ℂ, z.re = 0 → z ∈ U := by
    intro z hz
    have hz' : reLm z = 0 := by rw [Complex.reLm_coe]; exact hz
    simp only [hUdef, Set.mem_preimage, Set.mem_inter_iff, hz']
    exact ⟨hμ, hν⟩
  have hEqU : Set.EqOn (complexMGF id μ) (complexMGF id ν) U :=
    hAμU.eqOn_of_preconnected_of_frequently_eq hAνU hUconn (hmemU 0 (by simp)) heq
  ext t
  have h := hEqU (hmemU ((t : ℂ) * I) (by simp))
  rwa [complexMGF_id_mul_I, complexMGF_id_mul_I] at h

/-! ### Determinacy from the moment-generating function -/

/-- **Determinacy at the level of characteristic functions, from the moment-generating function.**
Two measures on `ℝ`, one with finite exponential moments near `0` and the other finite, whose
moment-generating functions agree on a neighbourhood of `0`, have the same characteristic
function. -/
theorem charFun_eq_of_mgf_eq [IsFiniteMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hmgf : mgf id μ =ᶠ[𝓝 0] mgf id ν) :
    charFun μ = charFun ν := by
  have _ := zero_mem_integrableExpSet_iff.1 (interior_subset hμ)
  have hzero : μ = 0 ↔ ν = 0 := by
    have h0 : μ.real Set.univ = ν.real Set.univ := by
      simpa only [mgf_zero'] using hmgf.self_of_nhds
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, h0]
  rcases eq_or_ne μ 0 with rfl | hμ0
  · rw [hzero.mp rfl]
  have : NeZero μ := ⟨hμ0⟩
  have : NeZero ν := ⟨fun h => hμ0 (hzero.mpr h)⟩
  -- Where the two agree, `ν` inherits the exponential moments of `μ`, both being positive there.
  have hν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [isOpen_interior.mem_nhds hμ, hmgf] with t ht hteq
    exact mgf_pos_iff.mp
      (hteq ▸ mgf_pos_iff.mpr (integrable_of_mem_integrableExpSet (interior_subset ht)))
  -- The two complex moment-generating functions agree at the real points near `0`.
  have hofReal : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  refine charFun_eq_of_frequently_complexMGF_eq hμ hν (hofReal.frequently ?_)
  refine Filter.Eventually.frequently ?_
  filter_upwards [hmgf.filter_mono nhdsWithin_le_nhds] with x hx
  rw [complexMGF_ofReal, complexMGF_ofReal, hx]

/-- **A finite measure on `ℝ` with finite exponential moments near `0` is determined by its
moment-generating function near `0`.** This is the determinacy statement recorded as a `TODO` in
Mathlib's `Mathlib/Probability/Moments/ComplexMGF.lean`.

The strip hypothesis is asked of one measure only: matching the moment-generating functions near
`0` matches the two total masses, and forces the second measure to have the exponential moments of
the first at every rate near `0`. -/
theorem Measure.ext_of_mgf [IsFiniteMeasure ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (hmgf : mgf id μ =ᶠ[𝓝 0] mgf id ν) :
    μ = ν := by
  have _ := zero_mem_integrableExpSet_iff.1 (interior_subset hμ)
  exact Measure.ext_of_charFun (charFun_eq_of_mgf_eq hμ hmgf)

/-- **A nonzero measure on `ℝ` with finite exponential moments near `0` is determined by its
cumulant-generating function near `0`.** Unlike `TauCeti.Measure.ext_of_mgf`, the second measure
must also have finite exponential moments near `0`: the cumulant-generating function takes the
junk value `log 0 = 0` where the exponential moment is infinite, so a Cauchy law has the same
cumulant-generating function as the Dirac mass at `0`. Both measures must be nonzero, since the
zero measure has the same cumulant-generating function as that Dirac mass. -/
theorem Measure.ext_of_cgf [NeZero μ] [NeZero ν]
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (hcgf : cgf id μ =ᶠ[𝓝 0] cgf id ν) :
    μ = ν := by
  have _ := zero_mem_integrableExpSet_iff.1 (interior_subset hν)
  refine Measure.ext_of_mgf hμ ?_
  filter_upwards [hcgf, isOpen_interior.mem_nhds hμ, isOpen_interior.mem_nhds hν]
    with t ht htμ htν
  rw [← exp_cgf (interior_subset htμ), ← exp_cgf (interior_subset htν), ht]

/-! ### Determinacy from the moments -/

/-- The `n`-th derivative at `0` of the complex moment-generating function of `μ` is the `n`-th
complex moment `↑(∫ xⁿ dμ)`.  Immediate from `iteratedDeriv_complexMGF` at `z = 0`, where the
exponential factor is `1`. -/
private lemma iteratedDeriv_complexMGF_id_zero
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ)) (n : ℕ) :
    iteratedDeriv n (complexMGF id μ) 0 = ((∫ x, x ^ n ∂μ : ℝ) : ℂ) := by
  have hz : (0 : ℂ).re ∈ interior (integrableExpSet id μ) := by simpa using hμ
  rw [iteratedDeriv_complexMGF (z := 0) hz n]
  have hpow : ∀ x : ℝ, ((x : ℂ)) ^ n * Complex.exp (0 * (x : ℂ)) = (((x ^ n : ℝ)) : ℂ) := by
    intro x
    rw [zero_mul, Complex.exp_zero, mul_one]
    push_cast
    ring
  simp only [id_eq, hpow]
  exact integral_ofReal

/-- **Equal polynomial moments make the moment-generating functions agree near `0`.** If both
measures have `0` in the interior of their exponential-moment set and all moments `∫ xⁿ` agree,
then their complex moment-generating functions coincide on a neighbourhood of `0`. -/
private theorem complexMGF_eventuallyEq_of_forall_integral_pow_eq
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν))
    (hmom : ∀ n, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
  have hAμ : AnalyticAt ℂ (complexMGF id μ) 0 := analyticAt_complexMGF (by simpa using hμ)
  have hAν : AnalyticAt ℂ (complexMGF id ν) 0 := analyticAt_complexMGF (by simpa using hν)
  -- the difference has every iterated derivative zero at `0`, so it vanishes near `0`
  have hiter : ∀ i, iteratedDeriv i (fun z => complexMGF id μ z - complexMGF id ν z) 0 = 0 := by
    intro i
    rw [iteratedDeriv_fun_sub hAμ.contDiffAt hAν.contDiffAt,
      iteratedDeriv_complexMGF_id_zero hμ i, iteratedDeriv_complexMGF_id_zero hν i, hmom i,
      sub_self]
  have hsub : AnalyticAt ℂ (fun z => complexMGF id μ z - complexMGF id ν z) 0 := hAμ.sub hAν
  have hord : analyticOrderAt (fun z => complexMGF id μ z - complexMGF id ν z) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun m =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hsub).mpr fun i _ => hiter i
  filter_upwards [analyticOrderAt_eq_top.mp hord] with z hz using sub_eq_zero.mp hz

/-- **Moment determinacy at the level of characteristic functions.** If two measures on `ℝ` have
finite exponential moments near `0` (so their complex moment-generating functions are analytic on a
strip about the imaginary axis) and agree on every polynomial moment `∫ xⁿ`, then their
characteristic functions coincide. -/
theorem charFun_eq_of_forall_integral_pow_eq (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (hmom : ∀ n, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    charFun μ = charFun ν := by
  have hEqNear : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν :=
    complexMGF_eventuallyEq_of_forall_integral_pow_eq hμ hν hmom
  exact charFun_eq_of_frequently_complexMGF_eq hμ hν
    (hEqNear.filter_mono nhdsWithin_le_nhds).frequently

/-- **Moment determinacy for finite measures on `ℝ`.** A finite measure on `ℝ` with finite
exponential moments near `0` is determined by its polynomial moments `∫ xⁿ`, among finite measures
that also have exponential moments near `0` (the hypothesis `hν`).  Combines
`charFun_eq_of_forall_integral_pow_eq` with `MeasureTheory.Measure.ext_of_charFun`.
Finiteness follows from the exponential-moment hypothesis at zero. -/
theorem Measure.ext_of_forall_integral_pow_eq
    (hμ : (0 : ℝ) ∈ interior (integrableExpSet id μ))
    (hν : (0 : ℝ) ∈ interior (integrableExpSet id ν)) (hmom : ∀ n, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    μ = ν := by
  have := zero_mem_integrableExpSet_iff.1 (interior_subset hμ)
  have := zero_mem_integrableExpSet_iff.1 (interior_subset hν)
  exact Measure.ext_of_charFun (charFun_eq_of_forall_integral_pow_eq hμ hν hmom)

/-- If `∫ e^{a|x|} dμ` is finite for a single `a > 0`, then `0` lies in the interior of the
integrability set `integrableExpSet id μ`: for `|t| ≤ a` the exponential `e^{tx}` is dominated by
`e^{a|x|}`, so the open interval `(-a, a)` is contained in `integrableExpSet id μ`. -/
private lemma zero_mem_interior_integrableExpSet_id_of_exists_integrable_exp
    (h : ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a * |x|)) μ) :
    (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
  obtain ⟨a, ha, hint⟩ := h
  exact Ioo_subset_interior_integrableExpSet_of_integrable_exp_mul_abs aemeasurable_id hint
    ⟨neg_lt_zero.2 ha, ha⟩

/-- **Moment determinacy, exponential-moment form.** A finite measure on `ℝ` for which some
exponential moment `∫ e^{a|x|} dμ` with `a > 0` is finite is determined by its polynomial moments,
among finite measures for which such an exponential moment is also finite (the hypothesis `hν`).
This is the form the completeness argument consumes: the hypothesis holds for Gaussian decay and
automatically for compactly supported measures. -/
theorem Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    (hμ : ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a * |x|)) μ)
    (hν : ∃ a : ℝ, 0 < a ∧ Integrable (fun x => Real.exp (a * |x|)) ν)
    (hmom : ∀ n, ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) :
    μ = ν :=
  Measure.ext_of_forall_integral_pow_eq
    (zero_mem_interior_integrableExpSet_id_of_exists_integrable_exp hμ)
    (zero_mem_interior_integrableExpSet_id_of_exists_integrable_exp hν) hmom

end TauCeti

/-! ### Moment-determinate measures -/

namespace MeasureTheory.Measure

open scoped ENNReal

/-- A measure `μ` on `ℝ` is *moment-determinate* if all of its polynomial moments `∫ xⁿ dμ` are
finite and `μ` is the only measure on `ℝ` with these moments: every measure `ν` with finite
moments `∫ xⁿ dν = ∫ xⁿ dμ` is `μ`. Taking `n = 0` shows that such `ν` are finite.

This is the hypothesis on the limit in the method of moments. It holds when `μ` has a finite
exponential moment `∫ e^{a|x|} dμ` for some `a > 0`
(`IsMomentDeterminate.of_integrable_exp_mul_abs`), in particular for compactly supported and
Gaussian laws, and it fails for the log-normal law. -/
structure IsMomentDeterminate (μ : Measure ℝ) : Prop where
  /-- Every polynomial moment of `μ` is finite. -/
  integrable_pow (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n) μ
  /-- A measure whose polynomial moments are finite and equal to those of `μ` is `μ`. -/
  eq_of_forall_integral_pow_eq {ν : Measure ℝ} (hν : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν)
    (h : ∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) : ν = μ

/-- Moment determinacy unfolded: all moments of `μ` are finite, and every measure with finite
moments equal to those of `μ` is `μ`. -/
theorem isMomentDeterminate_iff {μ : Measure ℝ} :
    μ.IsMomentDeterminate ↔ (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ) ∧
      ∀ ν : Measure ℝ, (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) ν) →
        (∀ n : ℕ, ∫ x, x ^ n ∂ν = ∫ x, x ^ n ∂μ) → ν = μ :=
  ⟨fun h ↦ ⟨h.integrable_pow, fun _ ↦ h.eq_of_forall_integral_pow_eq⟩, fun h ↦ ⟨h.1, h.2 _⟩⟩

namespace IsMomentDeterminate

/-- A moment-determinate measure is finite: its moment of order `0` is finite. -/
theorem isFiniteMeasure {μ : Measure ℝ} (h : μ.IsMomentDeterminate) : IsFiniteMeasure μ := by
  simpa [integrable_const_iff] using h.integrable_pow 0

/-- **A finite exponential moment gives moment determinacy** (Billingsley, *Probability and
Measure*, Theorem 30.1). If `∫ e^{a|x|} dμ` is finite for some `a > 0`, then `μ` is determined by
its moments among all measures with finite moments. -/
theorem of_integrable_exp_mul_abs {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : Integrable (fun x ↦ Real.exp (a * |x|)) μ) : μ.IsMomentDeterminate where
  integrable_pow n := by
    simpa using ProbabilityTheory.integrable_pow_of_mem_interior_integrableExpSet
      (TauCeti.zero_mem_interior_integrableExpSet_id_of_exists_integrable_exp ⟨a, ha, h⟩) n
  eq_of_forall_integral_pow_eq hν hmom :=
    (TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp ⟨a, ha, h⟩
      ⟨a, ha, TauCeti.integrable_exp_mul_abs_of_integral_pow_le h (fun n ↦ hν (2 * n))
        fun n ↦ (hmom (2 * n)).le⟩ fun n ↦ (hmom n).symm).symm

/-- **Compactly supported finite measures are moment-determinate.** A finite measure on `ℝ`
that is concentrated on a compact set is determined by its moments among all measures with
finite moments. -/
theorem of_isCompact_of_measure_compl_eq_zero {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ}
    (hK : IsCompact K) (hμK : μ Kᶜ = 0) : μ.IsMomentDeterminate := by
  refine of_integrable_exp_mul_abs one_pos ?_
  rw [← restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμK)]
  exact ContinuousOn.integrableOn_compact hK (by fun_prop)

/-- A finite multiple of a moment-determinate measure is moment-determinate. The factor `0` is
allowed: the zero measure is the only measure with vanishing moments. -/
protected theorem smul {μ : Measure ℝ} (h : μ.IsMomentDeterminate) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (c • μ).IsMomentDeterminate := by
  rcases eq_or_ne c 0 with rfl | hc₀
  · rw [zero_smul]
    exact of_integrable_exp_mul_abs one_pos integrable_zero_measure
  refine ⟨fun n ↦ (h.integrable_pow n).smul_measure hc, fun {ν} hν hmom ↦ ?_⟩
  have hc₁ : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hc₀, hc⟩
  have key : c⁻¹ • ν = μ := by
    refine h.eq_of_forall_integral_pow_eq
      (fun n ↦ (hν n).smul_measure (ENNReal.inv_ne_top.2 hc₀)) fun n ↦ ?_
    rw [integral_smul_measure, hmom, integral_smul_measure, ENNReal.toReal_inv,
      inv_smul_smul₀ hc₁]
  rw [← key, smul_smul, ENNReal.mul_inv_cancel hc₀ hc, one_smul]

end IsMomentDeterminate

end MeasureTheory.Measure
