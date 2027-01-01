/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Real

/-!
# The uniform distribution on an interval

`uniformMeasure a b` is normalized Lebesgue measure on `Set.Ioc a b`, defined as
`ProbabilityTheory.cond volume (Set.Ioc a b)`.

**Why `cond` and not a fresh normalization.** Mathlib defines `MeasureTheory.pdf.IsUniform X s ℙ μ`
as `μ.map X = ProbabilityTheory.cond μ s`. Defining the measure by the same `cond` makes the bridge
`isUniform_of_hasLaw_uniformMeasure` hold definitionally, so no second normalization convention
enters the library and nothing has to be reconciled later.

**Boundary.** For `b ≤ a` the interval is empty and `uniformMeasure a b` is the zero measure
(`uniformMeasure_eq_zero_of_le`), not a probability measure. The tail, variance, MGF, CGF and
characteristic function formulas use `a ≤ b` where they remain valid at `a = b`;
probability-normalized statements use `a < b`.

## Main definitions

* `TauCeti.Probability.uniformMeasure` — the uniform law on `Set.Ioc a b`;
* `TauCeti.Probability.uniformPDFReal` — the real-valued density. The `ℝ≥0∞`-valued density is
  Mathlib's `MeasureTheory.pdf.uniformPDF`, reused rather than redefined.

## Main results

* `isProbabilityMeasure_uniformMeasure` — it is a probability measure when `a < b`, and
  `isProbabilityMeasure_uniformMeasure_zero_one` is the instance for the standard interval;
* `isZeroOrProbabilityMeasure_uniformMeasure` — for every pair of endpoints it is zero or a
  probability measure;
* `lt_of_hasLaw_uniformMeasure` — conversely, a uniform law of a random variable on a nonzero
  measure space has `a < b`;
* `integral_cos_add_intCast_mul_uniformMeasure`,
  `integral_two_mul_cos_mul_cos_uniformMeasure` — the means of `cos (t + n b)`, for an integer
  `n ≠ 0`, and of `2 cos (a + b) cos (c + b)` over a phase `b` uniform on `[0, 2π]`;
* `uniformMeasure_Iio` and `uniformMeasure_Ici` — the measures of a lower and an upper tail;
* `uniformMeasure_def`, `uniformMeasure_eq_smul`, `uniformMeasure_apply` — its description as a
  conditioned measure and as a rescaled restriction, and evaluation on a set;
* `isUniform_of_hasLaw_uniformMeasure` — a variable with this law is uniform in Mathlib's sense;
* `uniformMeasure_eq_withDensity` and `rnDeriv_uniformMeasure` — Mathlib's `pdf.uniformPDF` is the
  density of this measure, as a `withDensity` and as the Radon–Nikodym derivative;
* `measurable_uniformPDF` — Mathlib's `pdf.uniformPDF` on a measurable set is measurable, for any
  reference measure;
* `hasPDF_of_hasLaw_uniformMeasure` — a variable with this law satisfies `HasPDF`, i.e. its law is
  absolutely continuous; the density itself is identified by the two results above;
* `uniformPDF_eq_ofReal_uniformPDFReal` — the bridge between that density and the real-valued one;
* `integrable_uniformMeasure` and `integral_uniformMeasure` — integrability on the interval gives
  integrability for the uniform law, and integrals against it are interval averages;
* `cdf_uniformMeasure` — the cdf is `0` below `a`, `1` above `b`, and `(x - a) / (b - a)` between;
* `integral_id_uniformMeasure` — the mean is `(a + b) / 2`;
* `variance_id_uniformMeasure` — the variance is `(b - a) ^ 2 / 12`;
* `integrableExpSet_id_uniformMeasure` — every exponential moment exists, for every pair of
  endpoints;
* `memLp_id_uniformMeasure` — the identity is in every `L^p`, `∞` included;
* `mgf_id_uniformMeasure_zero` and `mgf_id_uniformMeasure` — the moment generating function, split
  at the removable singularity `t = 0`;
* `mgf_id_uniformMeasure_pos` — the mgf is strictly positive, which is what makes the cgf's
  logarithm meaningful;
* `cgf_id_uniformMeasure_zero` and `cgf_id_uniformMeasure` — the cumulant generating function at
  zero and its closed form for every parameter;
* `charFun_uniformMeasure_zero` and `charFun_uniformMeasure` — the characteristic function,
  likewise;
* `ProbabilityTheory.HasLaw.integrable_uniformMeasure` and the neighboring declarations — the
  corresponding integrability, expectation, variance, MGF, and CGF results for random variables;
* `map_uniformMeasure_affine` — every uniform law is an affine image of the standard one;
* `measurable_uniformMeasure` — the family is measurable in its endpoints, so it can be used as a
  kernel. Other families keep their parameter-measurability results in family-specific
  `Measurability.lean` modules.

## Implementation

`uniformMeasure_eq_smul` rewrites `cond` into `(ENNReal.ofReal (b - a))⁻¹ • volume.restrict …` by
computing `volume (Set.Ioc a b)`; every integral below is then an interval integral times a scalar.
The variance goes through `ProbabilityTheory.variance_eq_integral`, which asks only for
`AEMeasurable`, rather than through the second-moment formula, which would need an `MemLp _ 2`
side condition.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2, 2nd ed.,
  Wiley (1995), ch. 26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace TauCeti

namespace Probability

/-- The uniform probability measure on the interval `Set.Ioc a b`.

This is normalized Lebesgue measure on `Set.Ioc a b` when `a < b`, and the zero measure when
`b ≤ a`. Phrasing it through `ProbabilityTheory.cond` is what makes it agree definitionally with
Mathlib's `MeasureTheory.pdf.IsUniform`. -/
def uniformMeasure (a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioc a b)

/-- The uniform measure is Lebesgue measure conditioned on `Set.Ioc a b`. -/
theorem uniformMeasure_def (a b : ℝ) :
    uniformMeasure a b = ProbabilityTheory.cond volume (Set.Ioc a b) := (rfl)

/-- On a degenerate interval the uniform measure is the zero measure, not a probability measure. -/
@[simp]
theorem uniformMeasure_eq_zero_of_le {a b : ℝ} (hba : b ≤ a) : uniformMeasure a b = 0 := by
  rw [uniformMeasure, Set.Ioc_eq_empty (by simpa using hba)]
  simp [ProbabilityTheory.cond]

/-- The uniform measure is Lebesgue measure restricted to `Set.Ioc a b` and rescaled by the
interval length. -/
theorem uniformMeasure_eq_smul {a b : ℝ} :
    uniformMeasure a b = (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Set.Ioc a b) := by
  rw [uniformMeasure, ProbabilityTheory.cond, Real.volume_Ioc]

/-- Evaluation of the uniform measure on a set. -/
theorem uniformMeasure_apply {a b : ℝ} {s : Set ℝ} :
    uniformMeasure a b s = (ENNReal.ofReal (b - a))⁻¹ * volume (s ∩ Set.Ioc a b) := by
  rw [uniformMeasure_eq_smul, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Ioc]

/-- On a nondegenerate interval the uniform measure is a probability measure. -/
theorem isProbabilityMeasure_uniformMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformMeasure a b) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Ioc]; simpa using hab)
    (by rw [Real.volume_Ioc]; simp)

/-- The endpoints of a uniform law of a random variable on a nonzero measure space satisfy `a < b`,
because `uniformMeasure a b` is the zero measure for `b ≤ a`. -/
theorem lt_of_hasLaw_uniformMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NeZero P] {X : Ω → ℝ} {a b : ℝ} (hX : HasLaw X (uniformMeasure a b) P) : a < b := by
  by_contra! hba
  have h := hX.map_eq
  rw [uniformMeasure_eq_zero_of_le hba, Measure.map_eq_zero_iff hX.aemeasurable] at h
  exact NeZero.ne P h

/-- The standard uniform law on the unit interval is a probability measure.

This is the `a = 0`, `b = 1` case of `isProbabilityMeasure_uniformMeasure`, stated as an instance
because the standard coin is the factor of a product of independent uniform variables, where the
probability instance has to be found by synthesis. -/
instance isProbabilityMeasure_uniformMeasure_zero_one :
    IsProbabilityMeasure (uniformMeasure 0 1) :=
  isProbabilityMeasure_uniformMeasure zero_lt_one

/-- The uniform measure of a lower tail `Set.Iio t` is the linear rise across the interval. Only
`t ≤ b` is needed: for a threshold below `a`, and for equal endpoints, both sides vanish. -/
theorem uniformMeasure_Iio {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ b) :
    uniformMeasure a b (Set.Iio t) = ENNReal.ofReal ((t - a) / (b - a)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hinter : Set.Iio t ∩ Set.Ioc a b = Set.Ioo a t := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨hs, ha, -⟩
      exact ⟨ha, hs⟩
    · rintro ⟨ha, hs⟩
      exact ⟨hs, ha, hs.le.trans ht⟩
  rw [uniformMeasure_apply, hinter, Real.volume_Ioo,
    ENNReal.ofReal_div_of_pos (by linarith), ENNReal.div_eq_inv_mul]

/-- The uniform measure of an upper tail `Set.Ici t` is the complementary linear fall. Only
`a ≤ t` is needed: for a threshold above `b`, and for equal endpoints, both sides vanish. -/
theorem uniformMeasure_Ici {a b t : ℝ} (hab : a ≤ b) (ht : a ≤ t) :
    uniformMeasure a b (Set.Ici t) = ENNReal.ofReal ((b - t) / (b - a)) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  have hinter : volume (Set.Ici t ∩ Set.Ioc a b) = ENNReal.ofReal (b - t) := by
    refine le_antisymm ?_ ?_
    · calc volume (Set.Ici t ∩ Set.Ioc a b)
          ≤ volume (Set.Icc t b) := measure_mono fun s hs => ⟨hs.1, hs.2.2⟩
        _ = ENNReal.ofReal (b - t) := Real.volume_Icc
    · calc ENNReal.ofReal (b - t) = volume (Set.Ioc t b) := Real.volume_Ioc.symm
        _ ≤ volume (Set.Ici t ∩ Set.Ioc a b) :=
          measure_mono fun s hs => ⟨hs.1.le, ht.trans_lt hs.1, hs.2⟩
  rw [uniformMeasure_apply, hinter, ENNReal.ofReal_div_of_pos (by linarith),
    ENNReal.div_eq_inv_mul]

/-- A random variable with the uniform law is uniform in Mathlib's sense.

This holds by definition: both sides are `ProbabilityTheory.cond volume (Set.Ioc a b)`. -/
theorem isUniform_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hX : HasLaw X (uniformMeasure a b) P) :
    pdf.IsUniform X (Set.Ioc a b) P volume :=
  hX

/-! ### The probability density function

Mathlib already supplies the `ℝ≥0∞`-valued density of a uniform law as
`MeasureTheory.pdf.uniformPDF s x μ = s.indicator ((μ s)⁻¹ • 1) x`, so none is introduced here.
What is missing is the real-valued form and the interval-specific identifications, which is what
this section adds. -/

/-- The real-valued density of the uniform distribution on `Set.Ioc a b`.

Mathlib's `MeasureTheory.pdf.uniformPDF` is `ℝ≥0∞`-valued; this is the real-valued companion, and
`uniformPDF_eq_ofReal_uniformPDFReal` relates the two. -/
def uniformPDFReal (a b x : ℝ) : ℝ := if x ∈ Set.Ioc a b then (b - a)⁻¹ else 0

/-- Inside the interval the real-valued density is the reciprocal of its length. -/
@[simp]
theorem uniformPDFReal_of_mem {a b x : ℝ} (hx : x ∈ Set.Ioc a b) :
    uniformPDFReal a b x = (b - a)⁻¹ := by simp [uniformPDFReal, hx]

/-- Outside the interval the real-valued density vanishes. -/
@[simp]
theorem uniformPDFReal_of_notMem {a b x : ℝ} (hx : x ∉ Set.Ioc a b) :
    uniformPDFReal a b x = 0 := by simp [uniformPDFReal, hx]

/-- The real-valued uniform density is measurable. -/
theorem measurable_uniformPDFReal {a b : ℝ} : Measurable (uniformPDFReal a b) := by
  unfold uniformPDFReal
  exact measurable_const.ite measurableSet_Ioc measurable_const

/-- Mathlib's uniform density is the real one pushed into `ℝ≥0∞`.

No nondegeneracy hypothesis: inside the interval membership already forces `a < b`, and outside
both sides vanish. -/
theorem uniformPDF_eq_ofReal_uniformPDFReal {a b : ℝ} (x : ℝ) :
    pdf.uniformPDF (Set.Ioc a b) x volume = ENNReal.ofReal (uniformPDFReal a b x) := by
  rw [pdf.uniformPDF_ite, Real.volume_Ioc]
  by_cases hx : x ∈ Set.Ioc a b
  · have hab : a < b := lt_of_lt_of_le hx.1 hx.2
    rw [uniformPDFReal_of_mem hx, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hab)]
    simp [hx]
  · rw [uniformPDFReal_of_notMem hx, ENNReal.ofReal_zero]
    simp [hx]

/-- Mathlib's uniform density on a measurable set, against any reference measure, is
measurable. -/
theorem measurable_uniformPDF {E : Type*} [MeasurableSpace E] {s : Set E} (hs : MeasurableSet s)
    (μ : Measure E) : Measurable fun x => pdf.uniformPDF s x μ :=
  (measurable_const.smul measurable_const).indicator hs

/-- The uniform measure is Lebesgue measure weighted by Mathlib's uniform density.

No `a < b` hypothesis is needed: on a degenerate interval both sides are the zero measure. -/
theorem uniformMeasure_eq_withDensity {a b : ℝ} :
    uniformMeasure a b = volume.withDensity (fun x => pdf.uniformPDF (Set.Ioc a b) x volume) := by
  unfold pdf.uniformPDF
  rw [withDensity_indicator measurableSet_Ioc]
  simp only [Pi.smul_def, smul_eq_mul, Pi.one_apply, mul_one]
  rw [withDensity_const, uniformMeasure_eq_smul, Real.volume_Ioc]

/-- A random variable with the uniform law admits a density: its law is absolutely continuous with
respect to Lebesgue measure.

This gives `HasPDF` only. *Which* density it is, is `uniformMeasure_eq_withDensity`; on a degenerate
interval the law is the zero measure, so no probability-measure claim is made here. -/
theorem hasPDF_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a b : ℝ} (hX : HasLaw X (uniformMeasure a b) P) :
    HasPDF X P :=
  HasLaw.hasPDF (by rwa [uniformMeasure_eq_withDensity] at hX)
    (measurable_uniformPDF measurableSet_Ioc volume).aemeasurable

/-- The Radon-Nikodym derivative of the uniform measure against Lebesgue measure is its density. -/
theorem rnDeriv_uniformMeasure {a b : ℝ} :
    (uniformMeasure a b).rnDeriv volume
      =ᵐ[volume] fun x => pdf.uniformPDF (Set.Ioc a b) x volume := by
  rw [uniformMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_uniformPDF measurableSet_Ioc volume)

/-! ### The cumulative distribution function, mean and variance -/

/-- The cumulative distribution function of the uniform distribution rises linearly across the
interval and is constant outside it. -/
theorem cdf_uniformMeasure {a b : ℝ} (hab : a < b) (x : ℝ) :
    cdf (uniformMeasure a b) x =
      if x ≤ a then 0 else if b ≤ x then 1 else (x - a) / (b - a) := by
  have := isProbabilityMeasure_uniformMeasure hab
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hne : ENNReal.ofReal (b - a) ≠ 0 := by simpa using hab
  have htop : ENNReal.ofReal (b - a) ≠ ⊤ := by simp
  have hset : Set.Iic x ∩ Set.Ioc a b = Set.Ioc a (min b x) := by
    ext y; simp [Set.mem_Iic, Set.mem_Ioc, and_comm]; tauto
  rw [cdf_eq_real, Measure.real, uniformMeasure_apply, hset, Real.volume_Ioc]
  split_ifs with h1 h2
  · -- below the interval: the truncated interval is empty
    have hxb : x ≤ b := le_trans h1 hab.le
    have hxa : x - a ≤ 0 := by linarith
    have hzero : ENNReal.ofReal (x - a) = 0 := ENNReal.ofReal_eq_zero.mpr hxa
    rw [min_eq_right hxb, hzero, mul_zero, ENNReal.toReal_zero]
  · -- above the interval: the normalization cancels
    rw [min_eq_left h2, ENNReal.inv_mul_cancel hne htop, ENNReal.toReal_one]
  · -- inside: the linear rise
    have hax : a < x := lt_of_not_ge h1
    have hxb : x ≤ b := (not_le.mp h2).le
    rw [min_eq_right hxb, ← ENNReal.ofReal_inv_of_pos hba,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    field_simp

/-- A function integrable on `Set.Ioc a b` is integrable for the uniform measure on that
interval. No hypothesis on the endpoints is needed. -/
theorem integrable_uniformMeasure {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {g : ℝ → E}
    (hg : IntegrableOn g (Set.Ioc a b)) : Integrable g (uniformMeasure a b) := by
  rcases lt_or_ge a b with hab | hba
  · rw [uniformMeasure_eq_smul]
    exact hg.smul_measure (by simpa using hab)
  · simp [uniformMeasure_eq_zero_of_le hba]

/-- The integral against the uniform measure on `Set.Ioc a b` is the average
`(b - a)⁻¹ • ∫ x in a..b, g x` of `g` over the interval. -/
theorem integral_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hab : a ≤ b) (g : ℝ → E) :
    ∫ x, g x ∂uniformMeasure a b = (b - a)⁻¹ • ∫ x in a..b, g x := by
  rw [uniformMeasure_eq_smul, integral_smul_measure, intervalIntegral.integral_of_le hab,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The mean of the uniform distribution on `Set.Ioc a b` is the midpoint `(a + b) / 2`. -/
theorem integral_id_uniformMeasure {a b : ℝ} (hab : a < b) :
    ∫ x, x ∂uniformMeasure a b = (a + b) / 2 := by
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  rw [uniformMeasure_eq_smul, integral_smul_measure,
    ← intervalIntegral.integral_of_le hab.le]
  simp only [integral_id]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, smul_eq_mul]
  field_simp
  ring

/-- The variance of the uniform distribution on `Set.Ioc a b` is `(b - a) ^ 2 / 12`, including
for equal endpoints. -/
theorem variance_id_uniformMeasure {a b : ℝ} (hab : a ≤ b) :
    variance id (uniformMeasure a b) = (b - a) ^ 2 / 12 := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [variance]
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq]
  rw [integral_id_uniformMeasure hab, uniformMeasure_eq_smul, integral_smul_measure,
    ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2) ((a + b) / 2)]
  simp only [integral_pow]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, smul_eq_mul]
  field_simp
  ring

/-! ### Exponential transforms

The uniform law has bounded support, so *every* exponential moment exists and the moment generating
function is finite on all of `ℝ`. The MGF formulas split at `t = 0`: the quotient
`(exp (t * b) - exp (t * a)) / ((b - a) * t)` has a removable singularity there, and rather than
push a proof through it the value `1` is given directly. -/

/-- The uniform law is carried by its interval. -/
theorem ae_mem_Ioc_uniformMeasure {a b : ℝ} : ∀ᵐ x ∂uniformMeasure a b, x ∈ Set.Ioc a b :=
  ae_cond_mem measurableSet_Ioc

/-- The uniform law is zero or a probability measure for every pair of endpoints, since it is a
conditional measure. -/
instance isZeroOrProbabilityMeasure_uniformMeasure {a b : ℝ} :
    IsZeroOrProbabilityMeasure (uniformMeasure a b) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure (cond volume (Set.Ioc a b)))

/-- **Every exponential moment of the uniform law exists.**

The support is bounded, so `exp (t * x)` is bounded above by `exp (|t| * max |a| |b|)` almost
everywhere, and the measure is finite. No hypothesis on the endpoints is needed. -/
@[simp]
theorem integrableExpSet_id_uniformMeasure {a b : ℝ} :
    integrableExpSet id (uniformMeasure a b) = Set.univ := by
  ext t
  simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
    (ae_mem_Ioc_uniformMeasure.mono fun _ h => Set.Ioc_subset_Icc_self h)

/-- The identity is in `L^p` of the uniform law for every `p`, `∞` included, and every pair of
endpoints. -/
theorem memLp_id_uniformMeasure {a b : ℝ} (p : ℝ≥0∞) : MemLp id p (uniformMeasure a b) :=
  memLp_of_bounded (ae_mem_Ioc_uniformMeasure.mono fun _ h ↦ Set.Ioc_subset_Icc_self h)
    aestronglyMeasurable_id p

/-- The moment generating function of the uniform law at `0` is `1`.

Deliberately not `@[simp]`: `simp` already rewrites `mgf id μ 0` to `μ.real Set.univ`, so this
left-hand side is not in normal form and the repo's simpNF linter rejects the annotation. For a
probability measure `simp` then closes the goal on its own, which makes the annotation redundant as
well as ill-formed. -/
theorem mgf_id_uniformMeasure_zero {a b : ℝ} (hab : a < b) :
    mgf id (uniformMeasure a b) 0 = 1 := by
  have := isProbabilityMeasure_uniformMeasure hab
  exact mgf_zero

/-- **The moment generating function of the uniform law**, away from the removable singularity,
including for equal endpoints. -/
theorem mgf_id_uniformMeasure {a b t : ℝ} (hab : a ≤ b) (ht : t ≠ 0) :
    mgf id (uniformMeasure a b) t =
      (Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp [mgf]
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hint : ∫ x in Set.Ioc a b, Real.exp (t * x)
      = (Real.exp (t * b) - Real.exp (t * a)) / t := by
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) ht]
    simp [integral_exp]
    field_simp
  rw [mgf, uniformMeasure_eq_smul, integral_smul_measure]
  simp only [id_eq]
  rw [hint, ENNReal.toReal_inv, ENNReal.toReal_ofReal hba.le, smul_eq_mul]
  field_simp

/-! ### The cumulant generating function

The cgf is the real logarithm of the mgf, so it is only meaningful once the mgf is known to be
strictly positive. That positivity is proved here rather than assumed: `mgf_id_uniformMeasure_pos`
follows from `mgf_pos`, whose integrability hypothesis is exactly what
`integrableExpSet_id_uniformMeasure` supplies. -/

/-- Every exponential moment of the uniform law is integrable, read off the exponential-moment
set. -/
theorem integrable_exp_mul_id_uniformMeasure {a b t : ℝ} :
    Integrable (fun x => Real.exp (t * x)) (uniformMeasure a b) := by
  have h : t ∈ integrableExpSet id (uniformMeasure a b) := by
    rw [integrableExpSet_id_uniformMeasure]
    exact Set.mem_univ t
  simpa [integrableExpSet, id_eq] using h

/-- **The moment generating function of the uniform law is strictly positive.**

This is what makes the cgf's logarithm meaningful; it is not a side remark. -/
theorem mgf_id_uniformMeasure_pos {a b : ℝ} (hab : a < b) (t : ℝ) :
    0 < mgf id (uniformMeasure a b) t := by
  have := isProbabilityMeasure_uniformMeasure hab
  exact mgf_pos integrable_exp_mul_id_uniformMeasure

/-- The cumulant generating function of the uniform law at `0` is `0`. No hypothesis on the
endpoints is needed: the law is zero or a probability measure. -/
theorem cgf_id_uniformMeasure_zero {a b : ℝ} : cgf id (uniformMeasure a b) 0 = 0 :=
  cgf_zero

/-- **The cumulant generating function of the uniform law**, including at zero and for equal
endpoints. -/
theorem cgf_id_uniformMeasure {a b t : ℝ} (hab : a ≤ b) :
    cgf id (uniformMeasure a b) t =
      Real.log ((Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t)) := by
  rw [cgf]
  rcases hab.eq_or_lt with rfl | hab
  · simp [mgf]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [mgf_id_uniformMeasure_zero hab]
    simp
  · rw [mgf_id_uniformMeasure hab.le ht]

/-! ### The characteristic function

Kept clear of the real mgf development above: this is a complex-valued calculation, which
evaluates the integral with `integral_uniformMeasure`. It splits at `t = 0` for the same reason the
mgf does — the quotient has a removable singularity there. -/

/-- The characteristic function of the uniform law at `0` is `1`. -/
theorem charFun_uniformMeasure_zero {a b : ℝ} (hab : a < b) :
    charFun (uniformMeasure a b) 0 = 1 := by
  have := isProbabilityMeasure_uniformMeasure hab
  simp [charFun_zero]

/-- **The characteristic function of the uniform law**, away from the removable singularity,
including for equal endpoints. -/
theorem charFun_uniformMeasure {a b t : ℝ} (hab : a ≤ b) (ht : t ≠ 0) :
    charFun (uniformMeasure a b) t
      = (Complex.exp (Complex.I * b * t) - Complex.exp (Complex.I * a * t))
          / (Complex.I * ((b - a : ℝ)) * t) := by
  have hc : (Complex.I * t) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ht]
  have hx (x : ℝ) : (t : ℂ) * x * Complex.I = Complex.I * t * x := by ring
  rw [charFun_apply_real, integral_uniformMeasure hab]
  simp only [hx]
  rw [integral_exp_mul_complex hc, Complex.real_smul]
  push_cast
  rw [inv_mul_eq_div, div_div]
  congr 1
  · ring_nf
  · ring

/-- The characteristic function of the uniform law on `[-1, 1]` is the sinc function. -/
@[simp]
theorem charFun_uniformMeasure_neg_one_one (t : ℝ) :
    charFun (uniformMeasure (-1) 1) t = (Real.sinc t : ℂ) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [charFun_uniformMeasure_zero (by norm_num : (-1 : ℝ) < 1)]
  have hexp (x : ℝ) : Complex.exp (Complex.I * x * t) =
      Complex.cos (x * (t : ℂ)) + Complex.sin (x * (t : ℂ)) * Complex.I := by
    rw [mul_assoc, mul_comm, Complex.exp_mul_I]
  rw [charFun_uniformMeasure (by norm_num) ht, hexp, hexp, Real.sinc_of_ne_zero ht]
  simp
  field_simp

end Probability

end TauCeti

/-! ### Random variables with the uniform law -/

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a b : ℝ}

/-- An interval-uniform random variable is integrable, including when its totalized law is zero. -/
theorem integrable_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) : Integrable X P := by
  apply hX.integrable
  exact TauCeti.Probability.integrable_uniformMeasure
    (Continuous.integrableOn_Ioc continuous_id)

/-- The expectation of an interval-uniform random variable is the midpoint of its interval. -/
theorem integral_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) (hab : a < b) :
    ∫ ω, X ω ∂P = (a + b) / 2 := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_uniformMeasure hab]

/-- The variance of an interval-uniform random variable is one twelfth of the squared interval
length, including for equal endpoints. -/
theorem variance_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) (hab : a ≤ b) :
    variance X P = (b - a) ^ 2 / 12 := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_uniformMeasure hab]

/-- The exact exponential-integrability domain of an interval-uniform random variable is all of
the real line. -/
theorem integrableExpSet_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) :
    integrableExpSet X P = Set.univ := by
  refine Set.eq_univ_of_forall fun t ↦ ?_
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Function.comp_def] using
    hX.integrable_comp
      (TauCeti.Probability.integrable_exp_mul_id_uniformMeasure (a := a) (b := b) (t := t))

/-- The moment-generating function of an interval-uniform random variable away from zero,
including for equal endpoints. -/
theorem mgf_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) (hab : a ≤ b)
    {t : ℝ} (ht : t ≠ 0) :
    mgf X P t = (Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_uniformMeasure hab ht]

/-- The cumulant-generating function of an interval-uniform random variable, including for equal
endpoints. -/
theorem cgf_uniformMeasure (hX : HasLaw X (uniformMeasure a b) P) (hab : a ≤ b)
    (t : ℝ) :
    cgf X P t =
      Real.log ((Real.exp (t * b) - Real.exp (t * a)) / ((b - a) * t)) := by
  rw [cgf, ← mgf_id_map hX.aemeasurable, hX.map_eq]
  simpa only [cgf] using TauCeti.Probability.cgf_id_uniformMeasure (t := t) hab

end ProbabilityTheory.HasLaw

namespace TauCeti

namespace Probability

/-! ### Affine transport

Every uniform law is an affine image of the standard one on `Set.Ioc 0 1`. This is what lets a
statement proved for `uniformMeasure 0 1` be transported to a general interval instead of reproved,
and it is the scalar case of the change-of-variables pattern the later families reuse.

The supporting interval-preimage lemma is private because it is a generic fact about affine
maps. The Lebesgue pushforward computation uses `TauCeti.map_volume_mul_add`. -/

/-- The affine map carries `Set.Ioc 0 1` onto `Set.Ioc a b`, stated as a preimage. -/
private theorem preimage_affine_Ioc {a b : ℝ} (hab : a < b) :
    (fun x : ℝ => a + (b - a) * x) ⁻¹' Set.Ioc a b = Set.Ioc 0 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- The standard uniform law is Lebesgue measure restricted to the unit interval. -/
theorem uniformMeasure_zero_one_eq_restrict_Ioc :
    uniformMeasure 0 1 = volume.restrict (Set.Ioc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul]
  norm_num

/-- The distribution function of the uniform law on the open unit interval is the identity
there. -/
theorem cdf_volume_restrict_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    cdf (volume.restrict (Set.Ioo (0 : ℝ) 1)) s = s := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← uniformMeasure_zero_one_eq_restrict_Ioc]
  simp [cdf_uniformMeasure zero_lt_one, hs.1.not_ge, hs.2.not_ge]

/-- The distribution function of the uniform law on the closed unit interval is the identity
there. -/
theorem cdf_volume_restrict_Icc_zero_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) t = t := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← uniformMeasure_zero_one_eq_restrict_Ioc,
    cdf_uniformMeasure zero_lt_one]
  split_ifs <;> linarith [ht.1, ht.2]

/-- **Every uniform law is an affine image of the standard one.** -/
theorem map_uniformMeasure_affine {a b : ℝ} (hab : a < b) :
    (uniformMeasure 0 1).map (fun x => a + (b - a) * x) = uniformMeasure a b := by
  have hba : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hmeas : Measurable (fun x : ℝ => a + (b - a) * x) := by fun_prop
  have hmap : Measure.map (fun x : ℝ => a + (b - a) * x) volume =
      ENNReal.ofReal |b - a|⁻¹ • volume := by
    simpa only [add_comm, abs_inv] using map_volume_mul_add (ne_of_gt hba) a
  rw [uniformMeasure_zero_one_eq_restrict_Ioc, ← preimage_affine_Ioc hab,
    ← Measure.restrict_map hmeas measurableSet_Ioc, hmap, abs_of_pos hba, Measure.restrict_smul,
    uniformMeasure_eq_smul, ENNReal.ofReal_inv_of_pos hba]

/-! ### Measurability in the endpoints -/

/-- Mathlib's uniform density on `Set.Ioc a b` is measurable jointly in the two endpoints and the
point.

This is the input `MeasureTheory.measurable_withDensity` needs; `measurable_uniformPDF`
fixes the set and is too weak for it. -/
@[fun_prop]
theorem measurable_uncurry_uniformPDF :
    Measurable fun q : (ℝ × ℝ) × ℝ => pdf.uniformPDF (Set.Ioc q.1.1 q.1.2) q.2 volume := by
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ Set.Ioc q.1.1 q.1.2} := by
    simpa only [Set.mem_Ioc, Set.ofPred_and] using
      (measurableSet_lt measurable_fst.fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.snd)
  simp only [pdf.uniformPDF_ite, Real.volume_Ioc]
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- **The uniform family is measurable in its endpoints.**

With `MeasureTheory.Measure` carrying the Giry measurable structure, this is what lets a uniform law
with random endpoints be assembled into a `ProbabilityTheory.Kernel`. No `a < b` hypothesis: on a
degenerate interval the value is the zero measure, which is where the map is constant. -/
@[fun_prop]
theorem measurable_uniformMeasure : Measurable fun p : ℝ × ℝ => uniformMeasure p.1 p.2 := by
  simp only [uniformMeasure_eq_withDensity]
  exact measurable_withDensity (μ := volume) measurable_uncurry_uniformPDF

/-- The mean of `cos (t + n b)` over a phase `b` uniform on `[0, 2π]` is `0`, for an integer
`n ≠ 0`. -/
@[simp]
theorem integral_cos_add_intCast_mul_uniformMeasure (t : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ∫ b, Real.cos (t + n * b) ∂uniformMeasure 0 (2 * Real.pi) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [integral_uniformMeasure Real.two_pi_pos.le, intervalIntegral.integral_comp_add_mul _ hn',
    integral_cos, mul_zero, add_zero, Real.sin_add_int_mul_two_pi, sub_self, smul_zero, smul_zero]

/-- The mean of `2 cos (a + b) cos (c + b)` over a phase `b` uniform on `[0, 2π]` is `cos (a - c)`,
for all real `a` and `c`. -/
@[simp]
theorem integral_two_mul_cos_mul_cos_uniformMeasure (a c : ℝ) :
    ∫ b, 2 * Real.cos (a + b) * Real.cos (c + b) ∂uniformMeasure 0 (2 * Real.pi) =
      Real.cos (a - c) := by
  have := isProbabilityMeasure_uniformMeasure Real.two_pi_pos
  have h (b : ℝ) : 2 * Real.cos (a + b) * Real.cos (c + b) =
      Real.cos (a - c) + Real.cos (a + c + (2 : ℤ) * b) := by
    rw [Real.two_mul_cos_mul_cos]
    push_cast
    ring_nf
  have hi : Integrable (fun b ↦ Real.cos (a + c + (2 : ℤ) * b)) (uniformMeasure 0 (2 * Real.pi)) :=
    .of_bound (by fun_prop) 1 (.of_forall fun b ↦ Real.abs_cos_le_one _)
  simp only [h]
  rw [integral_add (integrable_const _) hi,
    integral_cos_add_intCast_mul_uniformMeasure _ two_ne_zero]
  simp

end Probability

end TauCeti
