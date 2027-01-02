/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.PDF
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Gamma.CharFun
import TauCeti.Probability.Moments.Basic
-- Non-public: the finite-extrema CDF formulas are used only inside proofs.
import TauCeti.Probability.Distributions.Relations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Elementary theory of the exponential distribution

This file completes the elementary moment, transform, and tail API for Mathlib's exponential
measure, parametrized by its rate. For a positive rate `r`, it evaluates all moments, identifies
the exact exponential-moment domain, computes the moment- and cumulant-generating functions and the
characteristic function, and deduces the mean and variance. It also establishes the memoryless
property and computes the law of the minimum of independent exponentials.

**Moments come from one formula.** `integral_pow_expMeasure` computes every moment,
`∫ x ^ n ∂(expMeasure r) = n ! / r ^ n`, and the mean and second moment are its `n = 1` and `n = 2`
specializations.

**The exponential law is the shape-one Gamma law.** Mathlib defines `expMeasure r` as
`gammaMeasure 1 r`, so the moments, the exponential-integrability domain, and the transforms are
the `a = 1` cases of the Gamma results in `TauCeti.Probability.Distributions.Gamma.Basic` and
`TauCeti.Probability.Distributions.Gamma.CharFun`, rewritten into their exponential closed forms.

## Main results

* `integrable_expMeasure_iff`, `integral_expMeasure_eq`,
  `integrable_expMeasure_iff_integrableOn_Ioi`, `integral_expMeasure_eq_integral_Ioi` —
  integrability and integration against the exponential law, transferred to the real density;
* `lintegral_expMeasure_eq_lintegral_Ioi` — the same for integrals of nonnegative functions;
* `ae_pos_of_hasLaw_expMeasure`, `pos_of_hasLaw_expMeasure` — an exponential random variable is
  almost surely positive, and on a probability space its rate is positive;
* `integrable_pow_expMeasure` — every moment is integrable (for `r ≤ 0` the measure is zero);
* `integral_pow_expMeasure` — the `n`-th moment, `n ! / r ^ n`, for `0 < r`;
* `integrable_rpow_expMeasure_iff`, `integral_rpow_expMeasure` — the exact real-power moment
  threshold `-1 < q` and formula `Gamma (1 + q) / r ^ q`, for `0 < r`;
* `integral_id_expMeasure`, `integral_sq_expMeasure` — the mean and the second moment;
* `variance_id_expMeasure` — the variance `(r ^ 2)⁻¹`;
* `memLp_id_expMeasure` — the identity is square-integrable, for `0 < r`;
* `integral_id_withDensity_exponentialPDF_add_inv` — the exponential density translated by its mean
  has barycenter `0`;
* `memLp_log_expMeasure`, `integrable_log_expMeasure`, `integral_log_expMeasure` — finite moments,
  integrability, and the mean of the logarithm under a positive-rate exponential law;
* `integrable_exp_mul_expMeasure_iff` — exact exponential integrability threshold `t < r`;
* `integrable_exp_mul_sub_expMeasure_iff`, `mgf_sub_const_expMeasure` — the exponential
  integrability threshold and moment-generating function for a shifted law;
* `integrableExpSet_id_expMeasure` — exact domain `(-∞, r)`;
* `mgf_id_expMeasure` — moment-generating function `r / (r - t)`;
* `cgf_id_expMeasure` — cumulant-generating function `log (r / (r - t))`;
* `charFun_expMeasure` — characteristic function `(r : ℂ) / (r - I * t)`;
* the results in `ProbabilityTheory.HasLaw` with the same moment or transform name transfer the
  real-power moments, natural moments, mean, variance, exact exponential-moment criterion, MGF,
  and CGF to every random variable with the exponential law;
* `measureReal_Ioi_expMeasure`, `measure_Ioi_expMeasure` — tail probabilities;
* `expMeasure_map_const_mul`, `ProbabilityTheory.HasLaw.const_mul_expMeasure` — positive scaling
  divides the rate at the measure and random-variable levels;
* `memoryless_expMeasure` — the conditional tail is unchanged by elapsed time;
* `map_sub_cond_expMeasure` — conditional on exceeding a nonnegative threshold, the excess
  has the original exponential law;
* `setLIntegral_Ioi_comp_sub_expMeasure` — the same statement for integrals of functions of the
  excess;
* `expMeasure_Ioi_inter_preimage_sub` — the same statement for events: exceeding the threshold
  and then the excess lying in `B` factors as a product of probabilities;
* `withDensity_exp_neg_mul_expMeasure` — reweighting the exponential law of rate `r` by
  `exp (-(c * t))` gives `ENNReal.ofReal (r / (r + c))` times the exponential law of rate `r + c`
  when `0 < r + c`;
* `map_min_expMeasure` — the minimum map sends a product of exponential laws to the exponential
  law whose rate is the sum of the rates;
* `hasLaw_min_expMeasure_of_indepFun` — minimum of independent exponentials;
* `hasLaw_min_iid_expMeasure` — minimum of `d` i.i.d. exponentials of rate `r` is exponential of
  rate `d * r`.
* `nnrealExpMeasure`, `hasLaw_nnrealExpMeasure_iff` — the exponential measure transported to `ℝ≥0`
  and its law equivalence with `expMeasure`; `lintegral_coe_nnrealExpMeasure` — its mean `r⁻¹`;
  `nnrealExpMeasure_setOf_lt`, `nnrealExpMeasure_Ioi` — its tail probabilities;
  `lintegral_nnrealExpMeasure_eq_lintegral_Ioi` — integration against its density;
  `setLIntegral_Ioi_nnrealExpMeasure` — its memorylessness, for integrals of functions.

## References

* [mathlib4#35504](https://github.com/leanprover-community/mathlib4/pull/35504) by Joakim
  Björnander (Apache 2.0): the names and theorem shapes of the mgf, moment and memorylessness
  results below, and the proof of memorylessness, are adapted from it.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {a r s t : ℝ} {n : ℕ}

/-- `expMeasure r` is the Lebesgue measure weighted by its exponential density. -/
theorem expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

end TauCeti.Probability

namespace ProbabilityTheory

/-- The exponential measure is zero when its rate is nonpositive. -/
@[simp]
theorem expMeasure_of_nonpos {r : ℝ} (hr : r ≤ 0) : expMeasure r = 0 := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    TauCeti.Probability.exponentialPDF_eq_zero_of_nonpos hr, withDensity_zero]

end ProbabilityTheory

namespace TauCeti.Probability

/-- Every singleton has zero exponential measure, for every rate. -/
instance nullSingletonClass_expMeasure (r : ℝ) : NullSingletonClass (expMeasure r) := by
  rw [expMeasure_eq_withDensity]
  infer_instance

/-- `expMeasure r` is its exponential density against Lebesgue measure restricted to the
positive half-line. -/
theorem expMeasure_eq_withDensity_restrict_Ioi (r : ℝ) :
    expMeasure r = (volume.restrict (Ioi (0 : ℝ))).withDensity (exponentialPDF r) := by
  -- Mathlib defines the exponential measure and density as the shape-one Gamma versions.
  change gammaMeasure 1 r = (volume.restrict (Ioi (0 : ℝ))).withDensity (gammaPDF 1 r)
  exact gammaMeasure_eq_withDensity_restrict_Ioi 1 r

/-- The integral of a nonnegative function under the exponential law, as an integral against the
exponential density on `(0, ∞)`. This holds for every `r`: for `r ≤ 0` both sides are zero. No
measurability is needed. -/
theorem lintegral_expMeasure_eq_lintegral_Ioi (r : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x, g x ∂expMeasure r = ∫⁻ x in Ioi 0, ENNReal.ofReal (r * exp (-(r * x))) * g x := by
  have hm : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [expMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Pi.mul_apply, exponentialPDF_eq, ite_eq_left (le_of_lt hx)]

/-- The measure `expMeasure r` is concentrated on the positive reals, for every `r`. For `0 < r`
this says an exponential random variable is almost surely positive; for `r ≤ 0` the measure is
zero and the statement holds trivially. -/
theorem ae_pos_expMeasure (r : ℝ) : ∀ᵐ x ∂expMeasure r, 0 < x := by
  rw [expMeasure]
  exact ae_pos_gammaMeasure 1 r

/-- A random variable with an exponential law is almost surely positive. -/
theorem ae_pos_of_hasLaw_expMeasure {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (expMeasure r) P) : ∀ᵐ ω ∂P, 0 < X ω :=
  (hX.ae_iff measurableSet_Ioi.mem).2 (ae_pos_expMeasure r)

/-- A nonnegative random variable with an exponential law has probability strictly less than
one of being zero. -/
lemma measure_eq_zero_lt_one_of_hasLaw_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0}
    (hlaw : HasLaw (fun ω ↦ (X ω : ℝ)) (expMeasure r) P) :
    P {ω | X ω = 0} < 1 := by
  refine (measure_mono_null (fun ω hω ↦ ?_)
    (ae_iff.1 (ae_pos_of_hasLaw_expMeasure hlaw))).trans_lt zero_lt_one
  simp_all

/-- The rate of an exponential law of a random variable on a probability space is positive,
because `expMeasure r` is the zero measure for `r ≤ 0`. -/
theorem pos_of_hasLaw_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasLaw X (expMeasure r) P) : 0 < r := by
  by_contra! hr
  obtain ⟨h⟩ := hX.isProbabilityMeasure_iff.1 ‹_›
  simp [expMeasure_of_nonpos hr] at h

/-- Scaling an exponential variable by a positive constant divides its rate by that constant. -/
@[simp]
theorem expMeasure_map_const_mul {c : ℝ} (hc : 0 < c) :
    (expMeasure r).map (c * ·) = expMeasure (r / c) := by
  simpa only [expMeasure] using gammaMeasure_map_const_mul hc

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

/-- Multiplying an exponential random variable by a positive constant divides its rate by that
constant. -/
theorem const_mul_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {r c : ℝ} (hX : HasLaw X (expMeasure r) P) (hc : 0 < c) :
    HasLaw (fun ω ↦ c * X ω) (expMeasure (r / c)) P := by
  rw [← expMeasure_map_const_mul hc]
  exact (hasLaw_map (measurable_const_mul c).aemeasurable).fun_comp hX

end ProbabilityTheory.HasLaw

namespace TauCeti.Probability

/-- `expMeasure r` presented by its real-valued density, the form in which the real-density
`withDensity` lemmas of `TauCeti/MeasureTheory/Integral/Bochner/WithDensity.lean` apply. -/
private lemma expMeasure_eq_withDensity_ofReal (r : ℝ) :
    expMeasure r = volume.withDensity fun x => ENNReal.ofReal (exponentialPDFReal r x) :=
  (rfl)

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against an exponential law with positive
rate exactly when its density-weighted version is Lebesgue integrable. -/
theorem integrable_expMeasure_iff (hr : 0 < r) {g : ℝ → E} :
    Integrable g (expMeasure r) ↔ Integrable fun x => exponentialPDFReal r x • g x := by
  rw [expMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_exponentialPDFReal r).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg hr))

/-- **Integral transfer.** An integral against an exponential law with positive rate is the
density-weighted Lebesgue integral. -/
theorem integral_expMeasure_eq (hr : 0 < r) (g : ℝ → E) :
    ∫ x, g x ∂expMeasure r = ∫ x, exponentialPDFReal r x • g x := by
  rw [expMeasure_eq_withDensity_ofReal]
  exact MeasureTheory.integral_withDensity_ofReal
    (measurable_exponentialPDFReal r).aemeasurable (ae_of_all _ (exponentialPDFReal_nonneg hr)) g

/-- Integrability against an exponential law is integrability of the weighted integrand over
`(0, ∞)`. -/
theorem integrable_expMeasure_iff_integrableOn_Ioi (hr : 0 < r) (g : ℝ → E) :
    Integrable g (expMeasure r) ↔
      IntegrableOn (fun x => (r * exp (-(r * x))) • g x) (Ioi 0) := by
  rw [expMeasure, integrable_gammaMeasure_iff_integrableOn_Ioi one_pos hr]
  simp only [Real.rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]

/-- An integral against an exponential law is the set integral of the weighted integrand over
`(0, ∞)`. -/
theorem integral_expMeasure_eq_integral_Ioi (hr : 0 < r) (g : ℝ → E) :
    ∫ x, g x ∂expMeasure r = ∫ x in Ioi 0, (r * exp (-(r * x))) • g x := by
  rw [expMeasure, integral_gammaMeasure_eq_integral_Ioi one_pos hr]
  simp only [Real.rpow_one, Gamma_one, div_one, sub_self, rpow_zero, mul_one]

end Transfer

/-- A real power is integrable under a positive-rate exponential law exactly when its exponent
is greater than `-1`. -/
@[simp]
theorem integrable_rpow_expMeasure_iff (hr : 0 < r) (q : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ q) (expMeasure r) ↔ -1 < q := by
  rw [expMeasure, integrable_rpow_gammaMeasure_iff one_pos hr]

/-- The real-power moment of a positive-rate exponential law, on its exact integrability
domain. -/
theorem integral_rpow_expMeasure (hr : 0 < r) {q : ℝ} (hq : -1 < q) :
    ∫ x : ℝ, x ^ q ∂expMeasure r = Real.Gamma (1 + q) / r ^ q := by
  rw [expMeasure, integral_rpow_gammaMeasure one_pos hr hq, Real.Gamma_one, div_one,
    Real.rpow_neg hr.le, inv_mul_eq_div]

/-- **Every moment of the exponential law is integrable.** This is not implied by the moment
formula below: Lean's integral is defined for non-integrable functions too, so an integral equality
alone says nothing about finiteness. For a nonpositive rate the totalized measure is zero. -/
@[simp]
theorem integrable_pow_expMeasure (n : ℕ) :
    Integrable (fun x => x ^ n) (expMeasure r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [expMeasure_of_nonpos hr]
    exact integrable_zero_measure
  rw [expMeasure]
  exact integrable_pow_gammaMeasure one_pos hr n

/-- **The moments of the exponential law.** `∫ x ^ n ∂(expMeasure r) = n ! / r ^ n`, for every `n`.

No nondegeneracy hypothesis on `n` is needed: at `n = 0` both sides are `1`. The mean and the
second moment below are the `n = 1` and `n = 2` cases. -/
@[simp]
theorem integral_pow_expMeasure (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂(expMeasure r) = (Nat.factorial n : ℝ) / r ^ n := by
  rw [expMeasure, integral_pow_gammaMeasure one_pos hr, add_comm,
    Real.Gamma_nat_eq_factorial, Real.Gamma_one, one_mul]

/-- **The mean of the exponential law** with rate `r` is `r⁻¹`. -/
@[simp]
theorem integral_id_expMeasure (hr : 0 < r) : ∫ x, x ∂(expMeasure r) = r⁻¹ := by
  simpa using integral_pow_expMeasure hr 1

/-- The second moment of the exponential law with rate `r` is `2 / r ^ 2`. -/
theorem integral_sq_expMeasure (hr : 0 < r) : ∫ x, x ^ 2 ∂(expMeasure r) = 2 / r ^ 2 := by
  simpa using integral_pow_expMeasure hr 2

/-- **The variance of the exponential law** with rate `r` is `(r ^ 2)⁻¹`. -/
@[simp]
theorem variance_id_expMeasure (hr : 0 < r) : Var[id; expMeasure r] = (r ^ 2)⁻¹ := by
  rw [expMeasure, variance_id_gammaMeasure one_pos hr, one_div]

/-- The identity function belongs to `L²` of an exponential law with positive rate. -/
theorem memLp_id_expMeasure (hr : 0 < r) : MemLp id 2 (expMeasure r) := by
  rw [expMeasure]
  exact memLp_id_gammaMeasure one_pos hr

/-- The exponential density of rate `r > 0` translated to its barycenter,
`x ↦ r e^{-(r x + 1)}` on `[-r⁻¹, ∞)`, has barycenter `0`. For `r ≤ 0` the density is `0`. -/
@[simp]
theorem integral_id_withDensity_exponentialPDF_add_inv (r : ℝ) :
    ∫ x, x ∂volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · simp [hr]
  have hmap : volume.withDensity (fun x ↦ exponentialPDF r (x + r⁻¹)) =
      (expMeasure r).map (· + -r⁻¹) := by
    simp [expMeasure_eq_withDensity]
  have := isProbabilityMeasure_expMeasure hr
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure r) :=
    (memLp_id_expMeasure hr).integrable one_le_two
  rw [hmap, integral_map (by fun_prop) (by fun_prop),
    integral_add hint (integrable_const _), integral_id_expMeasure hr]
  simp

/-- The logarithm belongs to every finite `Lᵖ` space under a positive-rate exponential law. -/
theorem memLp_log_expMeasure (hr : 0 < r) (p : ℝ≥0) : MemLp log p (expMeasure r) := by
  apply memLp_of_mem_interior_integrableExpSet
  apply interior_mono (s := Ioi (-1))
  · intro t ht
    rw [integrableExpSet, expMeasure]
    refine ((integrable_rpow_gammaMeasure_iff one_pos hr t).2 ht).congr ?_
    filter_upwards [ae_pos_gammaMeasure 1 r] with x hx
    rw [Real.rpow_def_of_pos hx]
    congr 1
    ring
  · simp

/-- The logarithm is integrable under every positive-rate exponential law. -/
@[simp]
theorem integrable_log_expMeasure (hr : 0 < r) : Integrable log (expMeasure r) :=
  memLp_one_iff_integrable.mp (memLp_log_expMeasure hr 1)

/-- The mean of the logarithm under an exponential law of positive rate `r` is
`-γ - log r`. -/
@[simp]
theorem integral_log_expMeasure (hr : 0 < r) :
    ∫ e : ℝ, log e ∂expMeasure r = -Real.eulerMascheroniConstant - log r := by
  rw [integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  have hscale := integral_comp_mul_left_Ioi'
    (fun y : ℝ => exp (-y) * log (y / r)) 0 hr
  simp only [mul_zero, mul_div_cancel_left₀ _ hr.ne', smul_eq_mul] at hscale
  have hlog : IntegrableOn (fun x : ℝ => log x * exp (-x)) (Ioi 0) := by
    simpa only [one_mul, mul_one, neg_mul, smul_eq_mul, mul_comm] using
      (integrable_expMeasure_iff_integrableOn_Ioi one_pos log).mp
        (integrable_log_expMeasure one_pos)
  calc
    (∫ x in Ioi 0, r * exp (-(r * x)) * log x) =
        r * ∫ x in Ioi 0, exp (-(r * x)) * log x := by
      rw [← integral_const_mul]
      congr 1
      funext x
      ring
    _ = ∫ x in Ioi 0, exp (-x) * log (x / r) := hscale
    (∫ x in Ioi 0, exp (-x) * log (x / r)) =
        ∫ x in Ioi 0, log x * exp (-x) - log r * exp (-x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [log_div (ne_of_gt hx) hr.ne']
      ring
    _ = -Real.eulerMascheroniConstant - log r := by
      rw [integral_sub hlog ((integrableOn_exp_neg_Ioi 0).const_mul _),
        integral_const_mul, integral_exp_neg_Ioi_zero]
      linarith [Real.eulerMascheroniConstant_eq_neg_integral_log]

/-- **The exact exponential-integrability threshold.** The integrand `exp (t * x)` is integrable
against an exponential law with positive rate `r` exactly when `t < r`. -/
@[simp]
lemma integrable_exp_mul_expMeasure_iff (hr : 0 < r) :
    Integrable (fun x => exp (t * x)) (expMeasure r) ↔ t < r := by
  rw [expMeasure]
  exact ⟨fun h => not_le.mp fun hrt => not_integrable_exp_mul_id_gammaMeasure one_pos hr hrt h,
    integrable_exp_mul_id_gammaMeasure one_pos hr⟩

/-- **The exact exponential-integrability domain** of an exponential law with positive rate is
`(-∞, r)`. -/
@[simp]
theorem integrableExpSet_id_expMeasure (hr : 0 < r) :
    integrableExpSet id (expMeasure r) = Set.Iio r := by
  rw [expMeasure, integrableExpSet_id_gammaMeasure one_pos hr]

/-- **The moment-generating function of an exponential law** with positive rate, on its finiteness
domain `t < r`. -/
@[simp]
theorem mgf_id_expMeasure (hr : 0 < r) (ht : t < r) :
    mgf id (expMeasure r) t = r / (r - t) := by
  rw [expMeasure, mgf_id_gammaMeasure one_pos hr ht, Real.rpow_neg_one,
    one_sub_div hr.ne', inv_div]

/-- A shifted exponential law has an exponential moment exactly below its rate. -/
@[simp]
theorem integrable_exp_mul_sub_expMeasure_iff (hr : 0 < r) (t c : ℝ) :
    Integrable (fun x : ℝ => exp (t * (x - c))) (expMeasure r) ↔ t < r := by
  rw [integrable_exp_mul_sub_const_iff, integrable_exp_mul_expMeasure_iff hr]

/-- The MGF of a shifted positive-rate exponential law, on its integrability domain. -/
@[simp]
theorem mgf_sub_const_expMeasure (hr : 0 < r) (ht : t < r) (c : ℝ) :
    mgf (fun x : ℝ => x - c) (expMeasure r) t =
      exp (-(t * c)) * (r / (r - t)) := by
  have h : mgf (fun x : ℝ => x - c) (expMeasure r) t =
      exp (-(t * c)) * mgf id (expMeasure r) t := mgf_sub_const c
  rw [h, mgf_id_expMeasure hr ht]

/-- The cumulant-generating function of an exponential law with positive rate. -/
@[simp]
theorem cgf_id_expMeasure (hr : 0 < r) (ht : t < r) :
    cgf id (expMeasure r) t = log (r / (r - t)) := by
  rw [cgf, mgf_id_expMeasure hr ht]

/-- The characteristic function of an exponential law with positive rate. -/
@[simp]
theorem charFun_expMeasure (hr : 0 < r) (t : ℝ) :
    charFun (expMeasure r) t = (r : ℂ) / (r - Complex.I * t) := by
  rw [expMeasure, charFun_gammaMeasure one_pos hr, Complex.ofReal_one,
    Complex.cpow_neg_one, one_sub_div (Complex.ofReal_ne_zero.mpr hr.ne'), inv_div]

/-- The real-valued tail probability of a positive-rate exponential law. -/
@[simp]
lemma measureReal_Ioi_expMeasure (hr : 0 < r) (x : ℝ) :
    (expMeasure r).real (Ioi x) = if 0 ≤ x then exp (-(r * x)) else 1 := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hr x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    ring

/-- The tail probability of a positive-rate exponential law. -/
@[simp]
lemma measure_Ioi_expMeasure (hr : 0 < r) (x : ℝ) :
    (expMeasure r) (Ioi x) = ENNReal.ofReal (if 0 ≤ x then exp (-(r * x)) else 1) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← measureReal_Ioi_expMeasure hr x, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- An exponential law of positive rate has positive survival at every finite point. -/
theorem cdf_expMeasure_lt_one (hr : 0 < r) (x : ℝ) : cdf (expMeasure r) x < 1 := by
  rw [cdf_expMeasure_eq hr]
  split_ifs <;> linarith [Real.exp_pos (-(r * x))]

/-- The memoryless property of a positive-rate exponential law, stated with conditional
probability: after surviving for time `s`, the chance of surviving a further time `t` is the
original tail probability at `t`. -/
theorem memoryless_expMeasure (hr : 0 < r) (hs : 0 ≤ s) :
    cond (expMeasure r) (Ioi s) (Ioi (s + t)) = (expMeasure r) (Ioi t) := by
  rcases le_or_gt 0 t with ht | ht
  · have hst : Ioi s ∩ Ioi (s + t) = Ioi (s + t) := by
      rw [Set.inter_eq_right]
      intro x hx
      exact lt_of_le_of_lt (le_add_of_nonneg_right ht) hx
    rw [cond_apply measurableSet_Ioi, hst, measure_Ioi_expMeasure hr s,
      measure_Ioi_expMeasure hr (s + t), measure_Ioi_expMeasure hr t,
      ite_eq_left hs, ite_eq_left (add_nonneg hs ht), ite_eq_left ht]
    have hexponent : -(-(r * s)) + -(r * (s + t)) = -(r * t) := by ring
    rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_neg, ← Real.exp_add, hexponent]
  · have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hst : Ioi s ∩ Ioi (s + t) = Ioi s := by
      rw [Set.inter_eq_left]
      intro x hx
      exact lt_trans (by linarith) hx
    have hpos : (expMeasure r) (Ioi s) ≠ 0 := by
      rw [measure_Ioi_expMeasure hr s, ite_eq_left hs]
      simpa using exp_pos _
    rw [cond_apply measurableSet_Ioi, hst,
      ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), measure_Ioi_expMeasure hr t,
      ite_eq_right (not_le.mpr ht), ENNReal.ofReal_one]

/-- The excess above a nonnegative threshold, conditional on exceeding that threshold, has
the original exponential law. This is the measure-level form of memorylessness. -/
theorem map_sub_cond_expMeasure (hr : 0 < r) (hs : 0 ≤ s) :
    (cond (expMeasure r) (Ioi s)).map (fun x => x - s) = expMeasure r := by
  let _ := isProbabilityMeasure_expMeasure hr
  have htail : expMeasure r (Ioi s) ≠ 0 := by
    rw [measure_Ioi_expMeasure hr, ite_eq_left hs]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  let _ := cond_isProbabilityMeasure htail
  apply Measure.eq_of_cdf
  ext x
  have hpre : (fun y : ℝ => y - s) ⁻¹' Iic x = Iic (s + x) := by
    ext y
    simp only [mem_preimage, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre]
  by_cases hx : 0 ≤ x
  · have hmemory : (cond (expMeasure r) (Ioi s)).real (Ioi (s + x)) =
        (expMeasure r).real (Ioi x) :=
      congrArg ENNReal.toReal (memoryless_expMeasure (t := x) hr hs)
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, hmemory,
      cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  · have hinter : Ioi s ∩ Iic (s + x) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨hy, hy'⟩
      linarith
    rw [measureReal_def, cond_apply measurableSet_Ioi, hinter]
    simp [cdf_expMeasure_eq hr, hx]

/-- The integral form of memorylessness: integrating a function of the excess over a
nonnegative threshold on the event of exceeding it gives the probability of that event times
the integral of the function under the original exponential law. -/
theorem setLIntegral_Ioi_comp_sub_expMeasure (hs : 0 ≤ s) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi s, g (x - s) ∂expMeasure r = expMeasure r (Ioi s) * ∫⁻ x, g x ∂expMeasure r := by
  -- For a nonpositive rate the law is zero.
  rcases le_or_gt r 0 with hr | hr
  · simp [expMeasure_of_nonpos hr]
  have := isProbabilityMeasure_expMeasure hr
  have htail : expMeasure r (Ioi s) ≠ 0 := by
    rw [measure_Ioi_expMeasure hr, ite_eq_left hs]
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  -- Conditional on `Ioi s`, the excess `x - s` has the law `expMeasure r`.
  have hcond : ∫⁻ x, g x ∂expMeasure r =
      (expMeasure r (Ioi s))⁻¹ * ∫⁻ x in Ioi s, g (x - s) ∂expMeasure r := by
    conv_lhs => rw [← map_sub_cond_expMeasure hr hs]
    rw [(measurableEmbedding_subRight s).lintegral_map, ProbabilityTheory.cond,
      lintegral_smul_measure, smul_eq_mul]
  rw [hcond, ← mul_assoc, ENNReal.mul_inv_cancel htail (measure_ne_top _ _), one_mul]

/-- **Memorylessness as a product of measures.** For a nonnegative threshold `s`, the event
that an exponential variable exceeds `s` by an amount lying in `B` has the probability of
exceeding `s` times the probability of `B`. -/
theorem expMeasure_Ioi_inter_preimage_sub (hs : 0 ≤ s) {B : Set ℝ}
    (hB : MeasurableSet B) :
    expMeasure r (Ioi s ∩ (fun x => x - s) ⁻¹' B) = expMeasure r (Ioi s) * expMeasure r B := by
  have h := setLIntegral_Ioi_comp_sub_expMeasure (r := r) hs (B.indicator 1)
  rw [lintegral_indicator_one hB] at h
  have hpre : MeasurableSet ((fun x => x - s) ⁻¹' B) := measurable_sub_const s hB
  rw [← h, inter_comm, ← Measure.restrict_apply hpre, ← lintegral_indicator_one hpre]
  exact lintegral_congr fun x => (indicator_comp_right (g := 1) (fun x => x - s)).symm

/-- **Exponential tilting of an exponential law.** Reweighting the exponential law of rate `r` by
`exp (-(c * t))` gives the exponential law of rate `r + c` scaled to total mass
`ENNReal.ofReal (r / (r + c))`. The hypothesis `0 < r + c` cannot be dropped: otherwise, for
`0 < r`, the left-hand side has infinite mass while the right-hand side vanishes. A nonpositive `r`
makes both sides zero. -/
theorem withDensity_exp_neg_mul_expMeasure {c : ℝ} (hrc : 0 < r + c) :
    (expMeasure r).withDensity (fun t => ENNReal.ofReal (exp (-(c * t)))) =
      ENNReal.ofReal (r / (r + c)) • expMeasure (r + c) := by
  have hpdf : ∀ a, Measurable (exponentialPDF a) := fun a =>
    (measurable_exponentialPDFReal a).ennreal_ofReal
  rw [expMeasure_eq_withDensity, expMeasure_eq_withDensity,
    ← withDensity_mul _ (hpdf r) (by fun_prop), ← withDensity_smul _ (hpdf (r + c))]
  congr 1
  funext t
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, exponentialPDF_eq]
  split_ifs with ht
  · rw [← ENNReal.ofReal_mul' (exp_pos _).le,
      ← ENNReal.ofReal_mul' (mul_nonneg hrc.le (exp_pos _).le)]
    congr 1
    rw [mul_assoc, ← exp_add, ← mul_assoc, div_mul_cancel₀ _ hrc.ne']
    ring_nf
  · simp

/-- **The minimum of independent exponential laws is exponential.** Mapping the product of
positive-rate exponential laws under the pointwise minimum gives the exponential law whose rate
is the sum of the input rates. -/
theorem map_min_expMeasure (hr : 0 < r) (hs : 0 < s) :
    ((expMeasure r).prod (expMeasure s)).map (fun z => min z.1 z.2) =
      expMeasure (r + s) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (expMeasure s) := isProbabilityMeasure_expMeasure hs
  have _ : IsProbabilityMeasure (expMeasure (r + s)) :=
    isProbabilityMeasure_expMeasure (add_pos hr hs)
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable (by fun_prop) measurableSet_Iic,
    cdf_expMeasure_eq (add_pos hr hs) x]
  have hpreimage : (fun z : ℝ × ℝ => min z.1 z.2) ⁻¹' Iic x =
      (Ioi x ×ˢ Ioi x)ᶜ := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_prod, mem_Ioi, not_and_or, not_lt,
      min_le_iff]
  rw [hpreimage]
  rw [measureReal_compl (measurableSet_Ioi.prod measurableSet_Ioi), probReal_univ,
    measureReal_prod_prod,
    measureReal_Ioi_expMeasure hr x, measureReal_Ioi_expMeasure hs x]
  by_cases hx : 0 ≤ x
  · have hexp : -(r * x) + -(s * x) = -((r + s) * x) := by ring
    rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← exp_add, hexp]
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
    norm_num

/-- The minimum of two independent random variables with exponential laws has an exponential law
whose rate is the sum of their rates. -/
theorem hasLaw_min_expMeasure_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω → ℝ} (hr : 0 < r) (hs : 0 < s)
    (hXY : IndepFun X Y P) (hX : HasLaw X (expMeasure r) P)
    (hY : HasLaw Y (expMeasure s) P) :
    HasLaw (fun ω => min (X ω) (Y ω)) (expMeasure (r + s)) P := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hpair : HasLaw (fun ω => (X ω, Y ω))
      ((expMeasure r).prod (expMeasure s)) P := hXY.hasLaw_prod hX hY
  have hmin := (hasLaw_map ((measurable_fst.min measurable_snd).aemeasurable)).comp hpair
  rw [map_min_expMeasure hr hs] at hmin
  exact hmin.congr (ae_of_all _ fun _ => rfl)

/-- The minimum of `d` independent exponential variables of a common positive rate `r` is
exponential of rate `d * r`. This is the `d`-fold form of
`TauCeti.Probability.hasLaw_min_expMeasure_of_indepFun`, which allows two different rates. -/
theorem hasLaw_min_iid_expMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : ι → Ω → ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (expMeasure r) P) :
    HasLaw (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω)
      (expMeasure ((Fintype.card ι : ℝ) * r)) P := by
  have hd : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.2 ‹Nonempty ι›
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (expMeasure ((Fintype.card ι : ℝ) * r)) :=
    isProbabilityMeasure_expMeasure (mul_pos hd hr)
  have hmin : AEMeasurable (fun ω => Finset.univ.inf' Finset.univ_nonempty fun i => X i ω) P := by
    simp_rw [Finset.inf'_univ_eq_ciInf]
    exact AEMeasurable.iInf fun i => (hlaw i).aemeasurable
  have _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  refine ⟨hmin, ?_⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_min_iid hindep hlaw x, cdf_expMeasure_eq hr x,
    cdf_expMeasure_eq (mul_pos hd hr) x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx, sub_sub_cancel, ← Real.exp_natCast_mul]
    congr 2
    ring
  · rw [ite_eq_right hx, ite_eq_right hx, sub_zero, one_pow, sub_self]

/-- The exponential measure of rate `r` on `ℝ≥0`, obtained by transporting the usual exponential
law on `ℝ` along `Real.toNNReal`.

For `r > 0` this transport loses no information because the exponential law is supported on the
nonnegative half-line. -/
noncomputable def nnrealExpMeasure (r : ℝ) : Measure ℝ≥0 :=
  (expMeasure r).map Real.toNNReal

/-- The exponential measure on `ℝ≥0` is the pushforward of Mathlib's exponential measure along
`Real.toNNReal`. -/
theorem nnrealExpMeasure_def (r : ℝ) :
    nnrealExpMeasure r = (expMeasure r).map Real.toNNReal := (rfl)

/-- The exponential measure of nonpositive rate on `ℝ≥0` is zero. -/
@[simp]
theorem nnrealExpMeasure_of_nonpos {r : ℝ} (hr : r ≤ 0) : nnrealExpMeasure r = 0 := by
  rw [nnrealExpMeasure_def, expMeasure_of_nonpos hr, Measure.map_zero]

/-- At unit rate, `nnrealExpMeasure` is the measure with density `e⁻ˣ` on the nonnegative real
half-line, transported to `ℝ≥0`.  The displayed `if` makes the zero density on negative reals
explicit before the transport. -/
theorem nnrealExpMeasure_one_eq_map_withDensity :
    nnrealExpMeasure 1 =
      (volume.withDensity fun x : ℝ =>
        ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)).map Real.toNNReal := by
  rw [nnrealExpMeasure_def, Probability.expMeasure_eq_withDensity]
  apply congrArg (Measure.map Real.toNNReal)
  apply congrArg volume.withDensity
  funext x
  rw [exponentialPDF_eq]
  by_cases hx : 0 ≤ x <;> simp [hx]

/-- The positive-rate exponential measure on `ℝ≥0` is a probability measure. -/
theorem isProbabilityMeasure_nnrealExpMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (nnrealExpMeasure r) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [nnrealExpMeasure_def]
  infer_instance

/-- The exponential measure on `ℝ≥0` is finite for every rate: it is a probability measure for a
positive rate and the zero measure otherwise. -/
instance isFiniteMeasure_nnrealExpMeasure (r : ℝ) : IsFiniteMeasure (nnrealExpMeasure r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [nnrealExpMeasure_of_nonpos hr]
    infer_instance
  · have := isProbabilityMeasure_nnrealExpMeasure hr
    infer_instance

/-- The mean of the exponential measure of rate `r` on `ℝ≥0` is `r⁻¹`, as an extended nonnegative
integral. This holds for every rate: for `r ≤ 0` the measure is zero and so is
`ENNReal.ofReal r⁻¹`. -/
@[simp]
theorem lintegral_coe_nnrealExpMeasure (r : ℝ) :
    ∫⁻ x, (x : ℝ≥0∞) ∂nnrealExpMeasure r = ENNReal.ofReal r⁻¹ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [nnrealExpMeasure_of_nonpos hr, ENNReal.ofReal_of_nonpos (inv_nonpos.2 hr)]
  have := isProbabilityMeasure_expMeasure hr
  rw [nnrealExpMeasure_def, lintegral_map (by fun_prop) measurable_real_toNNReal,
    ← integral_id_expMeasure hr, ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ x)
      ((memLp_id_expMeasure hr).integrable one_le_two)
      (by filter_upwards [ae_pos_expMeasure r] with x hx using hx.le)]
  simp only [ENNReal.ofReal]

/-- Coercing `nnrealExpMeasure r` back to `ℝ` recovers `expMeasure r`, for every rate `r`
(including nonpositive rates, where both measures are zero). -/
@[simp]
theorem nnrealExpMeasure_map_coe (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ) = expMeasure r := by
  rw [nnrealExpMeasure_def,
    Measure.map_coe_map_toNNReal_of_ae_nonneg ((ae_pos_expMeasure r).mono fun _ hx ↦ hx.le)]

/-- The tail probability of the exponential law of positive rate on `ℝ≥0`, above a real
threshold: it is the tail `measure_Ioi_expMeasure` of the exponential law on `ℝ`. -/
@[simp]
theorem nnrealExpMeasure_setOf_lt {r : ℝ} (hr : 0 < r) (t : ℝ) :
    nnrealExpMeasure r {u | t < (u : ℝ)} =
      ENNReal.ofReal (if 0 ≤ t then exp (-(r * t)) else 1) := by
  rw [← measure_Ioi_expMeasure hr, ← nnrealExpMeasure_map_coe,
    Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi]
  simp only [preimage, mem_Ioi]

/-- The integral of a function under the exponential law on `ℝ≥0`, as an integral against the
exponential density on `(0, ∞)`. This holds for every rate: for a nonpositive rate both sides are
zero. No measurability is needed. -/
theorem lintegral_nnrealExpMeasure_eq_lintegral_Ioi (r : ℝ) (g : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ t, g t ∂nnrealExpMeasure r =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r * t))) * g t.toNNReal := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hcoe : ∫⁻ t, g t ∂nnrealExpMeasure r = ∫⁻ t, g t.toNNReal ∂expMeasure r := by
    rw [← nnrealExpMeasure_map_coe, hemb.lintegral_map]
    simp only [Real.toNNReal_coe]
  rw [hcoe, lintegral_expMeasure_eq_lintegral_Ioi]

/-- The tail probability of the exponential law of positive rate on `ℝ≥0`, above a threshold in
`ℝ≥0`. For a real threshold, see `nnrealExpMeasure_setOf_lt`. -/
@[simp]
theorem nnrealExpMeasure_Ioi {r : ℝ} (hr : 0 < r) (s : ℝ≥0) :
    nnrealExpMeasure r (Ioi s) = ENNReal.ofReal (exp (-(r * s))) := by
  simpa only [NNReal.coe_lt_coe, NNReal.coe_nonneg, ↓reduceIte, Ioi_def] using
    nnrealExpMeasure_setOf_lt hr s

/-- Every singleton of `ℝ≥0` has zero exponential measure, for every rate. -/
instance nullSingletonClass_nnrealExpMeasure (r : ℝ) :
    NullSingletonClass (nnrealExpMeasure r) where
  measure_singleton x := by
    rw [← measure_singleton (μ := expMeasure r) (x : ℝ), ← nnrealExpMeasure_map_coe,
      Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton _)]
    congr 1
    ext y
    simp

/-- **Memorylessness on `ℝ≥0`, in integral form.** Under the exponential law on `ℝ≥0`, the integral
of a function beyond a threshold `s` is the probability of exceeding `s` times the integral of the
function translated by `s`. This holds for every rate: for a nonpositive rate the measure is
zero. -/
theorem setLIntegral_Ioi_nnrealExpMeasure (r : ℝ) (s : ℝ≥0) (g : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ x in Ioi s, g x ∂nnrealExpMeasure r =
      nnrealExpMeasure r (Ioi s) * ∫⁻ x, g (s + x) ∂nnrealExpMeasure r := by
  have hemb : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi (s : ℝ) = Ioi s := by
    ext
    simp
  -- The excess over `s` is a nonnegative real number, so translate back through `Real.toNNReal`.
  have h := setLIntegral_Ioi_comp_sub_expMeasure (r := r) s.coe_nonneg
    fun y ↦ g (s + y.toNNReal)
  rw [← nnrealExpMeasure_map_coe, hemb.restrict_map, hemb.lintegral_map, hemb.lintegral_map,
    hemb.map_apply, hpre] at h
  simp only [Real.toNNReal_coe] at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [← NNReal.coe_sub (mem_Ioi.1 hx).le, Real.toNNReal_coe,
    add_tsub_cancel_of_le (mem_Ioi.1 hx).le]

/-- Coercing `nnrealExpMeasure r` to `ℝ≥0∞` agrees with pushing `expMeasure r` forward by
`ENNReal.ofReal`, for every rate `r`. -/
@[simp]
theorem nnrealExpMeasure_map_coe_ennreal (r : ℝ) :
    (nnrealExpMeasure r).map ((↑) : ℝ≥0 → ℝ≥0∞) = (expMeasure r).map ENNReal.ofReal := by
  rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_ennreal measurable_real_toNNReal]
  have hcomp : (((↑) : ℝ≥0 → ℝ≥0∞) ∘ Real.toNNReal) = ENNReal.ofReal :=
    funext fun x => by rw [Function.comp_apply, ENNReal.ofReal]
  rw [hcomp]

/-- Pushing `expMeasure r` forward to `ℝ≥0∞` via `ENNReal.ofReal` and back via `ENNReal.toReal`
recovers `expMeasure r`, for every rate `r`. -/
@[simp]
theorem expMeasure_map_ofReal_map_toReal (r : ℝ) :
    ((expMeasure r).map ENNReal.ofReal).map ENNReal.toReal = expMeasure r := by
  rw [← nnrealExpMeasure_map_coe_ennreal,
    Measure.map_map ENNReal.measurable_toReal measurable_coe_nnreal_ennreal]
  simpa only [Function.comp_def, ENNReal.coe_toReal] using nnrealExpMeasure_map_coe r

/-- A nonnegative random variable has law `nnrealExpMeasure r` exactly when its real coercion has
law `expMeasure r`. This holds for every rate `r`, including nonpositive rates. -/
theorem hasLaw_nnrealExpMeasure_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} {r : ℝ} :
    HasLaw X (nnrealExpMeasure r) P ↔ HasLaw (fun ω => (X ω : ℝ)) (expMeasure r) P := by
  constructor
  · intro hX
    have h := (hasLaw_map (P := nnrealExpMeasure r) measurable_coe_nnreal_real.aemeasurable).comp hX
    simpa only [nnrealExpMeasure_map_coe, Function.comp_def] using h
  · intro hX
    have h := (hasLaw_map (P := expMeasure r) measurable_real_toNNReal.aemeasurable).comp hX
    simpa only [← nnrealExpMeasure_def, Function.comp_def, Real.toNNReal_coe] using h

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open MeasureTheory TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ}

/-- A real power of an exponential random variable is integrable exactly when its exponent is
greater than `-1`. -/
theorem integrable_rpow_expMeasure_iff (hX : HasLaw X (expMeasure r) P)
    (hr : 0 < r) (q : ℝ) : Integrable (fun ω ↦ X ω ^ q) P ↔ -1 < q := by
  rw [← TauCeti.Probability.integrable_rpow_expMeasure_iff hr q, ← hX.map_eq,
    integrable_map_measure (by fun_prop) hX.aemeasurable]
  simp only [Function.comp_def]

/-- The real-power moment of an exponential random variable, on its exact integrability domain. -/
theorem integral_rpow_expMeasure (hX : HasLaw X (expMeasure r) P)
    (hr : 0 < r) {q : ℝ} (hq : -1 < q) :
    ∫ ω, X ω ^ q ∂P = Real.Gamma (1 + q) / r ^ q := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ q), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_rpow_expMeasure hr hq]

/-- Every natural power of an exponential random variable is integrable, including for a
nonpositive rate, when the totalized exponential measure is zero. -/
theorem integrable_pow_expMeasure (hX : HasLaw X (expMeasure r) P) (n : ℕ) :
    Integrable (fun ω ↦ X ω ^ n) P := by
  exact hX.integrable_fun_comp (TauCeti.Probability.integrable_pow_expMeasure n)

/-- The natural raw moments of an exponential random variable. -/
theorem integral_pow_expMeasure (hX : HasLaw X (expMeasure r) P)
    (hr : 0 < r) (n : ℕ) :
    ∫ ω, X ω ^ n ∂P = (Nat.factorial n : ℝ) / r ^ n := by
  rw [← Function.comp_def (f := fun x : ℝ ↦ x ^ n), hX.integral_comp (by fun_prop),
    TauCeti.Probability.integral_pow_expMeasure hr]

/-- The expectation of an exponential random variable is the reciprocal of its rate. -/
theorem integral_expMeasure (hX : HasLaw X (expMeasure r) P) (hr : 0 < r) :
    ∫ ω, X ω ∂P = r⁻¹ := by
  rw [hX.integral_eq, TauCeti.Probability.integral_id_expMeasure hr]

/-- An exponential random variable has an exponential moment of rate `t` exactly when `t` is
below the distribution's rate parameter. -/
theorem integrable_exp_mul_expMeasure_iff (hX : HasLaw X (expMeasure r) P)
    (hr : 0 < r) (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * X ω)) P ↔ t < r := by
  rw [← TauCeti.Probability.integrable_exp_mul_expMeasure_iff (t := t) hr, ← hX.map_eq,
    integrable_map_measure (by fun_prop) hX.aemeasurable]
  simp only [Function.comp_def]

/-- A measure under which some random variable has the exponential law of nonpositive rate is zero,
because that law is the zero measure. -/
theorem eq_zero_of_expMeasure_of_nonpos (hX : HasLaw X (expMeasure r) P) (hr : r ≤ 0) : P = 0 :=
  (Measure.map_eq_zero_iff hX.aemeasurable).1 (by rw [hX.map_eq, expMeasure_of_nonpos hr])

/-- The moment-generating function of an exponential random variable on its integrability
domain. -/
theorem mgf_expMeasure (hX : HasLaw X (expMeasure r) P) (hr : 0 < r)
    {t : ℝ} (ht : t < r) : mgf X P t = r / (r - t) := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.mgf_id_expMeasure hr ht]

/-- The cumulant-generating function of an exponential random variable on its integrability
domain. -/
theorem cgf_expMeasure (hX : HasLaw X (expMeasure r) P) (hr : 0 < r)
    {t : ℝ} (ht : t < r) : cgf X P t = Real.log (r / (r - t)) := by
  rw [cgf, hX.mgf_expMeasure hr ht]

/-- The variance of an exponential random variable is the reciprocal of the square of its rate. -/
theorem variance_expMeasure (hX : HasLaw X (expMeasure r) P) (hr : 0 < r) :
    variance X P = (r ^ 2)⁻¹ := by
  rw [hX.variance_eq, TauCeti.Probability.variance_id_expMeasure hr]

end ProbabilityTheory.HasLaw
