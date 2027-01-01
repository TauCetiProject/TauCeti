/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
public import TauCeti.Probability.GeneratingFunction

import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Integral.EReal.Measure
import TauCeti.Probability.Moments.Basic
import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Elementary theory of the Bernoulli distribution

This file computes the elementary moments and transforms of the real-valued Bernoulli law
`Ber((1 : ℝ), 0, p)`, together with the probability-generating function of the native ℕ-valued law
`Ber((1 : ℕ), 0, p)`. It uses Mathlib's convention that the value `1` has mass `p` and the value
`0` has mass `1 - p`.

## Main results

* `bernoulliMeasure_eq_smul_add_smul`: the law `Ber(x, y, p)` is affine in its parameter `p`;
* `bernoulliMeasure_symm`: exchanging the two values replaces the parameter `p` with `1 - p`, and
  `map_not_bernoulliMeasure` is the same symmetry for the image by the negation on `Bool`;
* `two_smul_bernoulliMeasure_half`: scaling a fair Bernoulli law `Ber(x, y, 1/2)` by `2` gives
  the counting measure `δ_x + δ_y`;
* `bernoulliMeasure_eq_withDensity`: if a measurable set `s` separates `x` from `y`, the law
  `Ber(x, y, p)` has density `p` on `s` and `1 - p` outside `s` with respect to `δ_x + δ_y`;
* `mutuallySingular_bernoulliMeasure_iff`: if a measurable set separates `x` from `y`, two laws
  `Ber(x, y, p)` and `Ber(x, y, q)` are mutually singular exactly when their parameters are `0` and
  `1`, in either order;
* `bernoulliMeasure_singleton_left_ne_zero` and `bernoulliMeasure_singleton_right_ne_zero`:
  `Ber(x, y, p)` charges `x` when `0 < p` and `y` when `p < 1`;
* `measureReal_bernoulliMeasure_singleton`: the masses of the points under `Ber(x, y, p)` are the
  values of the finitely supported function `single x p + single y (1 - p)`;
* `Bool.bernoulliMeasure_half_singleton`: the fair Boolean Bernoulli law gives each outcome the mass
  `1 / 2`;
* `bernoulliMeasure_half_singleton_mul_singleton`: for `x ≠ y`, the masses of `x` and `y` under the
  fair law on them have product `1 / 4`;
* `covariance_bernoulliMeasure`: on a space with measurable singletons, the covariance of any real
  functions `f` and `g` under `Ber(x, y, p)` is `p (1 - p) (f x - f y) (g x - g y)`;
* `variance_bernoulliMeasure`: on a space with measurable singletons, the variance of any real
  function `f` under `Ber(x, y, p)` is `p (1 - p) (f x - f y)²`;
* `lintegral_bernoulliMeasure`: on a space with measurable singletons, the lower integral of any
  function `f` against `Ber(x, y, p)` is `p f x + (1 - p) f y`, and
  `lintegral_bernoulliMeasure_eq_ofReal` writes the weights as `ENNReal.ofReal p` and
  `ENNReal.ofReal (1 - p)`;
* `erealIntegral_bernoulliMeasure`: the same formula for the extended integral of a function with
  values in `[-∞, ∞]`;
* `integral_id_bernoulliMeasure` and `variance_id_bernoulliMeasure` give the mean and variance;
* `integral_abs_sub_pow_succ_bernoulliMeasure` and `integral_sub_pow_succ_bernoulliMeasure` give
  the absolute central moments and the central moments of every positive order;
* `lintegral_coe_bernoulliMeasure` gives the mean of a two-point law on `ℝ≥0` as an extended
  nonnegative integral;
* `integral_of_hasLaw_bernoulliMeasure` and `variance_of_hasLaw_bernoulliMeasure` give the
  corresponding random-variable statements;
* `hasLaw_natCast_bernoulliMeasure` and `hasLaw_cast_eval_bernoulliMeasure` relate native
  Bernoulli variables to their real casts;
* `measureReal_bernoulliMeasure_sigmoid_singleton`: the Boolean Bernoulli law with success
  probability `sigmoid x` gives `b` the mass `sigmoid (±x)`, with sign `+` when `b` is true;
* `measureReal_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true`: two distinct coordinates under a
  product of Boolean Bernoulli laws are both true with the product of their probabilities;
* `measureReal_infinitePi_bernoulliMeasure_eval_eq_true`: under the product
  of Boolean Bernoulli laws with success probabilities `q`, indexed by any type, the coordinate at
  `i` is `true` with probability `q i`;
* `measureReal_pi_bernoulliMeasure_eval_eq_true`, `measureReal_pi_bernoulliMeasure_singleton`,
  `measureReal_pi_bernoulliMeasure_singleton_eq_pow`,
  `map_pi_bernoulliMeasure`, `integrable_pi_bernoulliMeasure`,
  `continuous_integral_pi_bernoulliMeasure`, `integrable_integral_pi_bernoulliMeasure`, and
  `iIndepFun_pi_bernoulliMeasure_indicator_eval` give the coordinate marginals, the point masses,
  coordinatewise pushforwards, integrability of every observable, parameter continuity and
  integrability of expectations, and the independence of the coordinate indicators under a product
  of Bernoulli laws;
* `eq_pi_bernoulliMeasure_of_ae_forall_ne_eq`: a law on `α → Bool` concentrated on an edge of
  the cube is the product of its marginals;
* `pgf_bernoulliMeasure` computes the probability-generating function on the native carrier;
* `integrableExpSet_bernoulliMeasure` identifies the exact exponential-integrability domain;
* `mgf_id_bernoulliMeasure` and `cgf_id_bernoulliMeasure` compute the moment- and
  cumulant-generating functions;
* `charFun_bernoulliMeasure` computes the characteristic function, and
  `norm_one_sub_charFun_bernoulliMeasure_le` bounds its distance to `1`.
* `ProbabilityTheory.HasLaw.pgf_bernoulliMeasure` computes the probability-generating function
  of a natural-valued Bernoulli random variable;
* `ProbabilityTheory.HasLaw.integral_mul_comp_eq_of_bernoulliMeasure`: a natural-valued Bernoulli
  random variable `W` satisfies `E[W f(W)] = p f(1)`;
* `ProbabilityTheory.HasLaw.integrableExpSet_bernoulliMeasure` gives the exact exponential domain
  of a real-valued two-point random variable;
* `ProbabilityTheory.HasLaw.mgf_bernoulliMeasure` and
  `ProbabilityTheory.HasLaw.cgf_bernoulliMeasure` compute the real exponential transforms;
* `ProbabilityTheory.HasLaw.integral_comp_bernoulliMeasure`,
  `ProbabilityTheory.HasLaw.variance_comp_bernoulliMeasure` and
  `ProbabilityTheory.HasLaw.memLp_comp_bernoulliMeasure` give the mean, the variance and the
  integrability at every exponent of a function of a two-point random variable. The central
  moments are special cases.

## References

* N. L. Johnson, A. W. Kemp, S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley,
  2005, Chapter 3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace TauCeti

namespace Probability

/-- A Bernoulli law with a nonzero success value and positive success probability has mass
strictly less than one at zero. -/
theorem bernoulliMeasure_singleton_zero_lt_one {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Zero α] {a : α} {p : unitInterval}
    (ha : a ≠ 0) (hp : 0 < (p : ℝ)) : bernoulliMeasure a 0 p {0} < 1 := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0)
    (by simpa using ha) rfl]
  exact_mod_cast sub_lt_self (1 : ℝ) hp

/-- The Bernoulli law is affine in its parameter: for weights `s + t = 1`, the law with
parameter `s p + t q` is the mixture `s • Ber(x, y, p) + t • Ber(x, y, q)`. -/
theorem bernoulliMeasure_eq_smul_add_smul {α : Type*} [MeasurableSpace α] (x y : α)
    {p q r : I} {s t : NNReal} (hst : s + t = 1) (hr : (r : ℝ) = s * p + t * q) :
    bernoulliMeasure x y r = s • bernoulliMeasure x y p + t • bernoulliMeasure x y q := by
  have hst' : (s : ℝ) + t = 1 := by exact_mod_cast hst
  have h₁ : unitInterval.toNNReal r = s * unitInterval.toNNReal p + t * unitInterval.toNNReal q :=
    by ext; simp [hr]
  have h₂ : unitInterval.toNNReal (σ r) =
      s * unitInterval.toNNReal (σ p) + t * unitInterval.toNNReal (σ q) := by
    ext
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, hr, NNReal.coe_add,
      NNReal.coe_mul]
    linear_combination -hst'
  simp only [bernoulliMeasure_def, h₁, h₂, add_smul, mul_smul, smul_add]
  abel

/-- Exchanging the two values of a Bernoulli law replaces the parameter `p` with `1 - p`. -/
@[simp]
theorem bernoulliMeasure_symm {α : Type*} [MeasurableSpace α] (x y : α) (p : I) :
    Ber(x, y, σ p) = Ber(y, x, p) := by
  rw [bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

/-- The image by the negation of the Boolean Bernoulli law of parameter `p` is the one of parameter
`1 - p`. -/
theorem map_not_bernoulliMeasure (p : I) :
    Ber(true, false, p).map not = Ber(true, false, σ p) := by
  rw [map_bernoulliMeasure, Bool.not_true, Bool.not_false, bernoulliMeasure_symm]

/-- Scaling a fair Bernoulli law `Ber(x, y, 1/2)` by `2` gives the counting measure
`δ_x + δ_y`. -/
theorem two_smul_bernoulliMeasure_half {α : Type*} [MeasurableSpace α] (x y : α) :
    (2 : ℝ≥0∞) • Ber(x, y, unitInterval.half) = Measure.dirac x + Measure.dirac y := by
  simp only [bernoulliMeasure_def, unitInterval.symm_half, unitInterval.toNNReal_half,
    ENNReal.smul_def, smul_add, smul_smul]
  rw [show (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]]
  simp

/-- If a measurable set `s` contains `x` but not `y`, then `Ber(x, y, p)` has density `p` on `s` and
`1 - p` outside `s` with respect to `δ_x + δ_y`. -/
theorem bernoulliMeasure_eq_withDensity {α : Type*} [MeasurableSpace α] {x y : α} {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) (p : I) :
    Ber(x, y, p) = (Measure.dirac x + Measure.dirac y).withDensity
      (fun z ↦ if z ∈ s then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) := by
  have hm : Measurable (fun z ↦ if z ∈ s then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) :=
    Measurable.ite hs measurable_const measurable_const
  have hp : ENNReal.ofReal p = unitInterval.toNNReal p := by
    rw [← unitInterval.coe_toNNReal, ENNReal.ofReal_coe_nnreal]
  rw [withDensity_add_measure, dirac_withDensity' hm, dirac_withDensity' hm, bernoulliMeasure_def]
  simp only [hx, hy, ite_true, ite_false, ENNReal.smul_def, unitInterval.coe_toNNReal_symm, hp]

/-- When a measurable set contains `x` but not `y`, the Bernoulli laws `Ber(x, y, p)` and
`Ber(x, y, q)` are mutually singular exactly when one of them is `δ_x` and the other is `δ_y`. -/
theorem mutuallySingular_bernoulliMeasure_iff {α : Type*} [MeasurableSpace α] {x y : α} {s : Set α}
    (hs : MeasurableSet s) (hx : x ∈ s) (hy : y ∉ s) {p q : I} :
    Ber(x, y, p) ⟂ₘ Ber(x, y, q) ↔ p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 := by
  have h0 (r : I) : unitInterval.toNNReal r = 0 ↔ r = 0 := by
    rw [← unitInterval.toNNReal_zero, unitInterval.toNNReal_inj]
  constructor
  · rintro ⟨t, ht, hp, hq⟩
    by_cases hxt : x ∈ t <;> by_cases hyt : y ∈ t <;>
      simp [ht, hxt, hyt, h0] at hp hq <;> simp [hp, hq]
  · have h : Measure.dirac y ⟂ₘ Measure.dirac x :=
      ⟨s, hs, by simp [Measure.dirac_apply' y hs, hy],
        by simp [Measure.dirac_apply' x hs.compl, hx]⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using h
    · simpa using h.symm

/-- The Bernoulli law `Ber(x, y, p)` gives positive mass to `x` when `0 < p`. -/
theorem bernoulliMeasure_singleton_left_ne_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x y : α} {p : I} (hp : 0 < (p : ℝ)) :
    Ber(x, y, p) {x} ≠ 0 := by
  by_cases h : x = y
  · simp [h]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton x) rfl
      (by simpa [eq_comm] using h)]
    simpa [← NNReal.coe_eq_zero] using hp.ne'

/-- The Bernoulli law `Ber(x, y, p)` gives positive mass to `y` when `p < 1`. -/
theorem bernoulliMeasure_singleton_right_ne_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x y : α} {p : I} (hp : (p : ℝ) < 1) :
    Ber(x, y, p) {y} ≠ 0 := by
  by_cases h : y = x
  · simp [h]
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton y)
      (by simpa [eq_comm] using h) rfl]
    simpa [← NNReal.coe_eq_zero, sub_eq_zero] using hp.ne'

/-- The point masses of the Bernoulli law `Ber(x, y, p)`, as a finitely supported function: `p` at
`x` plus `1 - p` at `y`. The points `x` and `y` may be equal. -/
theorem measureReal_bernoulliMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x y : α) (p : I) (z : α) :
    Ber(x, y, p).real {z} = (Finsupp.single x (p : ℝ) + Finsupp.single y (1 - p : ℝ)) z := by
  classical
  rw [bernoulliMeasure_real_apply p (measurableSet_singleton z), add_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [Set.mem_singleton_iff, eq_comm (b := z)]
  split_ifs <;> simp

/-- The fair Boolean Bernoulli law gives each outcome the mass `1 / 2`. -/
@[simp]
theorem _root_.Bool.bernoulliMeasure_half_singleton (b : Bool) :
    bernoulliMeasure true false unitInterval.half {b} = 2⁻¹ := by
  cases b <;> simp

/-- For `x ≠ y`, the masses of `x` and `y` under the fair law `Ber(x, y, 1/2)` have product
`1 / 4`. -/
theorem bernoulliMeasure_half_singleton_mul_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x y : α} (h : x ≠ y) :
    bernoulliMeasure x y unitInterval.half {x} * bernoulliMeasure x y unitInterval.half {y} =
      4⁻¹ := by
  rw [bernoulliMeasure_apply_singleton_left _ h, bernoulliMeasure_apply_singleton_right _ h,
    unitInterval.symm_half, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  norm_num

/-- The probability-generating function of a Bernoulli distribution. -/
@[simp]
theorem pgf_bernoulliMeasure (p : unitInterval) (t : ℝ) :
    pgf id Ber((1 : ℕ), 0, p) t = 1 - (p : ℝ) + (p : ℝ) * t := by
  rw [pgf_def, integral_bernoulliMeasure]
  simp only [id_eq, pow_one, smul_eq_mul, pow_zero, mul_one]
  ring

/-- The real cast of a native Bernoulli variable has the corresponding real Bernoulli law. -/
theorem hasLaw_natCast_bernoulliMeasure (p : unitInterval) :
    HasLaw (Nat.cast : ℕ → ℝ) Ber((1 : ℝ), 0, p) Ber((1 : ℕ), 0, p) :=
  ⟨Measurable.of_discrete.aemeasurable, by simp [map_bernoulliMeasure]⟩

/-- A real-cast coordinate under a product of native Bernoulli laws has the corresponding real
Bernoulli law. -/
theorem hasLaw_cast_eval_bernoulliMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (i : ι) :
    HasLaw (fun x : ι → ℕ ↦ (x i : ℝ)) Ber((1 : ℝ), 0, p i)
      (Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)) := by
  simpa [Function.comp_def] using
    (hasLaw_natCast_bernoulliMeasure (p i)).comp
      (measurePreserving_eval (fun i : ι ↦ Ber((1 : ℕ), 0, p i)) i).hasLaw

/-- Under independent Boolean Bernoulli trials with success probabilities `q`, the
coordinate at `a` is `true` with probability `q a`. -/
@[simp]
theorem measureReal_pi_bernoulliMeasure_eval_eq_true {α : Type*} [Fintype α]
    (q : α → unitInterval) (a : α) :
    (Measure.pi fun a ↦ bernoulliMeasure true false (q a)).real {x | x a = true} = q a := by
  have h : {x : α → Bool | x a = true} = (fun x ↦ x a) ⁻¹' ({true} : Set Bool) := by
    ext x
    simp
  rw [h, measureReal_def,
    ← Measure.map_apply (measurable_pi_apply a) (measurableSet_singleton _),
    (measurePreserving_eval (fun a ↦ bernoulliMeasure true false (q a)) a).map_eq,
    ← measureReal_def]
  simp

/-- Under the product, over any index type `ι`, of Boolean Bernoulli laws with success
probabilities `q`, the coordinate at `i` is `true` with probability `q i`. In particular
`Bern(s)^{⊗ι}` has density `s`. -/
@[simp]
theorem measureReal_infinitePi_bernoulliMeasure_eval_eq_true {ι : Type*}
    (q : ι → unitInterval) (i : ι) :
    (Measure.infinitePi fun i ↦ Ber(true, false, q i)).real {ε | ε i = true} = q i := by
  rw [← Set.preimage_ofPred_eq (p := (· = true)) (f := fun ε : ι → Bool ↦ ε i),
    (measurePreserving_eval_infinitePi _ i).measureReal_preimage
      (MeasurableSet.of_discrete).nullMeasurableSet]
  simp

/-- Under independent Boolean Bernoulli trials with success probabilities `q`, two distinct
coordinates `a` and `b` are both `true` with probability `q a * q b`. -/
theorem measureReal_pi_bernoulliMeasure_eval_eq_true_and_eval_eq_true {α : Type*} [Fintype α]
    (q : α → unitInterval) {a b : α} (hab : a ≠ b) :
    (Measure.pi fun a ↦ bernoulliMeasure true false (q a)).real {x | x a = true ∧ x b = true} =
      q a * q b := by
  have h := (iIndepFun_pi (μ := fun a ↦ bernoulliMeasure true false (q a)) (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id).indepFun hab
  have h' := congrArg ENNReal.toReal (indepFun_iff_measure_inter_preimage_eq_mul.1 h {true} {true}
    (measurableSet_singleton _) (measurableSet_singleton _))
  rw [ENNReal.toReal_mul] at h'
  simpa only [← measureReal_def, id_eq, Set.preimage, Set.mem_singleton_iff, ← Set.ofPred_and,
    measureReal_pi_bernoulliMeasure_eval_eq_true] using h'

/-- Under independent Boolean Bernoulli trials with success probabilities `q`, the outcome `x`
has probability `∏ a, (q a or 1 - q a)`, according as `x a` is true or false. -/
@[simp]
theorem measureReal_pi_bernoulliMeasure_singleton {α : Type*} [Fintype α]
    (q : α → unitInterval) (x : α → Bool) :
    (Measure.pi fun a ↦ bernoulliMeasure true false (q a)).real {x} =
      ∏ a, if x a then (q a : ℝ) else 1 - q a := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [← measureReal_def]
  cases x a <;> simp

/-- Under independent identically distributed Boolean Bernoulli trials with success probability
`p`, the outcome `x` has probability `p ^ k * (1 - p) ^ (card α - k)`, where `k` is the number
of `true` coordinates. -/
theorem measureReal_pi_bernoulliMeasure_singleton_eq_pow {α : Type*} [Fintype α]
    (p : unitInterval) (x : α → Bool) :
    (Measure.pi fun _ : α ↦ bernoulliMeasure true false p).real {x} =
      (p : ℝ) ^ Finset.card (Finset.univ.filter fun a ↦ x a = true) *
        (1 - p) ^ (Fintype.card α - Finset.card (Finset.univ.filter fun a ↦ x a = true)) := by
  rw [measureReal_pi_bernoulliMeasure_singleton, Finset.prod_ite, Finset.prod_const,
    Finset.prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a ↦ x a = true)
  rw [Finset.card_univ] at h
  rw [← h, Nat.add_sub_cancel_left]

/-- Pushing a product of Bernoulli laws forward coordinatewise by measurable maps `f i`
gives the product of the mapped Bernoulli laws. -/
theorem map_pi_bernoulliMeasure {ι : Type*} {α β : ι → Type*} [Fintype ι]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (a b : ∀ i, α i) (q : ι → unitInterval) {f : ∀ i, α i → β i} (hf : ∀ i, Measurable (f i)) :
    (Measure.pi fun i ↦ Ber(a i, b i, q i)).map (fun x i ↦ f i (x i)) =
      Measure.pi fun i ↦ Ber(f i (a i), f i (b i), q i) :=
  (measurePreserving_pi _ _ (f := f) fun i ↦
    ⟨hf i, map_bernoulliMeasure' (a i) (b i) (hf i) (q i)⟩).map_eq

/-- Every function on a finite product of Bernoulli laws on spaces with measurable singletons is
integrable. -/
theorem integrable_pi_bernoulliMeasure {ι : Type*} [Fintype ι] {X : ι → Type*} {E : Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [NormedAddCommGroup E] (a b : ∀ i, X i) (p : ι → I) (f : (∀ i, X i) → E) :
    Integrable f (Measure.pi fun i ↦ Ber(a i, b i, p i)) := by
  set μ := Measure.pi fun i ↦ Ber(a i, b i, p i)
  set S : Set (∀ i, X i) := Set.univ.pi fun i ↦ ({a i, b i} : Set (X i))
  have hSfin : S.Finite := Set.Finite.pi fun i ↦ (Set.finite_singleton (b i)).insert (a i)
  have hSc : μ Sᶜ = 0 := by
    have hSm : MeasurableSet S := MeasurableSet.univ_pi fun i ↦
      (measurableSet_singleton (b i)).insert (a i)
    have hS1 : μ S = 1 := by
      rw [Measure.pi_pi]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      exact bernoulliMeasure_apply_of_mem_of_mem (p i)
        ((measurableSet_singleton (b i)).insert (a i)) (Or.inl rfl) (Or.inr rfl)
    exact (prob_compl_eq_zero_iff hSm).2 hS1
  rw [← integrableOn_univ]
  exact (IntegrableOn.of_finite hSfin).congr_set_ae (ae_eq_univ.2 hSc).symm

/-- If `f · x : unitInterval → E` is continuous for every `{a, b}`-valued sample `x : ι → α`,
then the product-Bernoulli expectation `p ↦ ∫ x, f p x ∂(Measure.pi fun _ ↦ Ber(a, b, p))` is
continuous on `unitInterval`. -/
theorem continuous_integral_pi_bernoulliMeasure {ι α E : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : α}
    {f : unitInterval → (ι → α) → E}
    (hf : ∀ x, (∀ i, x i = a ∨ x i = b) → Continuous fun p ↦ f p x) :
    Continuous fun p : unitInterval ↦
      ∫ x, f p x ∂(Measure.pi fun _ : ι ↦ Ber(a, b, p)) := by
  by_cases hE : CompleteSpace E; swap
  · simpa [integral_of_not_completeSpace hE] using continuous_const
  classical
  let φ : (ι → Bool) → (ι → α) := fun x i ↦ if x i then a else b
  have hφ : Measurable φ := measurable_of_countable _
  have heq (p : unitInterval) :
      ∫ y, f p y ∂(Measure.pi fun _ : ι ↦ Ber(a, b, p)) =
        ∑ x : ι → Bool,
          ((p : ℝ) ^ Finset.card (Finset.univ.filter fun i ↦ x i = true) *
            (1 - p) ^ (Fintype.card ι - Finset.card (Finset.univ.filter fun i ↦ x i = true))) •
            f p (φ x) := by
    have hmap : Measure.pi (fun _ : ι ↦ Ber(a, b, p)) =
        ∑ x : ι → Bool,
          (Measure.pi fun _ : ι ↦ Ber(true, false, p)) {x} • Measure.dirac (φ x) := by
      have h1 : (Measure.pi fun _ : ι ↦ Ber(true, false, p)).map φ =
          Measure.pi fun _ : ι ↦ Ber(a, b, p) := by
        simpa [φ] using map_pi_bernoulliMeasure (fun _ ↦ true) (fun _ ↦ false) (fun _ ↦ p)
          (f := fun _ c ↦ if c then a else b) fun _ ↦ measurable_of_countable _
      calc
        Measure.pi (fun _ : ι ↦ Ber(a, b, p))
            = (Measure.pi fun _ : ι ↦ Ber(true, false, p)).map φ := h1.symm
        _ = (Measure.sum fun x : ι → Bool ↦
              (Measure.pi fun _ : ι ↦ Ber(true, false, p)) {x} • Measure.dirac x).map φ := by
          rw [Measure.sum_smul_dirac]
        _ = ∑ x : ι → Bool,
              (Measure.pi fun _ : ι ↦ Ber(true, false, p)) {x} • Measure.dirac (φ x) := by
          rw [Measure.map_sum hφ.aemeasurable, Measure.sum_fintype]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Measure.map_smul, Measure.map_dirac' hφ]
          exact hφ.aemeasurable
    rw [hmap, integral_finsetSum_measure fun x _ ↦
      (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ← measureReal_def,
      measureReal_pi_bernoulliMeasure_singleton_eq_pow]
  simp_rw [heq]
  refine continuous_finsetSum _ fun x _ ↦ Continuous.smul (by fun_prop) (hf (φ x) fun i ↦ ?_)
  cases h : x i <;> simp [φ, h]

/-- If `f · x : unitInterval → E` is continuous for every `{a, b}`-valued sample `x : ι → α`,
then the product-Bernoulli expectation `p ↦ ∫ x, f p x ∂(Measure.pi fun _ ↦ Ber(a, b, p))` is
integrable against every finite measure on `unitInterval`. -/
theorem integrable_integral_pi_bernoulliMeasure {ι α E : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : α}
    {f : unitInterval → (ι → α) → E}
    (hf : ∀ x, (∀ i, x i = a ∨ x i = b) → Continuous fun p ↦ f p x)
    (π : Measure unitInterval) [IsFiniteMeasure π] :
    Integrable (fun p : unitInterval ↦
      ∫ x, f p x ∂(Measure.pi fun _ : ι ↦ Ber(a, b, p))) π :=
  (continuous_integral_pi_bernoulliMeasure hf).integrable_of_compactSpace

/-- A probability measure on `α → Bool` concentrated on an edge of the cube, the set of `x` that
agree with `y` at every coordinate other than `b`, is the product of its one-dimensional
marginals: independent Boolean Bernoulli trials, coordinate `a` being true with probability
`μ {x | x a = true}`. -/
theorem eq_pi_bernoulliMeasure_of_ae_forall_ne_eq {α : Type*} [Fintype α]
    {μ : Measure (α → Bool)} [IsProbabilityMeasure μ] {y : α → Bool} {b : α}
    (hμ : ∀ᵐ x ∂μ, ∀ a, a ≠ b → x a = y a) :
    μ = Measure.pi fun a ↦ bernoulliMeasure true false
      ⟨μ.real {x | x a = true}, measureReal_nonneg, measureReal_le_one⟩ := by
  classical
  set E : Set (α → Bool) := {x | ∀ a, a ≠ b → x a = y a}
  have hnull (s : Set (α → Bool)) (hs : ∀ x ∈ s, x ∉ E) : μ s = 0 :=
    measure_mono_null (fun x hx ↦ hs x hx) (ae_iff.1 hμ)
  -- Each factor of the product is a one-dimensional marginal mass.
  have hmarg (a : α) (z : Bool) :
      (if z then μ.real {x | x a = true} else 1 - μ.real {x | x a = true}) =
        μ.real {x | x a = z} := by
    cases z
    · have hc : {x : α → Bool | x a = false} = {x | x a = true}ᶜ := by
        ext x
        simp
      rw [hc, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
      simp
    · simp
  -- Off `b`, each coordinate is almost surely that of `y`.
  have hcoord (a : α) (ha : a ≠ b) (z : Bool) :
      μ.real {x | x a = z} = if z = y a then 1 else 0 := by
    split_ifs with hz
    · rw [← probReal_univ (μ := μ)]
      exact measureReal_congr (ae_eq_set.2
        ⟨by simp, hnull _ fun x hx hxE ↦ hx.2 (hz ▸ hxE a ha)⟩)
    · exact (measureReal_eq_zero_iff (measure_ne_top _ _)).2
        (hnull _ fun x hx hxE ↦ hz (hx ▸ hxE a ha))
  refine Measure.ext_of_measureReal_singleton fun x ↦ ?_
  rw [measureReal_pi_bernoulliMeasure_singleton]
  refine Eq.trans ?_ (Finset.prod_congr rfl fun a _ ↦ hmarg a (x a)).symm
  by_cases hx : x ∈ E
  · -- On the edge, the product is the marginal mass at `b`, which is the mass of `x`.
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b), Finset.prod_eq_one, mul_one]
    · refine measureReal_congr (ae_eq_set.2 ⟨?_, hnull _ fun w hw hwE ↦ ?_⟩)
      · rw [Set.sdiff_eq_empty.2 (Set.singleton_subset_iff.2 rfl), measure_empty]
      refine hw.2 (funext fun a ↦ ?_)
      by_cases ha : a = b
      · exact ha ▸ hw.1
      · exact (hwE a ha).trans (hx a ha).symm
    · intro a ha
      simp [hcoord a (Finset.ne_of_mem_erase ha), hx a (Finset.ne_of_mem_erase ha)]
  · -- Off the edge, some factor vanishes, and so does the mass of `x`.
    obtain ⟨a, hab, hxa⟩ : ∃ a, a ≠ b ∧ x a ≠ y a := by simpa [E] using hx
    rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).2
      (hnull _ fun w hw ↦ (Set.mem_singleton_iff.1 hw) ▸ hx)]
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hcoord a hab, hxa])).symm

/-- The Boolean Bernoulli law that is `true` with probability `sigmoid x` gives `b` the mass
`sigmoid (±x)`, with sign `+` when `b` is true. -/
theorem measureReal_bernoulliMeasure_sigmoid_singleton (x : ℝ) (b : Bool) :
    (bernoulliMeasure true false (unitInterval.sigmoid x)).real {b} =
      Real.sigmoid (if b then x else -x) := by
  cases b <;> simp [unitInterval.sigmoid, Real.sigmoid_neg]

/-- Under independent Boolean Bernoulli trials, the real indicators of the events that the
individual coordinates are `true` are independent. -/
theorem iIndepFun_pi_bernoulliMeasure_indicator_eval {α : Type*} [Fintype α]
    (q : α → unitInterval) :
    iIndepFun (fun a ↦ {x : α → Bool | x a = true}.indicator (1 : (α → Bool) → ℝ))
      (Measure.pi fun a ↦ bernoulliMeasure true false (q a)) := by
  have h (a : α) : {x : α → Bool | x a = true} = (fun x ↦ x a) ⁻¹' ({true} : Set Bool) := by
    ext x
    simp
  simp only [h]
  exact iIndepFun_pi (μ := fun a ↦ bernoulliMeasure true false (q a))
    (X := fun _ ↦ ({true} : Set Bool).indicator (1 : Bool → ℝ))
    (fun _ ↦ (measurable_const.indicator (measurableSet_singleton _)).aemeasurable)

/-- The mean of the real-valued Bernoulli law with success probability `p` is `p`. -/
@[simp]
theorem integral_id_bernoulliMeasure (p : I) :
    ∫ x, x ∂Ber((1 : ℝ), 0, p) = (p : ℝ) := by
  rw [integral_bernoulliMeasure]
  simp

/-- On a space with measurable singletons, the lower integral of any function `f` against the
two-point law `Ber(x, y, p)` is `p f x + (1 - p) f y`. -/
theorem lintegral_bernoulliMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (p : I) (f : α → ENNReal) :
    ∫⁻ z, f z ∂Ber(x, y, p) =
      unitInterval.toNNReal p • f x + unitInterval.toNNReal (σ p) • f y := by
  simp only [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac]

/-- The lower integral of `f` against the two-point law `Ber(x, y, p)`, with the weights
`ENNReal.ofReal p` and `ENNReal.ofReal (1 - p)`. -/
theorem lintegral_bernoulliMeasure_eq_ofReal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x y : α) (p : I) (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂Ber(x, y, p) = ENNReal.ofReal p * f x + ENNReal.ofReal (1 - p) * f y := by
  rw [lintegral_bernoulliMeasure, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul,
    unitInterval.coe_toNNReal_symm, ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

/-- On a space with measurable singletons, the extended integral of any function `f` with values in
`[-∞, ∞]` against the two-point law `Ber(x, y, p)` is `p f x + (1 - p) f y`. The function may take
the values `⊤` and `⊥`. -/
theorem erealIntegral_bernoulliMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (p : I) (f : α → EReal) :
    erealIntegral Ber(x, y, p) f = ((p : ℝ) : EReal) * f x + ((1 - p : ℝ) : EReal) * f y := by
  rw [bernoulliMeasure_def, erealIntegral_add_measure, erealIntegral_smul_nnreal_measure,
    erealIntegral_smul_nnreal_measure, erealIntegral_dirac, erealIntegral_dirac]
  simp [EReal.coe_nnreal_eq_coe_real]

/-- The mean of the two-point law `Ber(x, y, p)` on `ℝ≥0`, as an extended nonnegative integral, is
`p x + (1 - p) y`. -/
theorem lintegral_coe_bernoulliMeasure (x y : NNReal) (p : I) :
    ∫⁻ t, (t : ENNReal) ∂Ber(x, y, p) = ENNReal.ofReal (p * x + (1 - p) * y) := by
  rw [lintegral_bernoulliMeasure, ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  norm_cast
  rw [← ENNReal.ofReal_coe_nnreal]
  simp

/-- On a space with measurable singletons, the covariance of any real functions `f` and `g` under
the two-point law `Ber(x, y, p)` is `p (1 - p) (f x - f y) (g x - g y)`. -/
theorem covariance_bernoulliMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (p : I) (f g : α → ℝ) :
    cov[f, g; Ber(x, y, p)] = p * (1 - p) * ((f x - f y) * (g x - g y)) := by
  simp only [covariance, integral_bernoulliMeasure, smul_eq_mul]
  ring

/-- On a space with measurable singletons, the variance of any real function `f` under the
two-point law `Ber(x, y, p)` is `p (1 - p) (f x - f y)²`. -/
theorem variance_bernoulliMeasure {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x y : α) (p : I) (f : α → ℝ) :
    Var[f; Ber(x, y, p)] = p * (1 - p) * (f x - f y) ^ 2 := by
  rw [← covariance_self (integrable_bernoulliMeasure x y p f).aemeasurable,
    covariance_bernoulliMeasure]
  ring

/-- The variance of the real-valued Bernoulli law with success probability `p` is `p(1-p)`. -/
@[simp]
theorem variance_id_bernoulliMeasure (p : I) :
    Var[id; Ber((1 : ℝ), 0, p)] = (p : ℝ) * (1 - p) := by
  simp [variance_bernoulliMeasure]

/-- The absolute central moment of order `k + 1` of the real-valued Bernoulli law with success
probability `p` is `p (1 - p) ((1 - p) ^ k + p ^ k)`. -/
@[simp]
theorem integral_abs_sub_pow_succ_bernoulliMeasure (p : I) (k : ℕ) :
    ∫ x, |x - (p : ℝ)| ^ (k + 1) ∂Ber((1 : ℝ), 0, p) =
      p * (1 - p) * ((1 - p : ℝ) ^ k + (p : ℝ) ^ k) := by
  rw [integral_bernoulliMeasure, zero_sub, abs_neg, abs_of_nonneg (unitInterval.nonneg p),
    abs_of_nonneg (unitInterval.one_sub_nonneg p), smul_eq_mul, smul_eq_mul]
  ring

/-- The central moment of order `k + 1` of the real-valued Bernoulli law with success probability
`p` is `p (1 - p) ((1 - p) ^ k - (-p) ^ k)`. -/
@[simp]
theorem integral_sub_pow_succ_bernoulliMeasure (p : I) (k : ℕ) :
    ∫ x, (x - (p : ℝ)) ^ (k + 1) ∂Ber((1 : ℝ), 0, p) =
      p * (1 - p) * ((1 - p : ℝ) ^ k - (-p : ℝ) ^ k) := by
  rw [integral_bernoulliMeasure, zero_sub, smul_eq_mul, smul_eq_mul]
  ring

/-- A real-valued Bernoulli random variable with success probability `p` has mean `p`. -/
-- This cannot be a simp lemma because `p` does not occur on the left-hand side.
theorem integral_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : I} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) : P[X] = (p : ℝ) := by
  rw [hX.integral_eq, integral_id_bernoulliMeasure]

/-- A real-valued Bernoulli random variable with success probability `p` has variance `p(1-p)`. -/
-- This cannot be a simp lemma because `p` does not occur on the left-hand side.
theorem variance_of_hasLaw_bernoulliMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : I} (hX : HasLaw X Ber((1 : ℝ), 0, p) P) :
    Var[X; P] = (p : ℝ) * (1 - p) := by
  rw [hX.variance_eq, variance_id_bernoulliMeasure]

/-- Every real observable of a Bernoulli law has full exponential-integrability domain. -/
@[simp]
theorem integrableExpSet_bernoulliMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (X : α → ℝ) (a b : α) (p : I) :
    integrableExpSet X Ber(a, b, p) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ integrable_bernoulliMeasure a b p _

/-- The moment-generating function of the real-valued Bernoulli law. -/
@[simp]
theorem mgf_id_bernoulliMeasure (p : I) (t : ℝ) :
    mgf id Ber((1 : ℝ), 0, p) t = 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
  rw [mgf, integral_bernoulliMeasure]
  simp
  ring_nf

/-- The moment-generating function of a real-valued Bernoulli law is strictly positive. -/
theorem mgf_id_bernoulliMeasure_pos (p : I) (t : ℝ) :
    0 < mgf id Ber((1 : ℝ), 0, p) t := by
  exact mgf_pos (integrable_bernoulliMeasure (1 : ℝ) 0 p fun x => Real.exp (t * id x))

/-- The cumulant-generating function of the real-valued Bernoulli law. -/
@[simp]
theorem cgf_id_bernoulliMeasure (p : I) (t : ℝ) :
    cgf id Ber((1 : ℝ), 0, p) t =
      Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp t) := by
  rw [cgf, mgf_id_bernoulliMeasure]

/-- The characteristic function of the real-valued Bernoulli law. -/
@[simp]
theorem charFun_bernoulliMeasure (p : I) (t : ℝ) :
    charFun Ber((1 : ℝ), 0, p) t =
      1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * t) := by
  rw [charFun_apply_real, integral_bernoulliMeasure]
  simp
  ring_nf

/-- The characteristic function of the real-valued Bernoulli law of parameter `p` is within
`p * ‖t‖` of `1` at `t`. -/
theorem norm_one_sub_charFun_bernoulliMeasure_le (p : I) (t : ℝ) :
    ‖1 - charFun Ber((1 : ℝ), 0, p) t‖ ≤ p * ‖t‖ := by
  have h : 1 - charFun Ber((1 : ℝ), 0, p) t =
      -((p : ℂ) * (Complex.exp (Complex.I * t) - 1)) := by
    rw [charFun_bernoulliMeasure]
    ring
  rw [h, norm_neg, norm_mul, Complex.norm_of_nonneg p.property.1]
  exact mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le p.property.1

end Probability

end TauCeti

namespace ProbabilityTheory.HasLaw

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Comp

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup E]
  {X : Ω → α} {x y : α} {p : unitInterval}

/-- The mean of a function `f` of a random variable with the two-point law `Ber(x, y, p)` is
`p f x + (1 - p) f y`. -/
theorem integral_comp_bernoulliMeasure [NormedSpace ℝ E] [CompleteSpace E]
    (hX : HasLaw X Ber(x, y, p) P) (f : α → E) :
    ∫ ω, f (X ω) ∂P = (p : ℝ) • f x + (1 - p : ℝ) • f y :=
  (hX.integral_comp (integrable_bernoulliMeasure x y p f).aestronglyMeasurable).trans
    (integral_bernoulliMeasure x y p f)

/-- The variance of a real function `f` of a random variable with the two-point law `Ber(x, y, p)`
is `p (1 - p) (f x - f y)²`. -/
theorem variance_comp_bernoulliMeasure (hX : HasLaw X Ber(x, y, p) P) (f : α → ℝ) :
    Var[fun ω ↦ f (X ω); P] = p * (1 - p) * (f x - f y) ^ 2 :=
  (hX.variance_comp (integrable_bernoulliMeasure x y p f).aemeasurable).trans
    (variance_bernoulliMeasure x y p f)

/-- Every function of a random variable with a two-point law lies in `L^q`, for every exponent
`q`. -/
theorem memLp_comp_bernoulliMeasure (hX : HasLaw X Ber(x, y, p) P) (f : α → E) (q : ℝ≥0∞) :
    MemLp (fun ω ↦ f (X ω)) q P := by
  apply hX.memLp_fun_comp
  rw [bernoulliMeasure_def]
  exact (memLp_dirac eNorm_lt_top).smul_measure_nnreal.add_measure
    (memLp_dirac eNorm_lt_top).smul_measure_nnreal

end Comp

/-- The probability-generating function of a natural-valued Bernoulli random variable. -/
theorem pgf_bernoulliMeasure {X : Ω → ℕ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℕ), 0, p) P) (t : ℝ) :
    pgf X P t = 1 - (p : ℝ) + (p : ℝ) * t :=
  (TauCeti.Probability.HasLaw.pgf_eq hX t).trans
    (TauCeti.Probability.pgf_bernoulliMeasure p t)

/-- A natural-valued Bernoulli random variable `W` with success probability `p` satisfies
`E[W f(W)] = p f(1)`: only the value `1` contributes. -/
theorem integral_mul_comp_eq_of_bernoulliMeasure {W : Ω → ℕ} {p : unitInterval}
    (hW : HasLaw W Ber((1 : ℕ), 0, p) P) (f : ℕ → ℝ) :
    ∫ ω, (W ω : ℝ) * f (W ω) ∂P = p * f 1 := by
  simpa using hW.integral_comp_bernoulliMeasure fun k : ℕ ↦ (k : ℝ) * f k

/-- Every real exponential moment of a real-valued two-point random variable is integrable. -/
theorem integrable_exp_mul_bernoulliMeasure {X : Ω → ℝ} {a b : ℝ} {p : unitInterval}
    (hX : HasLaw X Ber(a, b, p) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P := by
  simpa only [Function.comp_def] using hX.integrable_fun_comp
    (integrable_bernoulliMeasure a b p fun x ↦ Real.exp (t * x))

/-- The exact exponential-integrability domain of a real-valued two-point random variable is all
of `ℝ`. -/
theorem integrableExpSet_bernoulliMeasure {X : Ω → ℝ} {a b : ℝ} {p : unitInterval}
    (hX : HasLaw X Ber(a, b, p) P) : integrableExpSet X P = Set.univ := by
  ext t
  simpa only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using
    hX.integrable_exp_mul_bernoulliMeasure t

/-- The moment-generating function of a real-valued Bernoulli random variable. -/
theorem mgf_bernoulliMeasure {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (t : ℝ) :
    mgf X P t = 1 - (p : ℝ) + (p : ℝ) * Real.exp t := by
  rw [← mgf_id_map hX.aemeasurable, hX.map_eq]
  exact TauCeti.Probability.mgf_id_bernoulliMeasure p t

/-- The cumulant-generating function of a real-valued Bernoulli random variable. -/
theorem cgf_bernoulliMeasure {X : Ω → ℝ} {p : unitInterval}
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P) (t : ℝ) :
    cgf X P t = Real.log (1 - (p : ℝ) + (p : ℝ) * Real.exp t) := by
  rw [cgf, hX.mgf_bernoulliMeasure]

end ProbabilityTheory.HasLaw
