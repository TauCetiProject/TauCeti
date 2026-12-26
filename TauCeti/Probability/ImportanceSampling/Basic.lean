/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.Log.FiniteAverage
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Decomposition.SingularPart
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.HasLaw
import TauCeti.Probability.Moments.Sample.Mean

/-!
# Importance sampling: the weight, the estimate, its mean, variance and consistency

A Monte Carlo method estimates `μ = ∫ f dp` by averaging `f` over random points. Importance
sampling draws the points from a proposal law `q` instead of the target `p` and corrects by the
importance weight `w = dp/dq`, read in `ℝ` (`TauCeti.isWeight`). The estimate built from `n`
samples `X i` of law `q` is the average `(1/n) ∑_{i<n} f(X i) w(X i)` (`TauCeti.isEstimator`).

When `p` is not absolutely continuous with respect to `q`, the weight only sees the absolutely
continuous part of `p`, and `∫ f w dq` misses exactly the integral of `f` against the singular
part of `p` with respect to `q` (`TauCeti.integral_mul_isWeight`). That integral vanishes under
the support condition of importance sampling, that every `q`-null set is `|f| p`-null,
written `p.withDensity (‖f ·‖ₑ) ≪ q`. It is weaker than `p ≪ q`. Under it:

* `TauCeti.integrable_mul_isWeight_iff`: `f w ∈ L¹(q)` if and only if `f ∈ L¹(p)`;
* `TauCeti.integral_mul_isWeight_of_withDensity_absolutelyContinuous`: `∫ f w dq = ∫ f dp`;
* `TauCeti.integral_isEstimator`: the estimate from `n ≥ 1` samples of law `q` has mean
  `∫ f dp`, without any independence;
* `TauCeti.integral_mul_isWeight_sq`: `∫ (f w)² dq = ∫ f² w dp`;
* `TauCeti.variance_isEstimator`: for pairwise independent samples and `f w ∈ L²(q)`, the
  estimate has variance `(∫ f² w dp - (∫ f dp)²) / n`;
* `TauCeti.ae_tendsto_isEstimator`: for pairwise independent samples and `f ∈ L¹(p)`, the
  estimate converges almost surely to `∫ f dp` (strong consistency).

Without any support condition, the estimate is additive in `f` (`TauCeti.isEstimator_add`) and
has mean absolute value at most `∫ |f| dp` (`TauCeti.integral_abs_isEstimator_le`). The logarithm
of the weight is the log-likelihood ratio `llr p q` (`TauCeti.log_isWeight_eq_llr`). For a finite
proposal with `log w ∈ L¹(q)`, the logarithm of the estimate of the constant `1`, the average
weight, is integrable (`TauCeti.integrable_log_isEstimator_one`); so is the logarithm of the
average weight of `k` points against the finite product `qᵏ`
(`MeasureTheory.Integrable.log_inv_mul_sum_isWeight`), also with the first point split off
against `q ⊗ qⁿ` (`MeasureTheory.Integrable.log_inv_mul_add_sum_isWeight`); the first two are
instances of `MeasureTheory.integrable_log_inv_mul_sum`. The average weight is positive where the
weights are (`TauCeti.isEstimator_one_pos`). Scaling a finite
target by `c ≠ ∞` scales the weight by `c`, almost everywhere for `q`
(`TauCeti.isWeight_smul_left_ae_eq`), and the weight of a σ-finite measure against itself is `1`
almost everywhere (`TauCeti.isWeight_self_ae_eq`). The weight against the normalized target
`(p univ)⁻¹ • p` is the mass `p(univ)` almost everywhere
(`TauCeti.isWeight_ae_eq_of_eq_inv_smul`); conversely, if `p ≠ 0` is σ-finite, `p ≪ q` and the
weight is almost everywhere constant, the probability measure `q` is the normalized target
(`TauCeti.eq_inv_smul_of_isWeight_ae_eq`).

`TauCeti.variance_mul_isWeight_le_of_le` bounds the variance of the weighted integrand in terms
of an upper bound on the weight. A defensive mixture dominates a positive multiple of
the target, so `TauCeti.isWeight_le_inv_of_smul_le` bounds the weight by the reciprocal of the
target fraction and `TauCeti.variance_mul_isWeight_defensive_le` needs no support condition.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 9 (Importance sampling),
  §9.1, Theorem 9.1 and equations (9.2) and (9.4); equation (9.23), p. 28 (defensive mixtures).
* T. Hesterberg, *Weighted average importance sampling and defensive mixture distributions*,
  Technometrics 37 (1995), 185–194.
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology
namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {p q : Measure α}
  {f : α → ℝ}

/-- The importance weight `dp/dq` of a target measure `p` against a proposal measure `q`: the
Radon–Nikodym derivative `p.rnDeriv q`, read in `ℝ`. When `p` has a Lebesgue decomposition with
respect to `q` (for instance when both are σ-finite) and `p.rnDeriv q < ∞` almost everywhere for
`q` (for instance when `p` is σ-finite), it is a density with respect to `q` of the part of `p` that
is absolutely continuous with respect to `q`, so a density of `p` itself when moreover `p ≪ q`.
Without a Lebesgue decomposition, Mathlib's `p.rnDeriv q` is `0`. -/
noncomputable def isWeight (p q : Measure α) (x : α) : ℝ := (p.rnDeriv q x).toReal

theorem isWeight_def (p q : Measure α) (x : α) : isWeight p q x = (p.rnDeriv q x).toReal := (rfl)

theorem isWeight_nonneg (p q : Measure α) (x : α) : 0 ≤ isWeight p q x :=
  ENNReal.toReal_nonneg

/-- If the σ-finite proposal `q` is absolutely continuous with respect to the σ-finite target
`p`, the importance weight is positive almost everywhere for `q`. -/
theorem ae_isWeight_pos [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) :
    ∀ᵐ x ∂q, 0 < isWeight p q x := by
  filter_upwards [Measure.rnDeriv_pos' hqp, Measure.rnDeriv_lt_top p q] with x h0 htop
  exact ENNReal.toReal_pos h0.ne' htop.ne

/-- If the σ-finite proposal `q` is absolutely continuous with respect to the σ-finite target
`p`, the importance weights of countably many samples `X i` of law `q` are almost surely all
positive. The samples need not be independent. -/
theorem ae_forall_isWeight_pos [SigmaFinite p] [SigmaFinite q] (hqp : q ≪ p) {ι : Type*}
    [Countable ι] {P : Measure Ω} {X : ι → Ω → α} (hX : ∀ i, HasLaw (X i) q P) :
    ∀ᵐ ω ∂P, ∀ i, 0 < isWeight p q (X i ω) :=
  ae_all_iff.2 fun i ↦ (hX i).ae (ae_isWeight_pos hqp)

/-- If the σ-finite proposal `q` dominates `a • p` for a positive real coefficient `a`,
the importance weight is at most `a⁻¹` almost everywhere for `q`. -/
theorem isWeight_le_inv_of_smul_le [SigmaFinite q] {a : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a • p ≤ q) : ∀ᵐ x ∂q, isWeight p q x ≤ a⁻¹ := by
  have hc : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hcoe := ENNReal.ofReal_eq_coe_nnreal ha.le
  rw [hcoe] at h
  filter_upwards [Measure.rnDeriv_le_inv_of_smul_le h] with x hx
  rw [← hcoe] at hx
  simpa only [isWeight_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc) hx

/-- At an atom `x` of the proposal `q` of finite positive mass, the importance weight is the
ratio `p {x} / q {x}` of the masses. -/
theorem isWeight_eq_measureReal_singleton_div [p.HaveLebesgueDecomposition q] {x : α}
    (hx : q {x} ≠ 0) (hx' : q {x} ≠ ∞) : isWeight p q x = p.real {x} / q.real {x} := by
  rw [isWeight_def, Measure.rnDeriv_eq_measure_singleton_div hx hx', ENNReal.toReal_div,
    measureReal_def, measureReal_def]

@[fun_prop]
theorem measurable_isWeight (p q : Measure α) : Measurable (isWeight p q) :=
  (Measure.measurable_rnDeriv p q).ennreal_toReal

/-- The logarithm of the importance weight is the log-likelihood ratio `llr p q`. -/
theorem log_isWeight_eq_llr (p q : Measure α) :
    (fun x ↦ Real.log (isWeight p q x)) = llr p q := by
  simp only [isWeight_def, llr_def]

/-- For σ-finite `p`, the importance weight read back in `ℝ≥0∞` is `p.rnDeriv q`, almost
everywhere for `q`: `MeasureTheory.Measure.ofReal_toReal_rnDeriv` stated for `TauCeti.isWeight`. -/
theorem ofReal_isWeight_ae_eq [SigmaFinite p] :
    (fun x ↦ ENNReal.ofReal (isWeight p q x)) =ᵐ[q] p.rnDeriv q :=
  Measure.ofReal_toReal_rnDeriv p q

/-- For σ-finite `p`, the extended norm of the importance weight is `p.rnDeriv q`, almost
everywhere for `q`. -/
theorem eNorm_isWeight_ae_eq [SigmaFinite p] :
    (fun x ↦ ‖isWeight p q x‖ₑ) =ᵐ[q] p.rnDeriv q := by
  simp_rw [Real.eNorm_eq_ofReal (isWeight_nonneg p q _)]
  exact ofReal_isWeight_ae_eq

/-- Scaling a finite target `p` by `c ≠ ∞` scales the importance weight by `c`, almost
everywhere for the proposal `q`. -/
theorem isWeight_smul_left_ae_eq [IsFiniteMeasure p] [p.HaveLebesgueDecomposition q] {c : ℝ≥0∞}
    (hc : c ≠ ∞) : isWeight (c • p) q =ᵐ[q] fun x ↦ c.toReal * isWeight p q x := by
  filter_upwards [Measure.rnDeriv_smul_left_of_ne_top p q hc] with x hx
  simp [isWeight_def, hx]

/-- The importance weight of a σ-finite measure against itself is `1` almost everywhere. -/
theorem isWeight_self_ae_eq [SigmaFinite q] : isWeight q q =ᵐ[q] fun _ ↦ 1 := by
  filter_upwards [Measure.rnDeriv_self q] with x hx
  simp [isWeight_def, hx]

/-- The importance weight against the normalized target is the mass of the target: if the
probability measure `q` is `(p univ)⁻¹ • p`, then `dp/dq = p(univ)` `q`-almost everywhere. -/
theorem isWeight_ae_eq_of_eq_inv_smul [IsProbabilityMeasure q] (hq : q = (p Set.univ)⁻¹ • p) :
    isWeight p q =ᵐ[q] fun _ ↦ p.real Set.univ := by
  have hq0 : q ≠ 0 := IsProbabilityMeasure.ne_zero q
  have hc0 : p Set.univ ≠ 0 := fun h ↦ hq0 (by simp [hq, Measure.measure_univ_eq_zero.1 h])
  have hctop : p Set.univ ≠ ∞ := fun h ↦ hq0 (by simp [hq, h])
  -- The target is `q` scaled by its mass.
  have hp : p = p Set.univ • q := by
    rw [hq, smul_smul, ENNReal.mul_inv_cancel hc0 hctop, one_smul]
  have hw := isWeight_smul_left_ae_eq (p := q) (q := q) hctop
  rw [← hp] at hw
  filter_upwards [hw, isWeight_self_ae_eq (q := q)] with x hx h1
  rw [hx, h1, mul_one, measureReal_def]

/-- A constant weight characterizes the normalized target: if `p ≠ 0` is σ-finite, `p ≪ q` and
`dp/dq` is `q`-almost everywhere a constant `c`, then the probability measure `q` is
`(p univ)⁻¹ • p`. Without `p ≪ q` this fails: for `q = δ₀` and `p = δ₀ + δ₁` on `{0, 1}` the weight
is constant `1`, but the normalized target is uniform. -/
theorem eq_inv_smul_of_isWeight_ae_eq [IsProbabilityMeasure q] [SigmaFinite p] (hp : p ≠ 0)
    (hpq : p ≪ q) {c : ℝ} (hc : isWeight p q =ᵐ[q] fun _ ↦ c) : q = (p Set.univ)⁻¹ • p := by
  -- The target is `q` with the constant density `c`.
  have hpc : p = ENNReal.ofReal c • q := by
    rw [← withDensity_const, ← Measure.withDensity_rnDeriv_eq p q hpq]
    refine withDensity_congr_ae ?_
    filter_upwards [ofReal_isWeight_ae_eq (p := p) (q := q), hc] with x hx hcx
    rw [← hx, hcx]
  have hc0 : ENNReal.ofReal c ≠ 0 := fun h ↦ hp (by rw [hpc, h, zero_smul])
  rw [hpc, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

/-- The importance sampling estimate of `∫ f dp` from the first `n` samples `X i` drawn from the
proposal `q`: the average `(1/n) ∑_{i<n} f(X i) w(X i)` of the weighted values, with `w` the
importance weight `TauCeti.isWeight p q`. It is `0` for `n = 0`. -/
noncomputable def isEstimator (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) * isWeight p q (X i ω)

theorem isEstimator_def (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    isEstimator p q f X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) * isWeight p q (X i ω) :=
  (rfl)

@[simp]
theorem isEstimator_zero (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) :
    isEstimator p q f X 0 = 0 := by
  ext ω
  simp [isEstimator_def]

/-- The importance sampling estimate of the constant `1` is the average of the weights. -/
@[simp]
theorem isEstimator_one (p q : Measure α) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    isEstimator p q (fun _ ↦ 1) X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, isWeight p q (X i ω) := by
  simp only [isEstimator_def, one_mul]

/-- The average of `n ≥ 1` importance weights is positive where the weights of the first `n`
samples are. -/
theorem isEstimator_one_pos {X : ℕ → Ω → α} {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (h : ∀ i ∈ range n, 0 < isWeight p q (X i ω)) :
    0 < isEstimator p q (fun _ ↦ 1) X n ω := by
  rw [isEstimator_one]
  exact mul_pos (inv_pos.2 (Nat.cast_pos.2 hn)) (sum_pos h (nonempty_range_iff.2 (by omega)))

/-- The importance sampling estimate is additive in the integrand. -/
theorem isEstimator_add (p q : Measure α) (f g : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    isEstimator p q (f + g) X n ω = isEstimator p q f X n ω + isEstimator p q g X n ω := by
  simp only [isEstimator_def, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- The importance sampling estimate is measurable when `f` and the samples are. -/
@[fun_prop]
theorem measurable_isEstimator (hf : Measurable f) {X : ℕ → Ω → α} (hX : ∀ i, Measurable (X i))
    (n : ℕ) : Measurable (isEstimator p q f X n) := by
  unfold isEstimator
  fun_prop

/-- For σ-finite `p`, `f` is integrable against the part `q.withDensity (p.rnDeriv q)` of `p` that
is absolutely continuous with respect to `q` exactly when `f w` is integrable against `q`. -/
theorem integrable_withDensity_rnDeriv_iff_integrable_mul_isWeight [SigmaFinite p] :
    Integrable f (q.withDensity (p.rnDeriv q)) ↔ Integrable (fun x ↦ f x * isWeight p q x) q := by
  rw [integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv p q)
    (Measure.rnDeriv_lt_top p q)]
  simp_rw [smul_eq_mul, isWeight_def, mul_comm (f _)]

/-- For σ-finite `p`, the integral of `f` against the part `q.withDensity (p.rnDeriv q)` of `p`
that is absolutely continuous with respect to `q` is the integral of `f w` against `q`. -/
theorem integral_withDensity_rnDeriv_eq_integral_mul_isWeight [SigmaFinite p] :
    ∫ x, f x ∂q.withDensity (p.rnDeriv q) = ∫ x, f x * isWeight p q x ∂q := by
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv p q)
    (Measure.rnDeriv_lt_top p q)]
  simp_rw [smul_eq_mul, isWeight_def, mul_comm (f _)]

/-- If `f` is integrable for the target `p`, the weighted integrand `f w` is integrable for the
proposal `q`. No support condition is needed. -/
theorem integrable_mul_isWeight [SigmaFinite p] (hf : Integrable f p) :
    Integrable (fun x ↦ f x * isWeight p q x) q :=
  integrable_withDensity_rnDeriv_iff_integrable_mul_isWeight.1
    (hf.mono_measure (Measure.withDensity_rnDeriv_le p q))

/-- For a finite target `p`, the importance weight is integrable for the proposal `q`. -/
@[fun_prop]
theorem integrable_isWeight (p q : Measure α) [IsFiniteMeasure p] :
    Integrable (isWeight p q) q := by
  simpa using integrable_mul_isWeight (q := q) (integrable_const (1 : ℝ) (μ := p))

/-- For σ-finite `p`, the integral of the importance weight over a set `s` with `p s < ∞` is at
most `p s`. -/
theorem setIntegral_isWeight_le [SigmaFinite p] {s : Set α} (hs : p s ≠ ⊤) :
    ∫ x in s, isWeight p q x ∂q ≤ p.real s :=
  Measure.setIntegral_toReal_rnDeriv_le hs

/-- If `f` is integrable for the target `p`, the importance sampling estimate from samples of law
`q` is integrable. -/
theorem integrable_isEstimator [SigmaFinite p] {P : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) q P) (hf : Integrable f p) (n : ℕ) :
    Integrable (isEstimator p q f X n) P := by
  have hfw := integrable_mul_isWeight (q := q) hf
  unfold isEstimator
  exact (integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hfw).const_mul _

/-- If `f` is integrable for the target `p`, the importance sampling estimate from samples of law
`q` has mean absolute value at most `∫ |f| dp`. Neither independence nor a support condition is
needed. -/
theorem integral_abs_isEstimator_le [SigmaFinite p] {P : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) q P) (hf : Integrable f p) (n : ℕ) :
    ∫ ω, |isEstimator p q f X n ω| ∂P ≤ ∫ x, |f x| ∂p := by
  have hfw := (integrable_mul_isWeight (q := q) hf).abs
  calc ∫ ω, |isEstimator p q f X n ω| ∂P
      ≤ ∫ ω, (n : ℝ)⁻¹ * ∑ i ∈ range n, |f (X i ω) * isWeight p q (X i ω)| ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg _)
          ((integrable_finsetSum _ fun i _ ↦ (hX i).integrable_fun_comp hfw).const_mul _)
          (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [isEstimator_def, abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∫ x, |f x * isWeight p q x| ∂q :=
        integral_inv_mul_sum_comp_le hX hfw (integral_nonneg fun x ↦ abs_nonneg _) n
    _ = ∫ x, |f x| ∂q.withDensity (p.rnDeriv q) := by
        rw [integral_withDensity_rnDeriv_eq_integral_mul_isWeight]
        simp_rw [abs_mul, abs_of_nonneg (isWeight_nonneg p q _)]
    _ ≤ ∫ x, |f x| ∂p := integral_mono_measure (Measure.withDensity_rnDeriv_le p q)
        (ae_of_all _ fun x ↦ abs_nonneg _) hf.abs

/-- **Integrability of the logarithm of the average weight.** For a finite proposal `q` with
`log (dp/dq)` integrable under `q`, the logarithm of the average of the importance weights of the
first `k` samples `X i` of law `q` is integrable. Neither independence, `q ≪ p` nor finiteness of
`p` is needed: its absolute value is at most `∑_{i<k} |log w(X i)| + log k`. -/
theorem integrable_log_isEstimator_one [IsFiniteMeasure q] {P : Measure Ω} {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) q P) (hlog : Integrable (fun x ↦ Real.log (isWeight p q x)) q)
    (k : ℕ) : Integrable (fun ω ↦ Real.log (isEstimator p q (fun _ ↦ 1) X k ω)) P := by
  have := (hX 0).isFiniteMeasure
  have hXm (i : ℕ) := (hX i).aemeasurable
  simpa only [isEstimator_one, card_range] using integrable_log_inv_mul_sum (range k)
    (g := fun i ω ↦ isWeight p q (X i ω)) (fun i _ ↦ by fun_prop)
    (fun i _ ↦ ae_of_all _ fun ω ↦ isWeight_nonneg p q (X i ω))
    (fun i _ ↦ (hX i).integrable_comp hlog)

/-- **Integrability over `k` samples.** For a finite measure `q` with `log (dp/dq)` integrable
under `q`, the logarithm of the average of the weights of `k` points is integrable against the
finite product `qᵏ`: its absolute value is at most `∑_i |log w(y i)| + log k`. -/
theorem _root_.MeasureTheory.Integrable.log_inv_mul_sum_isWeight
    [IsFiniteMeasure q] (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (k : ℕ) :
    Integrable (fun y : Fin k → α ↦ Real.log ((k : ℝ)⁻¹ * ∑ i, isWeight p q (y i)))
      (Measure.pi fun _ : Fin k ↦ q) := by
  simpa only [card_univ, Fintype.card_fin] using integrable_log_inv_mul_sum univ
    (g := fun i (y : Fin k → α) ↦ isWeight p q (y i))
    (fun _ _ ↦ (by fun_prop : Measurable _).aemeasurable)
    (fun i _ ↦ ae_of_all _ fun y ↦ isWeight_nonneg p q (y i))
    (fun i _ ↦ integrable_comp_eval (μ := fun _ ↦ q) (i := i) hlog)

/-- **Integrability with one sample split off.** For a finite measure `q` with `log (dp/dq)`
integrable under `q`, the function `(z, z') ↦ log ((n + 1)⁻¹ (w(z) + ∑_i w(z' i)))` is integrable
against `q ⊗ qⁿ`. -/
theorem _root_.MeasureTheory.Integrable.log_inv_mul_add_sum_isWeight
    [IsFiniteMeasure q] (hlog : Integrable (fun z ↦ Real.log (isWeight p q z)) q) (n : ℕ) :
    Integrable
      (fun x : α × (Fin n → α) ↦
        Real.log (((n : ℝ) + 1)⁻¹ * (isWeight p q x.1 + ∑ i, isWeight p q (x.2 i))))
      (q.prod (Measure.pi fun _ : Fin n ↦ q)) := by
  have h := integrable_pi_succ (fun _ ↦ q) (hlog.log_inv_mul_sum_isWeight (n + 1))
  simpa [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply] using h

/-- The integral of `f w` against the proposal `q` is the integral of `f` against the target `p`,
minus its integral against the singular part of `p` with respect to `q`: importance sampling
misses exactly the part of `p` that `q` cannot see. Only a Lebesgue decomposition and integrability
of `f` for `p` are needed; the density need not be finite almost everywhere. -/
theorem integral_mul_isWeight [p.HaveLebesgueDecomposition q] (hf : Integrable f p) :
    ∫ x, f x * isWeight p q x ∂q = ∫ x, f x ∂p - ∫ x, f x ∂p.singularPart q := by
  have hd : Integrable f (q.withDensity (p.rnDeriv q)) :=
    hf.mono_measure (Measure.withDensity_rnDeriv_le p q)
  have hw : (∫ x, f x ∂q.withDensity (p.rnDeriv q)) = ∫ x, f x * isWeight p q x ∂q := by
    rw [hd.integral_withDensity_eq_integral_toReal_smul (p.measurable_rnDeriv q).aemeasurable]
    simp only [smul_eq_mul, isWeight_def, mul_comm (f _)]
  have hs : (∫ x, f x ∂p) =
      (∫ x, f x ∂q.withDensity (p.rnDeriv q)) + ∫ x, f x ∂p.singularPart q := by
    have h := integral_add_measure hd (hf.mono_measure (Measure.singularPart_le p q))
    rwa [p.rnDeriv_add_singularPart q] at h
  rw [hs, hw, add_sub_cancel_right]

/-- Under the support condition `p.withDensity (‖f ·‖ₑ) ≪ q`, the weighted integrand `f w` is
integrable for the proposal `q` exactly when `f` is integrable for the target `p`. -/
theorem integrable_mul_isWeight_iff [SigmaFinite p] [p.HaveLebesgueDecomposition q]
    (hf : AEStronglyMeasurable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) :
    Integrable (fun x ↦ f x * isWeight p q x) q ↔ Integrable f p := by
  refine ⟨fun h ↦ ?_, integrable_mul_isWeight⟩
  rw [← Measure.rnDeriv_add_singularPart p q, integrable_add_measure]
  constructor
  · exact integrable_withDensity_rnDeriv_iff_integrable_mul_isWeight.2 h
  · exact integrable_singularPart_of_withDensity_eNorm
      (hf.mono_measure (Measure.singularPart_le p q)) hfq

/-- Under the support condition `p.withDensity (‖f ·‖ₑ) ≪ q`, that every `q`-null set is
`|f| p`-null, the integral of `f w` against the proposal `q` is the integral of `f` against the
target `p`. The condition is weaker than `p ≪ q`. -/
theorem integral_mul_isWeight_of_withDensity_absolutelyContinuous
    [p.HaveLebesgueDecomposition q] (hf : Integrable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) :
    ∫ x, f x * isWeight p q x ∂q = ∫ x, f x ∂p := by
  rw [integral_mul_isWeight hf, integral_singularPart_eq_zero hfq, sub_zero]

/-- **Unbiasedness of importance sampling.** Under the support condition, the importance sampling
estimate from `n ≥ 1` samples of law `q` has mean `∫ f dp`. The samples need not be
independent. -/
theorem integral_isEstimator [SigmaFinite p] [p.HaveLebesgueDecomposition q] {P : Measure Ω}
    {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P) (hf : Integrable f p)
    (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) {n : ℕ} (hn : n ≠ 0) :
    ∫ ω, isEstimator p q f X n ω ∂P = ∫ x, f x ∂p := by
  calc ∫ ω, isEstimator p q f X n ω ∂P = (n : ℝ)⁻¹ * n * ∫ x, f x * isWeight p q x ∂q :=
        integral_inv_mul_sum_comp hX (integrable_mul_isWeight hf) n
    _ = ∫ x, f x ∂p := by
        rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_mul,
          integral_mul_isWeight_of_withDensity_absolutelyContinuous hf hfq]

/-- Under the support condition, the second moment of the weighted integrand `f w` under the
proposal `q` is the integral of `f² w` against the target `p`. -/
theorem integral_mul_isWeight_sq [SigmaFinite p] [p.HaveLebesgueDecomposition q]
    (hf : AEStronglyMeasurable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q)
    (hfw : MemLp (fun x ↦ f x * isWeight p q x) 2 q) :
    ∫ x, (f x * isWeight p q x) ^ 2 ∂q = ∫ x, f x ^ 2 * isWeight p q x ∂p := by
  have hg : AEStronglyMeasurable (fun x ↦ f x ^ 2 * isWeight p q x) p :=
    (hf.pow 2).mul (measurable_isWeight p q).aestronglyMeasurable
  have hgq : p.withDensity (fun x ↦ ‖f x ^ 2 * isWeight p q x‖ₑ) ≪ q := by
    rw [Measure.withDensity_absolutelyContinuous_iff_ae_singularPart_eq_zero hg.eNorm]
    filter_upwards [Measure.ae_singularPart_eq_zero_of_withDensity_eNorm
      (hf.mono_measure (Measure.singularPart_le p q)) hfq] with x hx
    simp [hx]
  have hgw : Integrable (fun x ↦ f x ^ 2 * isWeight p q x * isWeight p q x) q := by
    refine hfw.integrable_sq.congr (ae_of_all _ fun x ↦ ?_)
    ring
  rw [← integral_mul_isWeight_of_withDensity_absolutelyContinuous
    ((integrable_mul_isWeight_iff hg hgq).1 hgw) hgq]
  congr 1 with x
  ring

/-- **The variance of importance sampling.** Under the support condition, for `f w ∈ L²(q)` and
pairwise independent samples of law `q`, the importance sampling estimate from `n` samples has
variance `(∫ f² w dp - (∫ f dp)²) / n`. For `n = 0` both sides are `0`. -/
theorem variance_isEstimator [SigmaFinite p] [IsProbabilityMeasure q] {P : Measure Ω}
    {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : AEStronglyMeasurable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q)
    (hfw : MemLp (fun x ↦ f x * isWeight p q x) 2 q) (n : ℕ) :
    Var[isEstimator p q f X n; P] = (∫ x, f x ^ 2 * isWeight p q x ∂p - (∫ x, f x ∂p) ^ 2) / n := by
  set g : α → ℝ := fun x ↦ f x * isWeight p q x
  have hint : Integrable f p :=
    (integrable_mul_isWeight_iff hf hfq).1 (hfw.integrable one_le_two)
  have hvar_g : Var[g; q] = ∫ x, f x ^ 2 * isWeight p q x ∂p - (∫ x, f x ∂p) ^ 2 := by
    rw [variance_eq_sub hfw, ← integral_mul_isWeight_sq hf hfq hfw,
      ← integral_mul_isWeight_of_withDensity_absolutelyContinuous hint hfq]
    simp only [g, Pi.pow_apply]
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hfw.aemeasurable
  have hterm (i : ℕ) : Var[fun ω ↦ g (X i ω); P] = Var[g; q] := by
    rw [← (hX i).map_eq, variance_map (hgm i) (hX i).aemeasurable, Function.comp_def]
  have hmem (i : ℕ) : MemLp (fun ω ↦ g (X i ω)) 2 P := (hX i).memLp_comp hfw
  have hpair : Set.Pairwise ↑(range n) fun i j ↦ (fun ω ↦ g (X i ω)) ⟂ᵢ[P] fun ω ↦ g (X j ω) :=
    fun i _ j _ hij ↦ (hindep hij).comp₀ (φ := g) (ψ := g) (hX i).aemeasurable (hX j).aemeasurable
      (hgm i) (hgm j)
  have hsum : (fun ω ↦ ∑ i ∈ range n, g (X i ω)) = ∑ i ∈ range n, fun ω ↦ g (X i ω) := by
    ext ω
    simp
  have hest : isEstimator p q f X n = fun ω ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω) := by
    ext ω
    rw [isEstimator_def]
  rw [hest, variance_const_mul, hsum, IndepFun.variance_sum (fun i _ ↦ hmem i) hpair]
  simp_rw [hterm, sum_const, card_range, nsmul_eq_mul, ← hvar_g]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

/-- **Strong consistency of importance sampling.** Under the support condition, for `f ∈ L¹(p)`
and pairwise independent samples of law `q`, the importance sampling estimate converges almost
surely to `∫ f dp`. -/
theorem ae_tendsto_isEstimator [SigmaFinite p] [p.HaveLebesgueDecomposition q] {P : Measure Ω}
    {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : Integrable f p) (hfq : p.withDensity (‖f ·‖ₑ) ≪ q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ isEstimator p q f X n ω) atTop (𝓝 (∫ x, f x ∂p)) := by
  set g : α → ℝ := fun x ↦ f x * isWeight p q x
  have hg : Integrable g q := integrable_mul_isWeight hf
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hg.aemeasurable
  have h := strong_law_ae (fun i ↦ g ∘ X i) ((hX 0).integrable_comp hg)
    (fun i j hij ↦ (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hgm i) (hgm j))
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hgm i))
  rw [(hX 0).integral_comp hg.aestronglyMeasurable,
    integral_mul_isWeight_of_withDensity_absolutelyContinuous hf hfq] at h
  filter_upwards [h] with ω hω
  simpa only [isEstimator_def, smul_eq_mul, Function.comp_apply, g] using hω

/-- If the importance weight is bounded by `c` almost everywhere for the proposal `q` and every
`q`-null set is `|f| p`-null, the variance of the weighted integrand is at most
`c Var_p(f) + (c - 1) (∫ f dp)²`. -/
theorem variance_mul_isWeight_le_of_le [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hf : MemLp f 2 p) (hsupport : p.withDensity (‖f ·‖ₑ) ≪ q) {c : ℝ}
    (hw : ∀ᵐ x ∂q, isWeight p q x ≤ c) :
    Var[fun x ↦ f x * isWeight p q x; q] ≤ c * Var[f; p] + (c - 1) * (∫ x, f x ∂p) ^ 2 := by
  have hw' : ∀ᵐ x ∂p, ‖f x‖ₑ ≠ 0 → isWeight p q x ≤ c :=
    (ae_withDensity_iff' hf.aestronglyMeasurable.eNorm).1 (hsupport.ae_le hw)
  have hsq_le : ∀ᵐ x ∂p, f x ^ 2 * isWeight p q x ≤ c * f x ^ 2 := by
    filter_upwards [hw'] with x hx
    by_cases h : f x = 0
    · simp [h]
    · rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hx (by simpa using h)) (sq_nonneg _)
  have hbound : Integrable (fun x ↦ c * f x ^ 2) p := hf.integrable_sq.const_mul _
  have hsq : Integrable (fun x ↦ f x ^ 2 * isWeight p q x) p :=
    hbound.mono_nonneg ((hf.aestronglyMeasurable.pow 2).mul
      (measurable_isWeight p q).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (isWeight_nonneg p q x)) hsq_le
  have hfw : MemLp (fun x ↦ f x * isWeight p q x) 2 q := by
    refine (memLp_two_iff_integrable_sq
      (integrable_mul_isWeight (q := q) (hf.integrable one_le_two)).aestronglyMeasurable).2 ?_
    refine (integrable_mul_isWeight (q := q) hsq).congr (ae_of_all _ fun x ↦ ?_)
    ring
  have hsecond : (∫ x, f x ^ 2 * isWeight p q x ∂p) ≤ c * (∫ x, f x ^ 2 ∂p) := by
    simpa only [integral_const_mul] using integral_mono_ae hsq hbound hsq_le
  rw [variance_eq_sub hfw, variance_eq_sub hf]
  simp only [Pi.pow_apply]
  rw [integral_mul_isWeight_sq hf.aestronglyMeasurable hsupport hfw,
    integral_mul_isWeight_of_withDensity_absolutelyContinuous (hf.integrable one_le_two) hsupport]
  linarith only [hsecond]


/-- For the defensive mixture `a p + (1 - a) q` with `0 < a ≤ 1`, the variance of the weighted
integrand is at most `(Var_p(f) + (1 - a) (∫ f dp)²) / a`. Neither absolute continuity of `p`
with respect to `q` nor a support condition on `f` is needed (Owen, chapter 9, equation (9.23),
after Hesterberg). -/
theorem variance_mul_isWeight_defensive_le [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (hf : MemLp f 2 p) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    Var[fun x ↦ f x * isWeight p (ENNReal.ofReal a • p + ENNReal.ofReal (1 - a) • q) x;
        ENNReal.ofReal a • p + ENNReal.ofReal (1 - a) • q] ≤
      (Var[f; p] + (1 - a) * (∫ x, f x ∂p) ^ 2) / a := by
  have hab : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha0.le (sub_nonneg.mpr ha1), add_sub_cancel, ENNReal.ofReal_one]
  have := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab p q
  have hac : p ≪ ENNReal.ofReal a • p + ENNReal.ofReal (1 - a) • q :=
    (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr ha0).ne').add_right _
  have hle : ENNReal.ofReal a • p ≤ ENNReal.ofReal a • p + ENNReal.ofReal (1 - a) • q :=
    Measure.le_add_right le_rfl
  have hw := isWeight_le_inv_of_smul_le ha0 hle
  refine (variance_mul_isWeight_le_of_le hf
    ((withDensity_absolutelyContinuous _ _).trans hac) hw).trans_eq ?_
  field_simp

end TauCeti
