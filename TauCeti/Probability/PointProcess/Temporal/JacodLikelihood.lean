/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Temporal.Basic

/-!
# Jacod's likelihood

For a marked temporal point process with marks in `E`, observed on `(0, T]`, Jacod's likelihood
of an intensity `λ(t, ω, z)` against the unit-rate marked Poisson law with mark distribution `Q`
is

`L(T) = exp (∫_{(0,T] × E} log λ dω) · exp (-∫_{(0,T] × E} λ ds Q(dz)) · exp (T Q(E))`,

in `ℝ≥0∞` (`TauCeti.jacodLikelihood`). On a path whose events in `(0, T] × E` are
`(T₁, Z₁), …, (Tₙ, Zₙ)`, and when `∫∫ λ < ∞`, it is the product of the intensities at the events
times `exp (-∫∫ (λ - 1) ds Q(dz))` (`TauCeti.jacodLikelihood_eq_prod_mul`); where `∫∫ λ = ∞` it is
`0`. For a constant intensity `c > 0` and a probability measure `Q`, it is `c^{N_T} e^{-(c-1)T}`
(`TauCeti.jacodLikelihood_const`).

`TauCeti.stoppedIntensity λ T` is `λ` up to time `T` and `1` afterwards: the intensity of the law
tilted by `L(T)`, which after `T` is again the unit-rate Poisson law.

## Main definitions

* `TauCeti.jacodLikelihood Q λ T ω`: Jacod's likelihood on `(0, T]`.
* `TauCeti.stoppedIntensity λ T`: the intensity `λ` stopped at `T`.

## Main results

* `TauCeti.jacodLikelihood_eq_zero_of_lintegral_eq_top`: the likelihood vanishes where the
  integral of the intensity is infinite.
* `TauCeti.jacodLikelihood_eq_ofReal_exp`: where it is finite, the likelihood is the exponential
  of the log-likelihood `∫ log λ dω - ∫∫ (λ - 1) ds Q(dz)`.
* `TauCeti.jacodLikelihood_eq_prod_mul`: the product form over the events.
* `TauCeti.jacodLikelihood_const`: the likelihood of a constant intensity.

## References

* P. Brémaud, *Point Process Calculus in Time and Space*, Springer, 2020, (5.33), p. 198.
* D. J. Daley and D. Vere-Jones, *An Introduction to the Theory of Point Processes*, Vol. I,
  2nd ed., Springer, 2003, Proposition 7.3.III, (7.3.5)–(7.3.6), p. 251.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [MeasurableSpace E]

/-- **Jacod's likelihood** on `(0, T]` against the unit-rate marked Poisson law with mark
distribution `Q`, in `ℝ≥0∞`: `exp (∫ log λ dω) · exp (-∫∫ λ ds Q(dz)) · exp (∫∫ 1 ds Q(dz))`, the
integrals over `(0, T] × E`. It is the product of `λ` over the events in `(0, T] × E` times
`exp (-∫∫ (λ - 1) ds Q(dz))`, and it is `0` on paths where `∫∫ λ ds Q(dz) = ∞`. -/
def jacodLikelihood (Q : Measure E) (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0)
    (T : ℝ≥0) (ω : TemporalPointMeasure E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2))
      ∂(ω : Measure (ℝ≥0 × E)))) *
    ENNReal.expNeg (∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)) *
    ENNReal.ofReal (Real.exp ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal)

/-- Unfolds `TauCeti.jacodLikelihood`. -/
theorem jacodLikelihood_def (Q : Measure E) (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0)
    (T : ℝ≥0) (ω : TemporalPointMeasure E) :
    jacodLikelihood Q lam T ω =
      ENNReal.ofReal (Real.exp (∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2))
          ∂(ω : Measure (ℝ≥0 × E)))) *
        ENNReal.expNeg (∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2)
          ∂(nnvolume.prod Q)) *
        ENNReal.ofReal (Real.exp ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal) :=
  (rfl)

/-- The intensity `λ` stopped at `T`: `λ` up to time `T` and `1` afterwards. -/
def stoppedIntensity (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0) (T : ℝ≥0)
    (q : ℝ≥0 × TemporalPointMeasure E × E) : ℝ≥0∞ :=
  if q.1 ≤ T then lam q else 1

/-- Up to time `T` the stopped intensity is `λ`. -/
theorem stoppedIntensity_of_le {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : q.1 ≤ T) : stoppedIntensity lam T q = lam q := by
  simp [stoppedIntensity, h]

/-- After time `T` the stopped intensity is `1`. -/
theorem stoppedIntensity_of_lt {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : T < q.1) : stoppedIntensity lam T q = 1 := by
  simp [stoppedIntensity, h.not_ge]

variable {Q : Measure E} {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
  {ω : TemporalPointMeasure E}

/-- Where the integral of the intensity over `(0, T] × E` is infinite, the likelihood is `0`. -/
theorem jacodLikelihood_eq_zero_of_lintegral_eq_top
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) = ∞) :
    jacodLikelihood Q lam T ω = 0 := by
  simp [jacodLikelihood, h]

/-- Where the integral of the intensity over `(0, T] × E` is finite, the likelihood is the
exponential of the log-likelihood `∫ log λ dω - (∫∫ λ ds Q(dz) - ∫∫ 1 ds Q(dz))`. -/
theorem jacodLikelihood_eq_ofReal_exp
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) ≠ ∞) :
    jacodLikelihood Q lam T ω = ENNReal.ofReal (Real.exp
      ((∫ q in Set.Ioc 0 T ×ˢ Set.univ, Real.log (lam (q.1, ω, q.2)) ∂(ω : Measure (ℝ≥0 × E))) -
        ((∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)).toReal -
          ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal))) := by
  rw [jacodLikelihood, ENNReal.ofReal_exp_mul_expNeg _ h,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- The integral against a finite sum of Dirac masses is the sum of the values. -/
private theorem integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, Measure.dirac a) = ∑ a ∈ s, f a := by
  classical
  have hint (t : Finset α) : Integrable f (∑ a ∈ t, Measure.dirac a) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac eNorm_lt_top).add_measure ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac eNorm_lt_top) (hint s),
      integral_dirac, ih, Finset.sum_insert ha]

/-- **The product form of Jacod's likelihood.** If the events of `ω` in `(0, T] × E` are the
points of a finite set `s`, the intensity is positive at them and its integral over
`(0, T] × E` is finite, then the likelihood is the product of the intensities at the events
times `exp (-∫∫ (λ - 1) ds Q(dz))`. -/
theorem jacodLikelihood_eq_prod_mul [MeasurableSingletonClass E] {s : Finset (ℝ≥0 × E)}
    (hω : (ω : Measure (ℝ≥0 × E)).restrict (Set.Ioc 0 T ×ˢ Set.univ) = ∑ x ∈ s, Measure.dirac x)
    (hpos : ∀ x ∈ s, 0 < lam (x.1, ω, x.2))
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) ≠ ∞) :
    jacodLikelihood Q lam T ω = (∏ x ∈ s, (lam (x.1, ω, x.2) : ℝ≥0∞)) *
      ENNReal.ofReal (Real.exp
        (-((∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)).toReal -
          ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal))) := by
  rw [jacodLikelihood_eq_ofReal_exp h, hω, integral_finset_sum_dirac, sub_eq_add_neg,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  congr 1
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  rw [Real.exp_log (NNReal.coe_pos.2 (hpos x hx)), ENNReal.ofReal_coe_nnreal]

/-- **The likelihood of a constant intensity.** For a constant intensity `c > 0` and a finite
mark measure `Q`, the likelihood on `(0, T]` of a path with `n` events there is
`c^n e^{-(c - 1) T Q(E)}`; for a probability measure `Q` this is `c^{N_T} e^{-(c - 1) T}`. -/
theorem jacodLikelihood_const [IsFiniteMeasure Q] {c : ℝ≥0} (hc : 0 < c) {n : ℕ}
    (hn : (ω : Measure (ℝ≥0 × E)) (Set.Ioc 0 T ×ˢ Set.univ) = n) :
    jacodLikelihood Q (fun _ ↦ c) T ω =
      (c : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp (-(((c : ℝ) - 1) * T * Q.real univ))) := by
  have hV : (nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ) = T * Q univ := by
    rw [Measure.prod_prod, nnvolume_Ioc, tsub_zero]
  have hI : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, ((fun _ ↦ c) (q.1, ω, q.2) : ℝ≥0∞)
      ∂(nnvolume.prod Q) = c * (T * Q univ) := by
    rw [setLIntegral_const, hV]
  have hfin : c * (T * Q univ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (measure_ne_top Q univ))
  rw [jacodLikelihood_eq_ofReal_exp (hI ▸ hfin), hI, hV, setIntegral_const, measureReal_def, hn]
  rw [show (n : ℝ≥0∞).toReal • Real.log c - ((c * (T * Q univ)).toReal - (T * Q univ).toReal) =
      n * Real.log c + -(((c : ℝ) - 1) * T * Q.real univ) by
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, smul_eq_mul,
      measureReal_def]
    ring]
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (NNReal.coe_pos.2 hc),
    ENNReal.ofReal_mul (pow_nonneg c.coe_nonneg _), ENNReal.ofReal_pow c.coe_nonneg,
    ENNReal.ofReal_coe_nnreal]

end TauCeti
