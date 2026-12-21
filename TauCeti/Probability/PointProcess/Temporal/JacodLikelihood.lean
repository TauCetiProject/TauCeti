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
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Jacod's likelihood

For a marked temporal point process with marks in `E`, observed on `(0, T]`, Jacod's likelihood
of an intensity `λ(t, ω, z)` against the unit-rate marked Poisson law with mark distribution `Q`
is

`L(T) = exp (∫_{(0,T] × E} log λ dω) · exp (-Λ_T) · exp (V_T)`

in `ℝ≥0∞` (`TauCeti.jacodLikelihood`). Here and below `ds Q(dz)` stands for the product measure
`nnvolume.prod Q`, `Λ_T = ∫⁻_{(0,T] × E} λ ds Q(dz)` is the integrated intensity, with
`exp (-∞) = 0`, and `V_T` is the mass of `(0, T] × E` under `ds Q(dz)`, taken as a real number (so
as `0` if it is infinite). If `Q` is s-finite, this mass is `T Q(E)`
(`MeasureTheory.Measure.nnvolume_prod_Ioc`). The definition allows every measure `Q`, but
Mathlib's product measure is `0` by convention when `Q` is not s-finite, and then
`Λ_T = V_T = 0`. Where `Λ_T = ∞` the likelihood is `0`. Suppose now that `Λ_T < ∞`.

* If the events of the path in `(0, T] × E` form a finite multiset
  `(T₁, Z₁), …, (Tₙ, Zₙ)`, with multiplicity, the singletons of `E` are measurable, and `λ` is
  *positive* at each of these events, then `L(T)` is the product of the intensities at the events
  times `exp (-(Λ_T - V_T))` (`TauCeti.jacodLikelihood_eq_prod_mul`). Positivity cannot be dropped:
  in Lean `log 0 = 0`, so an event at which `λ` vanishes contributes the factor `1` to `L(T)`, not
  the factor `0`.
* If the mass of `(0, T] × E` under `ds Q(dz)` is finite and `λ` is a.e. measurable for `ds Q(dz)`
  on `(0, T] × E`, then `Λ_T - V_T` is the integral `∫∫ (λ - 1) ds Q(dz)` of the literature. The
  theorems below are stated with the difference `Λ_T - V_T` and do not need these two conditions.

For a constant intensity `c > 0` and a probability measure `Q`, the likelihood of a path with
`N_T < ∞` events in `(0, T]` is `c^{N_T} e^{-(c-1)T}` (`TauCeti.jacodLikelihood_const`).

`TauCeti.stoppedIntensity λ T` is the function equal to `λ` up to time `T` and to `1` afterwards.
In Girsanov's theorem for point processes it is the intensity of the law with density `L(T)` against
the unit-rate marked Poisson law with a probability `Q` as mark distribution. That theorem, which is
not proved here, assumes that `λ` is positive and predictable for the internal history, that its
integral over `(0, t] × E` is finite for every path and every `t`, and that `L(T)` has mean one, so
that the tilted law is a probability law.

## Main definitions

* `TauCeti.jacodLikelihood Q λ T ω`: Jacod's likelihood on `(0, T]`.
* `TauCeti.stoppedIntensity λ T`: the function equal to `λ` up to time `T` and to `1` afterwards.

## Main results

* `TauCeti.jacodLikelihood_eq_zero_of_lintegral_eq_top`: the likelihood vanishes where the
  integral of the intensity is infinite.
* `TauCeti.jacodLikelihood_eq_ofReal_exp`: where it is finite, the likelihood is the exponential
  of `∫ log λ dω - (Λ_T - V_T)`.
* `TauCeti.jacodLikelihood_eq_prod_mul`: the product form over finitely many events at which the
  intensity is positive.
* `TauCeti.jacodLikelihood_const`: the likelihood of a positive constant intensity.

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
distribution `Q`, in `ℝ≥0∞`: `exp (∫ log λ dω) · exp (-∫⁻ λ ds Q(dz)) · exp (V)`, the integrals over
`(0, T] × E`, where `ds Q(dz)` is the product measure `nnvolume.prod Q` and `V` is the mass of
`(0, T] × E` under it as a real number (`0` if the mass is infinite). For s-finite `Q` that mass is
`T Q(E)` (`MeasureTheory.Measure.nnvolume_prod_Ioc`). For `Q` not s-finite Mathlib's product
measure is `0` by convention, and the last two factors are `1`.

The likelihood is `0` on paths where `∫⁻ λ ds Q(dz) = ∞`. Where that integral is finite, the events
in `(0, T] × E` form a finite multiset, and `λ` is positive at each of them,
it is the product of `λ` over these events times `exp (-((∫⁻ λ ds Q(dz)).toReal - V))` if the
singletons of `E` are measurable, see `TauCeti.jacodLikelihood_eq_prod_mul`. The positivity is
needed: since `Real.log 0 = 0`, an event at which `λ` vanishes contributes the factor `1`. -/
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

/-- The intensity `λ` stopped at `T`: the function equal to `λ` up to time `T` and to `1`
afterwards. -/
def stoppedIntensity (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0) (T : ℝ≥0)
    (q : ℝ≥0 × TemporalPointMeasure E × E) : ℝ≥0∞ :=
  if q.1 ≤ T then lam q else 1

/-- Unfolds `TauCeti.stoppedIntensity`. -/
theorem stoppedIntensity_def (lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0) (T : ℝ≥0)
    (q : ℝ≥0 × TemporalPointMeasure E × E) :
    stoppedIntensity lam T q = if q.1 ≤ T then (lam q : ℝ≥0∞) else 1 :=
  (rfl)

/-- Up to time `T` the stopped intensity is `λ`. -/
@[simp] theorem stoppedIntensity_of_le {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : q.1 ≤ T) : stoppedIntensity lam T q = lam q := by
  simp [stoppedIntensity, h]

/-- After time `T` the stopped intensity is `1`. -/
@[simp] theorem stoppedIntensity_of_lt {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
    {q : ℝ≥0 × TemporalPointMeasure E × E} (h : T < q.1) : stoppedIntensity lam T q = 1 := by
  simp [stoppedIntensity, h.not_ge]

variable {Q : Measure E} {lam : ℝ≥0 × TemporalPointMeasure E × E → ℝ≥0} {T : ℝ≥0}
  {ω : TemporalPointMeasure E}

/-- Jacod's likelihood is finite even when the integrated intensity is infinite. -/
@[simp] theorem jacodLikelihood_ne_top : jacodLikelihood Q lam T ω ≠ ∞ := by
  rw [jacodLikelihood_def]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
    ENNReal.ofReal_ne_top

/-- Where the integral of the intensity over `(0, T] × E` is infinite, the likelihood is `0`. -/
theorem jacodLikelihood_eq_zero_of_lintegral_eq_top
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) = ∞) :
    jacodLikelihood Q lam T ω = 0 := by
  simp [jacodLikelihood, h]

/-- Where the integral of the intensity over `(0, T] × E` is finite, the likelihood is the
exponential of `∫ log λ dω - ((∫⁻ λ ds Q(dz)).toReal - V)`, where `V` is the mass of `(0, T] × E`
under `ds Q(dz)` as a real number (`0` if the mass is infinite). So the exponent is the real
logarithm of `(jacodLikelihood Q λ T ω).toReal`. If that mass is finite and `λ` is a.e.
measurable for `ds Q(dz)` on `(0, T] × E`, the difference in brackets is the real integral of
`λ - 1`.

The exponent is the log-likelihood of statistics only under the conditions that make
`jacodLikelihood` a density at the observed path, in particular that there are finitely many events
in `(0, T] × E` and that `λ` is positive at each of them: since `Real.log 0 = 0`, an event at which
`λ` vanishes contributes `0` to the exponent, not `-∞`. -/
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

/-- **The product form of Jacod's likelihood.** If the events of `ω` in `(0, T] × E` are the
elements of a multiset `s`, the intensity is positive at them and its integral over
`(0, T] × E` is finite, then the likelihood is the product of the intensities at the events
times `exp (-((∫⁻ λ ds Q(dz)).toReal - V))`, where `V` is the mass of `(0, T] × E` under
`ds Q(dz)` as a real number (`0` if the mass is infinite). If that mass is finite and `λ` is a.e.
measurable for `ds Q(dz)` on `(0, T] × E`, the second factor is `exp (-∫∫ (λ - 1) ds Q(dz))`. -/
theorem jacodLikelihood_eq_prod_mul [MeasurableSingletonClass E] {s : Multiset (ℝ≥0 × E)}
    (hω : (ω : Measure (ℝ≥0 × E)).restrict (Set.Ioc 0 T ×ˢ Set.univ) =
      (s.map Measure.dirac).sum)
    (hpos : ∀ x ∈ s, 0 < lam (x.1, ω, x.2))
    (h : ∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q) ≠ ∞) :
    jacodLikelihood Q lam T ω = (s.map fun x ↦ (lam (x.1, ω, x.2) : ℝ≥0∞)).prod *
      ENNReal.ofReal (Real.exp
        (-((∫⁻ q in Set.Ioc 0 T ×ˢ Set.univ, lam (q.1, ω, q.2) ∂(nnvolume.prod Q)).toReal -
          ((nnvolume.prod Q) (Set.Ioc 0 T ×ˢ Set.univ)).toReal))) := by
  have hprod : Real.exp (s.map fun x ↦ Real.log (lam (x.1, ω, x.2))).sum =
      ((s.map fun x ↦ lam (x.1, ω, x.2)).prod : ℝ≥0) := by
    rw [Real.exp_multiset_sum, NNReal.coe_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x hx ↦
      Real.exp_log (NNReal.coe_pos.2 (hpos x hx)))
  rw [jacodLikelihood_eq_ofReal_exp h, hω, Multiset.integral_sum_map_dirac]
  rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hprod,
    ENNReal.ofReal_coe_nnreal]
  congr 1
  -- `ENNReal.ofNNRealHom` is the coercion `ℝ≥0 → ℝ≥0∞` bundled as a ring homomorphism: both are
  -- `WithTop.some` (`ENNReal.coe_ofNNRealHom`).
  have hcoe : ⇑ENNReal.ofNNRealHom = ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.coe_ofNNRealHom
  simpa only [Multiset.map_map, hcoe, Function.comp_def] using
    map_multiset_prod ENNReal.ofNNRealHom (s.map fun x ↦ lam (x.1, ω, x.2))

/-- **The likelihood of a constant intensity.** For a constant intensity `c > 0` and a finite
mark measure `Q`, the likelihood on `(0, T]` of a path with `n` events there is
`c^n e^{-(c - 1) T Q(E)}`; for a probability measure `Q` this is `c^{N_T} e^{-(c - 1) T}`. -/
theorem jacodLikelihood_const [IsFiniteMeasure Q] {c : ℝ≥0} (hc : 0 < c) {n : ℕ}
    (hn : (ω : Measure (ℝ≥0 × E)) (Set.Ioc 0 T ×ˢ Set.univ) = n) :
    jacodLikelihood Q (fun _ ↦ c) T ω =
      (c : ℝ≥0∞) ^ n * ENNReal.ofReal (Real.exp (-(((c : ℝ) - 1) * T * Q.real univ))) := by
  have hfin : ∫⁻ _ in Set.Ioc 0 T ×ˢ Set.univ, (c : ℝ≥0∞) ∂(nnvolume.prod Q) ≠ ∞ := by
    rw [setLIntegral_const, Measure.nnvolume_prod_Ioc, tsub_zero]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (measure_ne_top Q univ))
  rw [jacodLikelihood_eq_ofReal_exp (lam := fun _ ↦ c) (ω := ω) hfin]
  simp only [setLIntegral_const, Measure.nnvolume_prod_Ioc, tsub_zero, setIntegral_const,
    measureReal_def, hn]
  have hpow : (c : ℝ≥0∞) ^ n = ENNReal.ofReal (Real.exp (n * Real.log c)) := by
    rw [Real.exp_natCast_mul, Real.exp_log (NNReal.coe_pos.2 hc),
      ENNReal.ofReal_pow c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hpow, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast, smul_eq_mul]
  ring

end TauCeti
