/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.AbelSummation
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Partial summation for prime counts and reciprocal norms

A prime-number-theorem argument delivers its conclusion for a *logarithmically weighted* count: a
Tauberian theorem applied to a logarithmic derivative sees the von Mangoldt coefficients, hence the
count `ψ` weighted by `log p` and taken over prime powers, and a separate elementary estimate for
the prime-power contribution passes from `ψ` to the count `ϑ` over primes alone.  The statement one
wants is about the *unweighted* count `π`.  This file carries out that last passage for the primes
of a number field, taking the asymptotic for `ϑ` as given: if `ϑ(x) = δx + o(x)`, then
`π(x) = δ Li(x) + o(x/log x)`, where `Li` is the offset logarithmic integral of
`TauCeti/Analysis/SpecialFunctions/LogIntegral/Basic.lean`.

The bridge is the exact Abel-summation identity
`TauCeti.primeCount_eq_primeTheta_div_log_add_integral` together with the
antiderivative identity `TauCeti.Real.logIntegral_eq_div_log_sub_add` for `Li`.  Subtracting the two
cancels the main terms and leaves
`TauCeti.primeCount_sub_mul_logIntegral_eq`, an identity valid for every `x ≥ 2` and every `δ`,
whose three remaining summands are each `o (x / log x)`.

Nothing here uses an analytic continuation or a nonvanishing statement: the hypothesis on `ϑ` is
taken as given, and the transfer covers the zero-density case `δ = 0` as well.

## Main results

* `TauCeti.primeSummatory_inv_absNorm_sub_log_log_eq`: the change in the reciprocal sum
  minus `δ log log x` between two cutoffs in terms of the error `π(x) - δ Li(x)`.
* `TauCeti.exists_primeSummatory_inv_absNorm_sub_log_log_eq`: the corresponding constant
  and exact remainder when the weighted error is integrable at infinity.
* `TauCeti.primeCount_sub_mul_logIntegral_eq`: the exact identity
  `π(x) - δ Li(x) = (ϑ(x) - δx)/log x + ∫ t in 2..x, (ϑ(t) - δt)/(t log² t) + 2δ/log 2`.
* `TauCeti.primeCount_sub_mul_logIntegral_isLittleO`: the transfer itself, stated so that it covers
  the density `δ = 0` as well.
* `TauCeti.primeCount_asymptotic_of_primeTheta`: the quotient form `ϑ(x) ∼ δx ⟹ π(x) ∼ δ Li(x)`
  for every `δ`, and `TauCeti.primeCount_isLittleO_logIntegral` for the zero-density case, where
  `π(x) = o(Li x)` is the meaningful statement.

## References

* H. Davenport, *Multiplicative Number Theory*, Chapter 1.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapter I.2.

Mathlib's `Chebyshev.primeCounting_sub_theta_div_log_isBigO` performs the same partial-summation
step for the rational primes; the argument below follows it, and replaces its explicit Chebyshev
bound by the hypothesis on `ϑ`.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory
open scoped nonZeroDivisors NumberField
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))} {δ : ℝ}

/-- The error term `ϑ(t) - δ t` is interval integrable: `ϑ` is monotone and `t ↦ δ t` is
continuous. -/
theorem intervalIntegrable_primeTheta_sub_const_mul (S : Set (HeightOneSpectrum (𝓞 K)))
    (δ a b : ℝ) :
    IntervalIntegrable (fun t ↦ primeTheta K S t - δ * t) volume a b :=
  (primeTheta_mono S).intervalIntegrable.sub
    (Continuous.intervalIntegrable (by fun_prop) a b)

/-- **The exact remainder identity.**  Subtracting `δ Li(x)` from the Abel-summation formula for
`π(x)` cancels the two `x / log x` main terms and leaves a boundary quotient, an integral against
`(t log² t)⁻¹` of the same error term, and the constant coming from the base point `2` of `Li`.

The identity holds for every real `δ`; no hypothesis relating `ϑ` and `δ` is used. -/
theorem primeCount_sub_mul_logIntegral_eq (S : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ) {x : ℝ}
    (hx : 2 ≤ x) :
    primeCount K S x - δ * Real.logIntegral x =
      (primeTheta K S x - δ * x) / Real.log x +
        (∫ t in (2 : ℝ)..x, (primeTheta K S t - δ * t) / (t * Real.log t ^ 2)) +
        2 * δ / Real.log 2 := by
  have hsplit := Real.integral_div_mul_log_sq_eq_sub_add δ one_lt_two (by linarith)
    (primeTheta_mono S).intervalIntegrable
  rw [primeCount_eq_primeTheta_div_log_add_integral, ← intervalIntegral.integral_of_le hx, hsplit,
    Real.logIntegral_eq_div_log_sub_add (one_lt_two.trans_le hx), sub_div]
  ring

-- Start at 1 so the same formula also covers cutoffs strictly between 1 and 2.
private theorem primeSummatory_inv_absNorm_eq (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) :
    primeSummatory K (S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) x =
      primeCount K S x / x + ∫ t in Set.Ioc 1 x, primeCount K S t / t ^ 2 := by
  have hpos : ∀ t ∈ Set.Icc (1 : ℝ) x, t ≠ 0 := fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ ↦ u⁻¹) t :=
    fun t ht ↦ differentiableAt_inv (hpos t ht)
  have hint : IntegrableOn (deriv fun u : ℝ ↦ u⁻¹) (Set.Icc 1 x) := by
    rw [deriv_inv']
    exact ((continuousOn_id.pow 2).inv₀
      (fun t ht ↦ pow_ne_zero _ (hpos t ht))).neg.integrableOn_Icc
  have hw : (fun v ↦ S.indicator (1 : HeightOneSpectrum (𝓞 K) → ℝ) v *
      (Ideal.absNorm v.asIdeal : ℝ)⁻¹) =
      S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    funext v
    by_cases hv : v ∈ S <;> simp [hv]
  have h := summatory_mul_eq_sub_integral_mul_of_le
    (fun v : HeightOneSpectrum (𝓞 K) ↦ Ideal.absNorm v.asIdeal)
    (fun v ↦ one_lt_two.le.trans (two_le_absNorm_asIdeal_real v)) (S.indicator 1) x hdiff hint
  rw [hw] at h
  simp only [deriv_inv, neg_mul, inv_mul_eq_div, integral_neg, sub_neg_eq_add] at h
  simp_rw [primeCount_apply, ← primeSummatory_apply]
  exact h

/-- **Reciprocal prime norms by partial summation.** For any real `δ`, the error in the
reciprocal sum changes by the boundary and integral terms of the prime-count error.
For `a ≤ b` the difference counts each prime of `S` with norm in `(a, b]` separately. -/
theorem primeSummatory_inv_absNorm_sub_log_log_eq (S : Set (HeightOneSpectrum (𝓞 K)))
    (δ : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    primeSummatory K (S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) b -
      primeSummatory K (S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) a -
      δ * (Real.log (Real.log b) - Real.log (Real.log a)) =
    (primeCount K S b - δ * Real.logIntegral b) / b -
      (primeCount K S a - δ * Real.logIntegral a) / a +
      ∫ t in a..b, (primeCount K S t - δ * Real.logIntegral t) / t ^ 2 := by
  have hπ {x : ℝ} (hx : 1 < x) :
      IntervalIntegrable (fun t ↦ primeCount K S t / t ^ 2) volume 1 x := by
    simp only [div_eq_mul_inv]
    refine (primeCount_mono S).intervalIntegrable.mul_continuousOn ?_
    rw [Set.uIcc_of_le hx.le]
    exact (continuousOn_id.pow 2).inv₀ fun _ ht ↦ pow_ne_zero _ (zero_lt_one.trans_le ht.1).ne'
  have hsub : Set.uIcc a b ⊆ Set.Ioi (1 : ℝ) := Set.ordConnected_Ioi.uIcc_subset ha hb
  have hLi : IntervalIntegrable (fun t ↦ Real.logIntegral t / t ^ 2) volume a b :=
    ((Real.differentiableOn_logIntegral.continuousOn.mono hsub).div (continuousOn_id.pow 2)
      fun _ ht ↦ pow_ne_zero _ (zero_lt_one.trans (hsub ht)).ne').intervalIntegrable
  have hmain : (∫ t in a..b, Real.logIntegral t / t ^ 2) =
      (Real.log (Real.log b) - Real.logIntegral b / b) -
        (Real.log (Real.log a) - Real.logIntegral a / a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.log (Real.log t) - Real.logIntegral t / t) (fun t ht ↦ ?_) hLi
    have ht₁ : 1 < t := hsub ht
    have ht₀ := (zero_lt_one.trans ht₁).ne'
    have hl := (Real.log_pos ht₁).ne'
    convert ((Real.hasDerivAt_log ht₀).log hl).sub
      ((Real.hasDerivAt_logIntegral ht₁).div (hasDerivAt_id' t) ht₀) using 1
    field_simp
    ring
  simp_rw [sub_div, mul_div_assoc]
  rw [intervalIntegral.integral_sub ((hπ ha).symm.trans (hπ hb)) (hLi.const_mul δ),
    intervalIntegral.integral_const_mul, hmain, primeSummatory_inv_absNorm_eq,
    primeSummatory_inv_absNorm_eq, ← intervalIntegral.integral_of_le hb.le,
    ← intervalIntegral.integral_of_le ha.le, ← intervalIntegral.integral_interval_sub_left
      (hπ hb) (hπ ha)]
  ring

/-- **A constant and exact remainder for reciprocal prime norms.** If the prime-count error
`E(t) = π(t) - δ Li(t)` is integrable against `dt / t²`, the remainder is `E(x) / x`
minus the tail integral. In particular, if `E(x) / x → 0`, then `C` is the limiting constant. -/
theorem exists_primeSummatory_inv_absNorm_sub_log_log_eq {a : ℝ} (ha : 1 < a)
    (hint : IntegrableOn (fun t ↦ (primeCount K S t - δ * Real.logIntegral t) / t ^ 2)
      (Set.Ioi a)) :
    ∃ C : ℝ, ∀ x ≥ a,
      primeSummatory K (S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) x -
        δ * Real.log (Real.log x) - C =
      (primeCount K S x - δ * Real.logIntegral x) / x -
        ∫ t in Set.Ioi x, (primeCount K S t - δ * Real.logIntegral t) / t ^ 2 := by
  refine ⟨primeSummatory K (S.indicator fun v ↦ (Ideal.absNorm v.asIdeal : ℝ)⁻¹) a -
    δ * Real.log (Real.log a) - (primeCount K S a - δ * Real.logIntegral a) / a +
    ∫ t in Set.Ioi a, (primeCount K S t - δ * Real.logIntegral t) / t ^ 2, ?_⟩
  intro x hx
  have h := primeSummatory_inv_absNorm_sub_log_log_eq S δ ha (ha.trans_le hx)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hint hx] at h
  linear_combination h

/-- **The transfer from `ϑ` to `π`.**  If the logarithmically weighted count of the primes of `S`
satisfies `ϑ(x) = δx + o(x)`, then the unweighted count satisfies `π(x) = δ Li(x) + o(x/log x)`.

Stated with an error term rather than as an equivalence, this covers `δ = 0` as well; the two
quotient forms are `TauCeti.primeCount_asymptotic_of_primeTheta` and
`TauCeti.primeCount_isLittleO_logIntegral`. -/
theorem primeCount_sub_mul_logIntegral_isLittleO
    (h : (fun x ↦ primeTheta K S x - δ * x) =o[atTop] id) :
    (fun x ↦ primeCount K S x - δ * Real.logIntegral x) =o[atTop] fun x : ℝ ↦ x / Real.log x := by
  have hboundary : (fun x ↦ (primeTheta K S x - δ * x) / Real.log x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x := by
    simpa [div_eq_mul_inv] using
      h.mul_isBigO (isBigO_refl (fun x : ℝ ↦ (Real.log x)⁻¹) atTop)
  have hintegral :
      (fun x ↦ ∫ t in (2 : ℝ)..x, (primeTheta K S t - δ * t) / (t * Real.log t ^ 2)) =o[atTop]
        fun x : ℝ ↦ x / Real.log x :=
    Real.isLittleO_integral_div_mul_log_sq h.isBigO
  have hconst := Real.isLittleO_const_div_log (2 * δ / Real.log 2)
  refine ((hboundary.add hintegral).add hconst).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  exact (primeCount_sub_mul_logIntegral_eq S δ hx).symm

/-- **The zero-density case.**  If the logarithmically weighted count of `S` is `o(x)`, then `S`
contains `o(Li x)` primes up to `x`.  An asymptotic equivalence is *not* the right statement here:
`π ~ 0` would force `π` to vanish eventually. -/
theorem primeCount_isLittleO_logIntegral (h : primeTheta K S =o[atTop] id) :
    primeCount K S =o[atTop] Real.logIntegral := by
  have h0 : (fun x ↦ primeCount K S x - (0 : ℝ) * Real.logIntegral x) =o[atTop]
      fun x : ℝ ↦ x / Real.log x :=
    primeCount_sub_mul_logIntegral_isLittleO (by simpa using h)
  simpa using h0.trans_isBigO Real.logIntegral_isEquivalent_div_log.isBigO_symm

/-- **`ϑ(x) ∼ δx` implies `π(x) ∼ δ Li(x)`.**  This is the transfer the prime-number-theorem chain
consumes: it turns an asymptotic for `ϑ`, as produced by a Tauberian theorem, into one for `π`.
For `δ = 0` both asymptotic equivalences say that the counts vanish eventually. -/
theorem primeCount_asymptotic_of_primeTheta
    (h : primeTheta K S ~[atTop] fun x ↦ δ * x) :
    primeCount K S ~[atTop] fun x ↦ δ * Real.logIntegral x := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp only [zero_mul] at h ⊢
    exact isEquivalent_zero_iff_eventually_zero.2
      ((isEquivalent_zero_iff_eventually_zero.1 h).mono
        fun x hx ↦ primeCount_eq_zero_of_primeTheta_eq_zero hx)
  have hlin : (fun x : ℝ ↦ δ * x) =O[atTop] (id : ℝ → ℝ) :=
    (isBigO_refl (id : ℝ → ℝ) atTop).const_mul_left δ
  have h' : (fun x ↦ primeTheta K S x - δ * x) =o[atTop] id :=
    h.isLittleO.trans_isBigO hlin
  exact (primeCount_sub_mul_logIntegral_isLittleO h').trans_isBigO
    (Real.logIntegral_isEquivalent_div_log.isBigO_symm.const_mul_right hδ)

end TauCeti
