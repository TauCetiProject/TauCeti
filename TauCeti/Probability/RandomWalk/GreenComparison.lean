/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import TauCeti.Probability.RandomWalk.Lattice
import TauCeti.Data.Nat.Choose.Central
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Green sums of lattice walks in different dimensions

The Green sum `∑ₙ P(Sₙ = 0)` of the simple random walk on `ℤ^d` is the mean number of visits to
the origin. This file writes it as an integral in which the dimension enters only as an exponent
and a factor:

`∑ₙ P(Sₙ = 0) = d ∫₀^∞ (e⁻ᵗ I₀(t)) ^ d dt`,

where `I₀` is the modified Bessel function `Real.besselI 0`. This is the classical Bessel function
representation of the lattice Green function at the origin (Montroll). The proof expands the
`d`-th power of the series `I₀(t) = ∑ₖ ((t/2) ^ k / k!) ²`, integrates term by term with Euler's
integral, and compares with the formula for `P(S₂ₙ = 0)`.

The formula has a probabilistic explanation, which is not formalized here. The factor `e⁻ᵗ I₀(t)` is
the probability that the simple random walk on `ℤ` in continuous time, jumping at rate one, is at
the origin at time `t`: the numbers of its jumps to the right and to the left are independent
Poisson variables of mean `t/2`. If the walk on `ℤ^d` jumps at rate `d`, then its coordinates are
independent and each of them jumps at rate one; the factor `d` is the reciprocal of its mean holding
time.

Since `e⁻ᵗ I₀(t) ≤ 1` for `t ≥ 0`, the integral decreases with `d`, so the Green sums `G_d` satisfy
`G_{d'} / d' ≤ G_d / d` for dimensions `d ≤ d'`.

## Main results

* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_eq_mul_lintegral`: the
  integral formula for the Green sum.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_le_div_mul`: for `d ≤ d'`, the
  Green sum in `ℤ^d'` is at most `d' / d` times the Green sum in `ℤ^d`.

## References

* E. W. Montroll, *Random walks in multidimensional spaces, especially on periodic lattices*,
  J. Soc. Indust. Appl. Math. 4 (1956), 241–260, for the integral formula.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, proof of Theorem 5.4.4, p. 290, where dimensions above three are reduced to dimension
  three by watching the walk only when one of its first three coordinates moves. This is an
  alternative route to the comparison, not the one followed here.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal Nat

namespace TauCeti.Probability

/-- The part of total degree `2 n` of the `d`-th power of `∑ₖ (x ^ k / k!) ²`. -/
private theorem sum_piAntidiag_prod_sq_eq (d n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, ∏ i, (ENNReal.ofReal x ^ m i / (m i)!) ^ 2 =
      ENNReal.ofReal (x ^ (2 * n) *
        ((∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, Nat.multinomial univ m ^ 2 : ℕ) /
          (n ! : ℝ) ^ 2)) := by
  push_cast
  rw [sum_div, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine sum_congr rfl fun m hm ↦ ?_
  have hsum : ∑ i, m i = n := (mem_piAntidiag.1 hm).1
  have hspec : (∏ i, ((m i)! : ℝ)) * Nat.multinomial univ m = n ! := by
    rw [← hsum]
    exact_mod_cast Nat.multinomial_spec univ m
  have hne : (∏ i, ((m i)! : ℝ)) ≠ 0 := by positivity
  have hreal : x ^ (2 * n) * ((Nat.multinomial univ m : ℝ) ^ 2 / (n ! : ℝ) ^ 2) =
      ∏ i, (x ^ m i / (m i)!) ^ 2 := by
    rw [Finset.prod_pow, prod_div_distrib, prod_pow_eq_pow_sum, hsum, ← hspec, mul_comm 2 n,
      pow_mul, ← div_pow, ← mul_pow]
    congr 1
    have : (Nat.multinomial univ m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos _ _).ne'
    field_simp
  rw [hreal, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow hx, ENNReal.ofReal_natCast]

/-- Euler's integral `∫₀^∞ e^(-d t) (t/2) ^ (2 n) dt = (2 n)! / (2 ^ (2 n) d ^ (2 n + 1))`, for
Lebesgue integrals and with a constant factor `c`. -/
private theorem lintegral_exp_neg_mul_mul_half_pow {d : ℕ} (hd : d ≠ 0) (n : ℕ) {c : ℝ}
    (hc : 0 ≤ c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ^ d *
        ENNReal.ofReal ((t / 2) ^ (2 * n) * c) =
      ENNReal.ofReal ((2 * n)! / (2 ^ (2 * n) * (d : ℝ) ^ (2 * n + 1)) * c) := by
  have hd' : (0 : ℝ) < d := mod_cast Nat.pos_of_ne_zero hd
  have hint : ∫ t in Ioi (0 : ℝ), t ^ (2 * n) * Real.exp (-(d * t)) =
      (2 * n)! / (d : ℝ) ^ (2 * n + 1) := integral_pow_mul_exp_neg_mul_Ioi _ hd'
  have hval : (2 * n)! / (2 ^ (2 * n) * (d : ℝ) ^ (2 * n + 1)) * c =
      ∫ t in Ioi (0 : ℝ), (c / 2 ^ (2 * n)) * (t ^ (2 * n) * Real.exp (-(d * t))) := by
    rw [integral_const_mul, hint]
    field_simp
  rw [hval, ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_pow_mul_exp_neg_mul_Ioi (2 * n) hd').const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ by
      have : 0 < t := ht
      positivity))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_natCast_mul, div_pow, mul_neg]
  congr 1
  ring

namespace IsLatticeWalk

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin d → ℤ}

/-- The return probability at time `2 n` is `d` times the integral of `e^(-d t)` times the part of
total degree `2 n` of the `d`-th power of the series `∑ₖ ((t/2) ^ k / k!) ²`. -/
private theorem measure_partialSum_two_mul_eq_zero_eq_mul_lintegral (h : IsLatticeWalk d P ξ)
    (n : ℕ) :
    P {ω | partialSum ξ (2 * n) ω = 0} =
      d * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) ^ d *
        ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n,
          ∏ i, (ENNReal.ofReal (t / 2) ^ m i / (m i)!) ^ 2 := by
  have hd := h.dim_ne_zero
  have hd' : (0 : ℝ) < d := mod_cast Nat.pos_of_ne_zero hd
  rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [sum_piAntidiag_prod_sq_eq d n (div_nonneg (le_of_lt ht) zero_le_two)],
    lintegral_exp_neg_mul_mul_half_pow hd n (by positivity),
    h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div, ← ENNReal.ofReal_natCast d,
    ← ENNReal.ofReal_mul hd'.le]
  set M := ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n, Nat.multinomial univ m ^ 2
  have hpow : (2 * ENNReal.ofReal d) ^ (2 * n) = ENNReal.ofReal ((2 * d) ^ (2 * n)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [hpow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  have hc : (n.centralBinom : ℝ) * n ! * n ! = (2 * n)! := by
    exact_mod_cast Nat.centralBinom_mul_factorial_mul_factorial n
  rw [← hc, mul_pow]
  push_cast
  field_simp
  ring

/-- **Bessel function representation of the Green sum.** The mean number `∑ₙ P(Sₙ = 0)` of visits
of the simple random walk on `ℤ^d` to the origin is `d ∫₀^∞ (e⁻ᵗ I₀(t)) ^ d dt`, where `I₀` is the
modified Bessel function of the first kind of order zero (Montroll, *Random walks in
multidimensional spaces, especially on periodic lattices*, 1956). -/
theorem tsum_measure_partialSum_eq_zero_eq_mul_lintegral (h : IsLatticeWalk d P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} =
      d * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * Real.besselI 0 t) ^ d := by
  -- The power series of `I₀`, with terms in `ℝ≥0∞`.
  have hseries {t : ℝ} (ht : 0 ≤ t) :
      ∑' k : ℕ, (ENNReal.ofReal (t / 2) ^ k / k !) ^ 2 = ENNReal.ofReal (Real.besselI 0 t) := by
    have hI := Real.hasSum_besselI_natCast 0 t
    rw [Nat.cast_zero] at hI
    rw [← hI.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hI.summable]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    simp only [add_zero]
    ring
  -- The integrand, grouped by total degree.
  have hpow {t : ℝ} (ht : 0 ≤ t) :
      ENNReal.ofReal (Real.exp (-t) * Real.besselI 0 t) ^ d =
        ∑' n, ENNReal.ofReal (Real.exp (-t)) ^ d *
          ∑ m ∈ (univ : Finset (Fin d)).piAntidiag n,
            ∏ i, (ENNReal.ofReal (t / 2) ^ m i / (m i)!) ^ 2 := by
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ← hseries ht, mul_pow,
      ENNReal.tsum_pow_eq_tsum_sum_piAntidiag, ← ENNReal.tsum_mul_left]
  rw [h.tsum_measure_partialSum_eq_zero_eq_tsum_two_mul,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hpow (le_of_lt ht),
    lintegral_tsum fun n ↦ by fun_prop, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n ↦ h.measure_partialSum_two_mul_eq_zero_eq_mul_lintegral n

/-- **Comparison of Green sums.** For dimensions `d ≤ d'`, the mean number of visits to the
origin of the simple random walk on `ℤ^d'` is at most `d' / d` times that of the simple random walk
on `ℤ^d`. -/
theorem tsum_measure_partialSum_eq_zero_le_div_mul {d' : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} {η : ℕ → Ω' → Fin d' → ℤ} (h : IsLatticeWalk d P ξ) (h' : IsLatticeWalk d' Q η)
    (hdd' : d ≤ d') :
    ∑' n, Q {ω | partialSum η n ω = 0} ≤ (d' / d : ℝ≥0∞) * ∑' n, P {ω | partialSum ξ n ω = 0} := by
  have hle {t : ℝ} (ht : 0 ≤ t) : ENNReal.ofReal (Real.exp (-t) * Real.besselI 0 t) ≤ 1 := by
    have hI := Real.besselI_zero_left_le_exp_abs t
    rw [abs_of_nonneg ht] at hI
    rw [ENNReal.ofReal_le_one]
    calc Real.exp (-t) * Real.besselI 0 t ≤ Real.exp (-t) * Real.exp t := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h.tsum_measure_partialSum_eq_zero_eq_mul_lintegral,
    h'.tsum_measure_partialSum_eq_zero_eq_mul_lintegral, ← mul_assoc,
    ENNReal.div_mul_cancel (mod_cast h.dim_ne_zero) (ENNReal.natCast_ne_top d)]
  exact mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦
    pow_le_pow_right_of_le_one (hle (le_of_lt ht)) hdd') _

end IsLatticeWalk

end TauCeti.Probability
