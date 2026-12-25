/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.PrimeProducts.ExceptionalStarts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound
import TauCeti.NumberTheory.Chebyshev.Basic
import TauCeti.NumberTheory.PrimeProducts.PairStarts

/-!
# Balanced products of two primes in short intervals

For a real `x` write `N = √x`. A *balanced product* above `x` is an integer `n = p q` in the open
interval `(x, x + C √x (log x)²)` with primes `N / 2 < q < N < p < 3 N`. Let
`J(Y, d) = ∫₁^Y (θ((1 + d) v) - θ(v) - d v)² dv` be the theta moment of
`TauCeti.NumberTheory.PrimeProducts.ExceptionalStarts`, put `L = log N` and `d = 512 L² / N`, and
assume

  `J(Y, d) ≤ 3 d Y² L²` for `Y = 2 N` and `Y = 2 N / 3`.

Then for `x ≥ 9.6 · 10³⁷` there are at least `7 √x` balanced products for `C = 384`, and the sum
of `minFac n / n` over them is at least `7 / 3`; these imply Henriksson's constants `14 / 3` and
`14 / 9`. Chirre and Hagen prove, under the Riemann hypothesis, a global estimate
`J(Y, d) ≤ 2.5571 d Y² (log (2.0001 / d))²` for `Y ≥ 10¹³` and `0 < d ≤ 10⁻¹³`; it implies the two
hypotheses for every `x ≥ 9.6 · 10³⁷`.

The proof is Henriksson's. Starts `t ∈ (3N/2, 2N)` of the window `(t, (1 + d) t]` for the larger
factor determine starts `x / t ∈ (N/2, 2N/3)` of the window `(x / t, (1 + d) x / t]` for the smaller
one. By the moment bounds, the exceptional starts of the two bands, at which the theta increment
falls below half its predicted value, have measure at most `N / 24` each, and the reciprocal map
`v ↦ x / v` expands the second exceptional set by at most the factor `4`. On the remaining set of
measure at least `7 N / 24`, each start sees a product of two prime counts, which the theta
increments bound below by `48 d N`. A fixed pair of primes occupies the two windows on a set of
starts of measure at most `2 d N`, and products of such pairs lie in the short interval and
determine their factors; integrating over the starts bounds the number of balanced products from
below.

## Main definitions

* `TauCeti.balancedProducts C x`: the integers `n ∈ (x, x + C √x (log x)²)` of the form `p q` for
  primes `√x / 2 < q < √x < p < 3 √x`.

## Main statements

* `TauCeti.volume_image_sq_div_le`: the map `v ↦ N² / v` expands the outer measure of subsets of
  `[N / 2, ∞)` by at most the factor `4`.
* `TauCeti.inv_three_mul_sqrt_lt_minFac_div_of_mem_balancedProducts`: each balanced product `n`
  has `(3 √x)⁻¹ < minFac n / n`.
* `TauCeti.mul_sqrt_le_card_balancedProducts_of_thetaMoment_le`,
  `TauCeti.le_sum_minFac_div_balancedProducts_of_thetaMoment_le`: under the two moment bounds at a
  fixed `x ≥ 9.6 · 10³⁷`, there are at least `7 √x` balanced products for `C = 384`, and
  `∑ minFac n / n ≥ 7 / 3` over them.
* `TauCeti.mul_sqrt_le_card_balancedProducts_of_forall_thetaMoment_le`,
  `TauCeti.le_sum_minFac_div_balancedProducts_of_forall_thetaMoment_le`: the same conclusions at
  every `x ≥ 9.6 · 10³⁷`, under the global estimate of Chirre and Hagen.

## References

* A. Henriksson, *Balanced semiprimes in short intervals under the Riemann hypothesis*,
  Theorem 1.1 and §2, equations (1)-(4).
  [DOI 10.5281/zenodo.24416597](https://doi.org/10.5281/zenodo.24416597)
* A. Chirre and M. V. Hagen, *On Goldbach numbers in short intervals*, Research in Number Theory
  **12**, article 82 (2026), §4, Theorem 3.
  [DOI 10.1007/s40993-026-00767-6](https://doi.org/10.1007/s40993-026-00767-6)
* P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*,
  Monographie 28, L'Enseignement Mathématique, Geneva, 1980, p. 92, for the sum of least prime
  factors over a short interval.
-/

public section

open Finset Real MeasureTheory Chebyshev
open scoped ENNReal

namespace TauCeti

open Classical in
/-- The integers `n` in the open interval `(x, x + C √x (log x)²)` of the form `n = p q` for
primes `p` and `q` with `√x / 2 < q < √x < p < 3 √x`. -/
noncomputable def balancedProducts (C x : ℝ) : Finset ℕ :=
  {n ∈ Icc ⌈x⌉₊ ⌊x + C * √x * log x ^ 2⌋₊ | x < n ∧ (n : ℝ) < x + C * √x * log x ^ 2 ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q ∧ √x / 2 < q ∧ (q : ℝ) < √x ∧ √x < p ∧
      (p : ℝ) < 3 * √x}

/-- An integer `n` is a balanced product if and only if `x < n < x + C √x (log x)²` and
`n = p q` for primes `√x / 2 < q < √x < p < 3 √x`. -/
@[simp]
theorem mem_balancedProducts {C x : ℝ} {n : ℕ} :
    n ∈ balancedProducts C x ↔ x < n ∧ (n : ℝ) < x + C * √x * log x ^ 2 ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q ∧ √x / 2 < q ∧ (q : ℝ) < √x ∧ √x < p ∧
        (p : ℝ) < 3 * √x := by
  classical
  rw [balancedProducts, mem_filter, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨h₁, h₂, -⟩
  exact ⟨Nat.ceil_le.2 h₁.le, Nat.le_floor h₂.le⟩

/-- A balanced product `n = p q` has least prime factor `q`, so `minFac n / n = 1 / p`, which
exceeds `(3 √x)⁻¹`. -/
theorem inv_three_mul_sqrt_lt_minFac_div_of_mem_balancedProducts {C x : ℝ} {n : ℕ}
    (hn : n ∈ balancedProducts C x) :
    (3 * √x)⁻¹ < n.minFac / n := by
  obtain ⟨-, -, p, q, hp, hq, rfl, -, hq₂, hp₁, hp₂⟩ := mem_balancedProducts.1 hn
  have hqp : q ≤ p := by exact_mod_cast (hq₂.trans hp₁).le
  have hmin : q ≤ (p * q).minFac := by
    refine (Nat.le_minFac.2 fun r hr hrd ↦ ?_).resolve_left
      (by nlinarith [hp.two_le, hq.two_le] : 1 < p * q).ne'
    rcases hr.dvd_mul.1 hrd with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hr hp).1 h) ▸ hqp
    · exact ((Nat.prime_dvd_prime_iff_eq hr hq).1 h).ge
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  calc (3 * √x)⁻¹ < (p : ℝ)⁻¹ := inv_strictAnti₀ hp0 hp₂
    _ = q / ((p * q : ℕ) : ℝ) := by push_cast; field_simp
    _ ≤ (p * q).minFac / ((p * q : ℕ) : ℝ) := by gcongr

/-- The sum of `minFac n / n` over the balanced products is at least their number divided by
`3 √x`. -/
theorem card_div_le_sum_minFac_div_balancedProducts (C x : ℝ) :
    #(balancedProducts C x) / (3 * √x) ≤ ∑ n ∈ balancedProducts C x, (n.minFac : ℝ) / n := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun n hn ↦
    (inv_three_mul_sqrt_lt_minFac_div_of_mem_balancedProducts hn).le

/-! ### Numerical bounds -/

/-- `log (9797 · 10¹⁵) < 656 / 15`, from `(9797 · 10¹⁵)¹⁵ < 2.71828⁶⁵⁶ < e⁶⁵⁶`. -/
private theorem log_lt_of_pow : log (9797 * 10 ^ 15) < 656 / 15 := by
  have h : ((9797 : ℝ) * 10 ^ 15) ^ 15 < exp 656 := calc
    ((9797 : ℝ) * 10 ^ 15) ^ 15 < (2.71828 : ℝ) ^ 656 := by
      rw [show 656 = 164 * 4 from rfl, pow_mul]
      norm_num
    _ < exp 1 ^ 656 := by gcongr; linarith [exp_one_gt_d9]
    _ = exp 656 := by rw [← exp_natCast_mul]; norm_num
  have := log_lt_log (by positivity) h
  rw [log_pow, log_exp, Nat.cast_ofNat, mul_comm] at this
  exact (lt_div_iff₀ (by norm_num)).2 this

/-- For `x ≥ 9.6 · 10³⁷`, `√x > 9797 · 10¹⁵` and the width `d = 512 (log √x)² / √x` satisfies
`0 < d ≤ 10⁻¹³`: `(log N)² / N` decreases for `N ≥ e²`, and
`512 (656 / 15)² / (9797 · 10¹⁵) ≤ 10⁻¹³`. -/
private theorem width_le {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x) :
    9797 * 10 ^ 15 < √x ∧ 0 < 512 * log √x ^ 2 / √x ∧
      512 * log √x ^ 2 / √x ≤ 1 / 10 ^ 13 := by
  set B : ℝ := 9797 * 10 ^ 15
  have hB0 : 0 < B := by positivity
  have hB : B < √x := (lt_sqrt hB0.le).2 (by norm_num [B]; linarith)
  have hN : 0 < √x := hB0.trans hB
  have h2B : exp 2 ≤ B := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have hlogN : 0 < log √x := log_pos (by linarith [show (1 : ℝ) < B by norm_num [B]])
  have hanti := log_div_sqrt_antitoneOn (Set.mem_Ici.2 h2B) (Set.mem_Ici.2 (h2B.trans hB.le))
    hB.le
  have key : log √x ^ 2 / √x ≤ log B ^ 2 / B := by
    rw [← sq_sqrt hN.le, ← sq_sqrt hB0.le, ← div_pow, ← div_pow, sq_sqrt hN.le,
      sq_sqrt hB0.le]
    exact pow_le_pow_left₀ (by positivity) hanti 2
  refine ⟨hB, by positivity, ?_⟩
  calc 512 * log √x ^ 2 / √x = 512 * (log √x ^ 2 / √x) := by ring
    _ ≤ 512 * (log B ^ 2 / B) := by gcongr
    _ ≤ 512 * ((656 / 15) ^ 2 / B) := by gcongr; exact log_lt_of_pow.le
    _ ≤ 1 / 10 ^ 13 := by norm_num [B]

/-! ### The exceptional starts of the two bands -/

/-- For `0 < N`, the image of a set `E ⊆ [N / 2, ∞)` under `v ↦ N² / v` has Lebesgue outer
measure at most `4` times that of `E`. The set `E` need not be measurable. -/
theorem volume_image_sq_div_le {N : ℝ} (hN : 0 < N) {E : Set ℝ} (hE : E ⊆ Set.Ici (N / 2)) :
    volume ((fun v : ℝ ↦ N ^ 2 / v) '' E) ≤ 4 * volume E := by
  have hv : ∀ v ∈ E, 0 < v := fun v hv ↦ (half_pos hN).trans_le (hE hv)
  have h := volume_image_le_of_abs_deriv_le (f' := fun v ↦ N ^ 2 * -(v ^ 2)⁻¹) (K := 4)
    (fun v hv' ↦ by
      simpa only [div_eq_mul_inv] using
        ((hasDerivAt_inv (hv v hv').ne').const_mul (N ^ 2)).hasDerivWithinAt)
    fun v hv' ↦ by
      have h2 : N / 2 ≤ v := hE hv'
      rw [mul_neg, abs_neg, abs_of_pos (by have := hv v hv'; positivity), ← div_eq_mul_inv,
        div_le_iff₀ (by have := hv v hv'; positivity)]
      push_cast
      nlinarith
  exact_mod_cast h

/-- If `thetaMoment Y d ≤ (d a / 2)² m` with `1 ≤ a ≤ b ≤ Y` and `0 < d`, then the exceptional
starts of `(a, b]` have measure at most `m`. -/
private theorem volume_exceptionalStarts_le {a b Y d m : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbY : b ≤ Y) (hd : 0 < d) (hJ : thetaMoment Y d ≤ (d * a / 2) ^ 2 * m) :
    volume (exceptionalStarts a b d) ≤ ENNReal.ofReal m := by
  have hfin : volume (exceptionalStarts a b d) ≠ ⊤ :=
    ((measure_mono (exceptionalStarts_subset_Ioc a b d)).trans_lt measure_Ioc_lt_top).ne
  rw [← ofReal_measureReal hfin]
  have hc : 0 < (d * a / 2) ^ 2 := by have := zero_lt_one.trans_le ha; positivity
  refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ hc)
  exact (sq_mul_measureReal_exceptionalStarts_le_thetaMoment ha hab hbY hd.le).trans hJ

/-! ### Counting pairs of primes at a good start -/

/-- Let `N > 9797 · 10¹⁵`, `0 < d ≤ 10⁻¹³` and `d N = 512 (log N)²`. For a start
`t ∈ (3N/2, 2N)`, a prime `p ∈ (t, (1 + d) t]` and a prime `q ∈ (N² / t, (1 + d) N² / t]` satisfy
`N < p ≤ 3N` and `q < N`, the product `p q` is a balanced product above `N²` for `C = 384`, and `t`
is a start at which `(p, q)` occupies both windows. -/
private theorem mem_balancedProducts_of_mem_windows {N d t : ℝ} {p q : ℕ}
    (hN : 9797 * 10 ^ 15 < N) (hd0 : 0 < d) (hd : d ≤ 1 / 10 ^ 13)
    (hdN : d * N = 512 * log N ^ 2) (ht : t ∈ Set.Ioo (3 * N / 2) (2 * N))
    (hp : p.Prime) (htp : t < p) (hpt : (p : ℝ) ≤ (1 + d) * t)
    (hq : q.Prime) (hsq : N ^ 2 / t < q) (hqs : (q : ℝ) ≤ (1 + d) * (N ^ 2 / t)) :
    p ≤ ⌊3 * N⌋₊ ∧ q ≤ ⌊3 * N⌋₊ ∧ N < p ∧ (q : ℝ) < N ∧
      p * q ∈ balancedProducts 384 (N ^ 2) ∧
      t ∈ pairStarts (N ^ 2) (3 * N / 2) (2 * N) (1 + d) p q := by
  obtain ⟨ht₁, ht₂⟩ := ht
  have hN0 : 0 < N := by linarith
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < N ^ 2 / t := by positivity
  have hs₂ : N ^ 2 / t < 2 * N / 3 := by rw [div_lt_iff₀ ht0]; nlinarith
  have hpN : (p : ℝ) < 3 * N := by nlinarith
  have hqN : (q : ℝ) < N := by nlinarith
  have hq0 : (0 : ℝ) < q := hs0.trans hsq
  have hts : t * (N ^ 2 / t) = N ^ 2 := mul_div_cancel₀ _ ht0.ne'
  refine ⟨Nat.le_floor hpN.le, Nat.le_floor (by linarith), by linarith, hqN,
    mem_balancedProducts.2 ⟨?_, ?_, p, q, hp, hq, rfl, ?_⟩,
    (mem_pairStarts (by linarith) hq0 ht0).2 ⟨⟨ht₁.le, ht₂.le⟩, htp, hpt, hsq, ?_⟩⟩
  · push_cast
    rw [← hts]
    exact mul_lt_mul'' htp hsq ht0.le hs0.le
  · have hlog : 384 * √(N ^ 2) * log (N ^ 2) ^ 2 = 3 * N * (d * N) := by
      rw [sqrt_sq hN0.le, log_pow, hdN]
      push_cast
      ring
    push_cast
    rw [hlog]
    nlinarith [mul_pos hd0 (mul_pos hN0 hN0)]
  · have hs₁ : N / 2 < N ^ 2 / t := by rw [lt_div_iff₀ ht0]; nlinarith
    rw [sqrt_sq hN0.le]
    exact ⟨hs₁.trans hsq, hqN, by linarith, hpN⟩
  · rwa [mul_div_assoc]

/-- Under the hypotheses of `mem_balancedProducts_of_mem_windows`, at a start `t ∈ (3N/2, 2N)`
that is not exceptional for the band `(3N/2, 2N]` and whose reciprocal start `N² / t` is not
exceptional for the band `(N/2, 2N/3]`, the two windows `(t, (1 + d) t]` and
`(N² / t, (1 + d) N² / t]` contain at least `3 d N / (8 log N)` and `d N / (4 log N)` primes, so
the product of the two prime counts is at least `48 d N`. -/
private theorem mul_le_card_mul_card {N d t : ℝ} (hN : 9797 * 10 ^ 15 < N) (hd0 : 0 < d)
    (hd : d ≤ 1 / 10 ^ 13) (hdN : d * N = 512 * log N ^ 2)
    (ht : t ∈ Set.Ioo (3 * N / 2) (2 * N)) (ht₁ : t ∉ exceptionalStarts (3 * N / 2) (2 * N) d)
    (ht₂ : N ^ 2 / t ∉ exceptionalStarts (N / 2) (2 * N / 3) d) :
    48 * d * N ≤ (#{p ∈ Ioc ⌊t⌋₊ ⌊(1 + d) * t⌋₊ | p.Prime} *
      #{q ∈ Ioc ⌊N ^ 2 / t⌋₊ ⌊(1 + d) * (N ^ 2 / t)⌋₊ | q.Prime} : ℕ) := by
  obtain ⟨htl, htr⟩ := ht
  have ht0 : 0 < t := by linarith
  have hL : 0 < log N := log_pos (by linarith)
  have hs₁ : N / 2 < N ^ 2 / t := by rw [lt_div_iff₀ ht0]; nlinarith
  have hs₂ : N ^ 2 / t < 2 * N / 3 := by rw [div_lt_iff₀ ht0]; nlinarith
  simp only [mem_exceptionalStarts, Set.mem_Ioc, not_and, not_lt] at ht₁ ht₂
  have hP : 3 * d * N / (8 * log N) ≤ #{p ∈ Ioc ⌊t⌋₊ ⌊(1 + d) * t⌋₊ | p.Prime} := by
    refine le_trans ?_ (theta_sub_theta_div_log_le_card (B := N ^ 2) (by nlinarith)
      (by nlinarith))
    rw [log_pow, Nat.cast_ofNat, show 8 * log N = 4 * (2 * log N) by ring, ← div_div]
    gcongr
    nlinarith [ht₁ ⟨htl, htr.le⟩]
  have hQ : d * N / (4 * log N) ≤ #{q ∈ Ioc ⌊N ^ 2 / t⌋₊ ⌊(1 + d) * (N ^ 2 / t)⌋₊ | q.Prime} := by
    refine le_trans ?_ (theta_sub_theta_div_log_le_card (B := N) (by nlinarith) (by linarith))
    rw [← div_div]
    gcongr
    nlinarith [ht₂ ⟨hs₁, hs₂.le⟩]
  calc 48 * d * N = 3 * d * N / (8 * log N) * (d * N / (4 * log N)) := by
        rw [div_mul_div_comm, eq_div_iff (by positivity)]
        linear_combination (-(3 * d * N)) * hdN
    _ ≤ _ := by push_cast; exact mul_le_mul hP hQ (by positivity) (Nat.cast_nonneg _)

/-! ### Integrating over the starts -/

/-- Products `p q` of primes with `q < N < p` determine `(p, q)`. -/
private theorem injOn_mul_of_lt_lt (N : ℝ) :
    Set.InjOn (fun i : ℕ × ℕ ↦ i.1 * i.2)
      {i | i.1.Prime ∧ i.2.Prime ∧ N < i.1 ∧ (i.2 : ℝ) < N} := by
  rintro i ⟨hi₁, -, hiN, -⟩ j ⟨hj₁, hj₂, -, hj₂N⟩ (hij : i.1 * i.2 = j.1 * j.2)
  have h₁ : i.1 = j.1 := by
    rcases hi₁.dvd_mul.1 (hij ▸ dvd_mul_right i.1 i.2) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hi₁ hj₁).1 h
    · rw [(Nat.prime_dvd_prime_iff_eq hi₁ hj₂).1 h] at hiN
      exact absurd (hiN.trans hj₂N) (lt_irrefl _)
  rw [h₁] at hij
  exact Prod.ext h₁ (Nat.eq_of_mul_eq_mul_left hj₁.pos hij)

/-- If the exceptional starts of the bands `(3N/2, 2N]` and `(N/2, 2N/3]` have measure at most
`N / 24` each, then the starts `t ∈ (3N/2, 2N)` outside the first set whose reciprocal start
`N² / t` lies outside the second have measure at least `N / 2 - N / 24 - 4 N / 24 = 7 N / 24`. -/
private theorem ofReal_le_volume_goodStarts {N d : ℝ} (hN0 : 0 < N)
    (hE₁ : volume (exceptionalStarts (3 * N / 2) (2 * N) d) ≤ ENNReal.ofReal (N / 24))
    (hE₂ : volume (exceptionalStarts (N / 2) (2 * N / 3) d) ≤ ENNReal.ofReal (N / 24)) :
    ENNReal.ofReal (7 * N / 24) ≤ volume (Set.Ioo (3 * N / 2) (2 * N) \
      (exceptionalStarts (3 * N / 2) (2 * N) d ∪
        (fun v ↦ N ^ 2 / v) '' exceptionalStarts (N / 2) (2 * N / 3) d)) := by
  have hF := volume_image_sq_div_le hN0 (E := exceptionalStarts (N / 2) (2 * N / 3) d)
    ((exceptionalStarts_subset_Ioc _ _ _).trans
      (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self))
  calc ENNReal.ofReal (7 * N / 24)
      = ENNReal.ofReal (2 * N - 3 * N / 2) - (ENNReal.ofReal (N / 24) +
          4 * ENNReal.ofReal (N / 24)) := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_sub _ (by positivity)]
        ring_nf
    _ ≤ _ - _ := by
        rw [Real.volume_Ioo]
        gcongr
        exact (measure_union_le _ _).trans (add_le_add hE₁ (hF.trans (by gcongr)))
    _ ≤ _ := le_measure_sdiff

/-- For `N > 9797 · 10¹⁵`, `0 < d ≤ 10⁻¹³` and `d N = 512 (log N)²`, if the exceptional starts of
the bands `(3N/2, 2N]` and `(N/2, 2N/3]` have measure at most `N / 24` each, then there are at
least `7 N` balanced products above `N²` for `C = 384`. -/
private theorem seven_mul_le_card_balancedProducts {N d : ℝ} (hN : 9797 * 10 ^ 15 < N)
    (hd0 : 0 < d) (hd : d ≤ 1 / 10 ^ 13) (hdN : d * N = 512 * log N ^ 2)
    (hE₁ : volume (exceptionalStarts (3 * N / 2) (2 * N) d) ≤ ENNReal.ofReal (N / 24))
    (hE₂ : volume (exceptionalStarts (N / 2) (2 * N / 3) d) ≤ ENNReal.ofReal (N / 24)) :
    7 * N ≤ #(balancedProducts 384 (N ^ 2)) := by
  classical
  have hN0 : 0 < N := by linarith
  -- the pairs of primes counted, and the integrand counting the pairs seen from a start
  set S := {i ∈ Iic ⌊3 * N⌋₊ ×ˢ Iic ⌊3 * N⌋₊ | i.1.Prime ∧ i.2.Prime ∧ N < i.1 ∧
    (i.2 : ℝ) < N ∧ i.1 * i.2 ∈ balancedProducts 384 (N ^ 2)}
  set f : ℝ → ℝ≥0∞ := fun t ↦
    ∑ i ∈ S, (pairStarts (N ^ 2) (3 * N / 2) (2 * N) (1 + d) i.1 i.2).indicator 1 t
  have hf : Measurable f :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_one.indicator (measurableSet_pairStarts ..)
  have hS : #S ≤ #(balancedProducts 384 (N ^ 2)) :=
    card_le_card_of_injOn (fun i ↦ i.1 * i.2) (fun i hi ↦ (mem_filter.1 hi).2.2.2.2.2)
      ((injOn_mul_of_lt_lt N).mono fun i hi ↦ by
        obtain ⟨-, h₁, h₂, h₃, h₄, -⟩ := mem_filter.1 hi
        exact ⟨h₁, h₂, h₃, h₄⟩)
  -- each good start sees at least `48 d N` pairs
  have hGf : Set.Ioo (3 * N / 2) (2 * N) \ (exceptionalStarts (3 * N / 2) (2 * N) d ∪
      (fun v ↦ N ^ 2 / v) '' exceptionalStarts (N / 2) (2 * N / 3) d) ⊆
      {t | ENNReal.ofReal (48 * d * N) ≤ f t} := by
    rintro t ⟨ht, htE⟩
    simp only [Set.mem_union, Set.mem_image, not_or, not_exists, not_and] at htE
    have ht₂ : N ^ 2 / t ∉ exceptionalStarts (N / 2) (2 * N / 3) d := fun h ↦
      htE.2 _ h (div_div_cancel₀ (by have := ht.1; positivity))
    have hcard := mul_le_card_mul_card hN hd0 hd hdN ht htE.1 ht₂
    have ht0 : 0 ≤ t := by have := ht.1; linarith
    simp only [Set.mem_ofPred_eq, f, Set.indicator_apply, Pi.one_apply, sum_boole]
    refine (ENNReal.ofReal_le_ofReal hcard).trans ?_
    rw [ENNReal.ofReal_natCast, Nat.cast_le, ← card_product]
    refine card_le_card fun i hi ↦ ?_
    obtain ⟨hp, hq⟩ := mem_product.1 hi
    obtain ⟨hp, hpp⟩ := mem_filter.1 hp
    obtain ⟨hq, hqp⟩ := mem_filter.1 hq
    rw [mem_Ioc, Nat.floor_lt ht0, Nat.le_floor_iff (by positivity)] at hp
    rw [mem_Ioc, Nat.floor_lt (by positivity), Nat.le_floor_iff (by positivity)] at hq
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      mem_balancedProducts_of_mem_windows hN hd0 hd hdN ht hpp hp.1 hp.2 hqp hq.1 hq.2
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨mem_Iic.2 h₁, mem_Iic.2 h₂⟩,
      hpp, hqp, h₃, h₄, h₅⟩, h₆⟩
  -- Markov's inequality against the bound `#S · 2 d N` for the integral of `f`
  have key : ENNReal.ofReal (48 * d * N) * ENNReal.ofReal (7 * N / 24) ≤
      #S * ENNReal.ofReal (d * (2 * N)) :=
    calc _ ≤ ENNReal.ofReal (48 * d * N) * volume {t | ENNReal.ofReal (48 * d * N) ≤ f t} :=
          by gcongr; exact (ofReal_le_volume_goodStarts hN0 hE₁ hE₂).trans (measure_mono hGf)
      _ ≤ ∫⁻ t, f t := mul_meas_ge_le_lintegral hf _
      _ ≤ _ := lintegral_sum_indicator_pairStarts_le _ _ _ d S _ _ hd0.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (by positivity))] at key
  have h7 : 7 * N ≤ #S :=
    le_of_mul_le_mul_right (by linarith [key]) (by positivity : 0 < d * (2 * N))
  exact h7.trans (by exact_mod_cast hS)

/-! ### The two-scale and global bounds -/

/-- **Henriksson's two-scale bound.** Let `x ≥ 9.6 · 10³⁷`, `N = √x` and
`d = 512 (log N)² / N`, and assume `thetaMoment Y d ≤ 3 d Y² (log N)²` for `Y = 2 N` and
`Y = 2 N / 3`. Then there are at least `7 √x` integers `n ∈ (x, x + 384 √x (log x)²)` of the form
`n = p q` with primes `√x / 2 < q < √x < p < 3 √x`. -/
theorem mul_sqrt_le_card_balancedProducts_of_thetaMoment_le {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x)
    (h : ∀ Y ∈ ({2 * √x, 2 * √x / 3} : Set ℝ),
      thetaMoment Y (512 * log √x ^ 2 / √x) ≤ 3 * (512 * log √x ^ 2 / √x) * Y ^ 2 * log √x ^ 2) :
    7 * √x ≤ #(balancedProducts 384 x) := by
  obtain ⟨hN, hd0, hd⟩ := width_le hx
  have hx0 : 0 ≤ x := by linarith
  set N := √x with hN_def
  set d := 512 * log N ^ 2 / N
  have hN0 : 0 < N := by linarith
  have hdN : d * N = 512 * log N ^ 2 := div_mul_cancel₀ _ hN0.ne'
  have hE₁ := volume_exceptionalStarts_le (a := 3 * N / 2) (b := 2 * N) (m := N / 24)
    (by linarith) (by linarith) le_rfl hd0
    ((h _ (by simp)).trans_eq (by linear_combination (-(3 * d * N ^ 2 / 128)) * hdN))
  have hE₂ := volume_exceptionalStarts_le (a := N / 2) (b := 2 * N / 3) (m := N / 24)
    (by linarith) (by linarith) le_rfl hd0
    ((h _ (by simp)).trans_eq (by linear_combination (-(d * N ^ 2 / 384)) * hdN))
  have := seven_mul_le_card_balancedProducts hN hd0 hd hdN hE₁ hE₂
  rwa [hN_def, sq_sqrt hx0] at this

/-- **Henriksson's two-scale bound for the least prime factors.** Under the hypotheses of
`mul_sqrt_le_card_balancedProducts_of_thetaMoment_le`, the sum of `minFac n / n` over the
balanced products `n` is at least `7 / 3`. -/
theorem le_sum_minFac_div_balancedProducts_of_thetaMoment_le {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x)
    (h : ∀ Y ∈ ({2 * √x, 2 * √x / 3} : Set ℝ),
      thetaMoment Y (512 * log √x ^ 2 / √x) ≤ 3 * (512 * log √x ^ 2 / √x) * Y ^ 2 * log √x ^ 2) :
    7 / 3 ≤ ∑ n ∈ balancedProducts 384 x, (n.minFac : ℝ) / n := by
  have hN := (width_le hx).1
  refine le_trans ?_ (card_div_le_sum_minFac_div_balancedProducts 384 x)
  rw [le_div_iff₀ (by linarith)]
  linarith [mul_sqrt_le_card_balancedProducts_of_thetaMoment_le hx h]

/-- The global estimate `thetaMoment Y d ≤ 2.5571 d Y² (log (2.0001 / d))²` for `Y ≥ 10¹³` and
`0 < d ≤ 10⁻¹³`, which Chirre and Hagen prove under the Riemann hypothesis, gives the hypotheses of
`mul_sqrt_le_card_balancedProducts_of_thetaMoment_le` at every `x ≥ 9.6 · 10³⁷`. -/
private theorem thetaMoment_le_of_forall {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x)
    (h : ∀ Y d : ℝ, 10 ^ 13 ≤ Y → 0 < d → d ≤ 1 / 10 ^ 13 →
      thetaMoment Y d ≤ 2.5571 * d * Y ^ 2 * log (2.0001 / d) ^ 2) :
    ∀ Y ∈ ({2 * √x, 2 * √x / 3} : Set ℝ),
      thetaMoment Y (512 * log √x ^ 2 / √x) ≤ 3 * (512 * log √x ^ 2 / √x) * Y ^ 2 * log √x ^ 2 := by
  obtain ⟨hN, hd0, hd⟩ := width_le hx
  set N := √x
  set d := 512 * log N ^ 2 / N
  have hN0 : 0 < N := by linarith
  have hL : 1 ≤ log N := by
    rw [le_log_iff_exp_le hN0]
    linarith [exp_one_lt_d9]
  have hdN : d * N = 512 * log N ^ 2 := div_mul_cancel₀ _ hN0.ne'
  -- `1 ≤ 2.0001 / d ≤ N`, so `0 ≤ log (2.0001 / d) ≤ log N`
  have hlog₀ : 0 ≤ log (2.0001 / d) :=
    log_nonneg ((one_le_div hd0).2 (hd.trans (by norm_num)))
  have hlog₁ : log (2.0001 / d) ≤ log N :=
    log_le_log (by positivity) ((div_le_iff₀ hd0).2 (by nlinarith))
  intro Y hY
  have hY : 10 ^ 13 ≤ Y := by
    rcases hY with rfl | rfl <;> linarith
  refine (h Y d hY hd0 hd).trans ?_
  have := pow_le_pow_left₀ hlog₀ hlog₁ 2
  have hdY : 0 ≤ d * Y ^ 2 := by positivity
  nlinarith

/-- **Balanced products under the global moment estimate.** If
`thetaMoment Y d ≤ 2.5571 d Y² (log (2.0001 / d))²` for all `Y ≥ 10¹³` and `0 < d ≤ 10⁻¹³`, as
Chirre and Hagen prove under the Riemann hypothesis, then for every `x ≥ 9.6 · 10³⁷` there are at
least `7 √x` integers `n ∈ (x, x + 384 √x (log x)²)` of the form `n = p q` with primes
`√x / 2 < q < √x < p < 3 √x`. -/
theorem mul_sqrt_le_card_balancedProducts_of_forall_thetaMoment_le
    (h : ∀ Y d : ℝ, 10 ^ 13 ≤ Y → 0 < d → d ≤ 1 / 10 ^ 13 →
      thetaMoment Y d ≤ 2.5571 * d * Y ^ 2 * log (2.0001 / d) ^ 2)
    {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x) :
    7 * √x ≤ #(balancedProducts 384 x) :=
  mul_sqrt_le_card_balancedProducts_of_thetaMoment_le hx (thetaMoment_le_of_forall hx h)

/-- **Least prime factors of balanced products under the global moment estimate.** Under the
hypothesis of `mul_sqrt_le_card_balancedProducts_of_forall_thetaMoment_le`, for every
`x ≥ 9.6 · 10³⁷` the sum of `minFac n / n` over the balanced products `n` is at least `7 / 3`. -/
theorem le_sum_minFac_div_balancedProducts_of_forall_thetaMoment_le
    (h : ∀ Y d : ℝ, 10 ^ 13 ≤ Y → 0 < d → d ≤ 1 / 10 ^ 13 →
      thetaMoment Y d ≤ 2.5571 * d * Y ^ 2 * log (2.0001 / d) ^ 2)
    {x : ℝ} (hx : 96 * 10 ^ 36 ≤ x) :
    7 / 3 ≤ ∑ n ∈ balancedProducts 384 x, (n.minFac : ℝ) / n :=
  le_sum_minFac_div_balancedProducts_of_thetaMoment_le hx (thetaMoment_le_of_forall hx h)

end TauCeti
