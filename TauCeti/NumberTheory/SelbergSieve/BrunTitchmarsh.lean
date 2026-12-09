/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.ResidueClass
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SelbergSieve.CoprimeDiagonal
import TauCeti.NumberTheory.SelbergSieve.Prime.Interval
import TauCeti.NumberTheory.SelbergSieve.Prime.Progression

/-!
# The Selberg upper bound for primes in intervals and in arithmetic progressions

Selberg's sieve applied to the integers in `(x, x + y]`, sifted by the primes at most `z`,
bounds the number of primes in a short interval:

`π(x + y) - π(x) ≤ y / log z + z² (1 + 2 log z)² + z + 1`

for every real `x`, every `y ≥ 0` and every `z > 1`. The main term comes from the diagonal
mass `G(z) ≥ log z`; the error terms bound the absolute remainder `∑_{d < z²} 3^ω(d) |r_d|`
and count the primes at most `z`, which the sieve removes. With `z = √y / (log y)³` this
gives the Brun–Titchmarsh bound in intervals,

`π(x + y) - π(x) ≤ 2y / log y + C y log log (3y) / (log y)²`

for all real `x` and `y > 1`, with an absolute constant `C`. The constant comes from an
asymptotic comparison of `log log y` with `log y` and is not made explicit.

The same argument for the sieve of an arithmetic progression
(`BoundingSieve.primeProgression`), with the diagonal mass bounded below by `(φ(k) / k) log z`
(`BoundingSieve.totient_div_mul_log_le_diagonalMass`) and remainders at most `2`, gives

`π(x; k, a) ≤ x / (φ(k) log z) + 2 z² (1 + 2 log z)² + z`

for every modulus `k`, every `x ≥ 0` and every `z > 1` (for `k = 0` it is trivial). With the
cutoff
`z = (x / k) ^ (1 / 3)` this is the Brun–Titchmarsh bound

`π(x; k, a) ≤ C x / (φ(k) log (x / k))` for `k ≥ 1` and `x > k`,

with an absolute constant `C`; the class `a` need not be reduced. The range cannot include
`x = k`: there `log (x / k) = 0`, so the right side is `0`, while `π(2; 2, 0) = 1`. The value
`C = 906` given by the proof comes from this choice of cutoff, made to keep the explicit estimate
short: the main term at the cutoff `(x / k) ^ θ` has coefficient `1 / θ`, and the displayed
inequality with a cutoff closer to `(x / k) ^ (1 / 2)` gives a coefficient closer to `2`, which is
not claimed here.

## Main results

* `TauCeti.primeCountAP_le_div_log_add`: the bound for a progression at an arbitrary sieving
  level `z > 1`, for every modulus `k`.
* `TauCeti.exists_primeCountAP_le_mul_div_totient_mul_log`: the Brun–Titchmarsh bound for `k ≥ 1`
  and `x > k`, for a class in `ZMod k`.
* `TauCeti.exists_card_primesLE_filter_modEq_le_mul_div_totient_mul_log`: the same bound for the
  number of primes `p ≤ x` with `p ≡ a (mod k)`, `a` a natural number.
* `TauCeti.primeCounting_floor_add_sub_le_div_log_add`: the bound at an arbitrary sieving
  level `z > 1`.
* `TauCeti.exists_primeCounting_floor_add_sub_le_two_mul_div_log_add`: the Brun–Titchmarsh bound
  in intervals of length `y > 1`, uniformly in the position `x`.
* `TauCeti.exists_primeCounting_floor_add_sub_le_mul_div_log`: the bound `C y / log y`, without
  the secondary term, for all real `x` and `y > 1`.

## References

* D. R. Heath-Brown, *Lectures on sieves*, arXiv:math/0209360, §3: the first application of
  Corollary 3.1 and estimate (3.3) for intervals, and the second application with estimates
  (3.5)–(3.6) for progressions.
* Arend Mellendijk, PNT+, `BrunTitchmarsh.lean`, the same sieve for primes in an interval:
  https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/7c7892801a0937aa6925e531a5e2c105bd20690b/PrimeNumberTheoremAnd/BrunTitchmarsh.lean
-/

public section

open Finset Real
open scoped ArithmeticFunction.omega

namespace TauCeti

/-- **Selberg's sieve for primes in an interval.** For every real `x`, every `y ≥ 0` and every
sieving level `z > 1`, the number of primes in `(x, x + y]` is at most
`y / log z + z² (1 + 2 log z)² + z + 1`. -/
theorem primeCounting_floor_add_sub_le_div_log_add (x y : ℝ) {z : ℝ} (hy : 0 ≤ y)
    (hz : 1 < z) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤
      y / Real.log z + z ^ 2 * (1 + 2 * Real.log z) ^ 2 + (z + 1) := by
  refine (Nat.primeCounting_floor_add_sub_le_max x y).trans ?_
  set x' := max x 0
  have hx' : 0 ≤ x' := le_max_right x 0
  set s := BoundingSieve.primeInterval x' y z
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hG : Real.log z ≤ s.diagonalMass z := by
    have h := s.totient_div_mul_log_le_diagonalMass 1 (z := z) (by linarith)
      (fun p hp hpz _ ↦ ?_) (fun p _ _ _ ↦ ?_)
    · rwa [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    · rw [BoundingSieve.primeInterval_prodPrimes, hp.dvd_primorial_iff]
      exact Nat.le_floor hpz.le
    · rw [BoundingSieve.primeInterval_nu_apply]
  have hπ : (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ z + 1 :=
    calc (Nat.primeCounting ⌊z⌋₊ : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast Nat.primeCounting_le_self _
      _ ≤ z + 1 := by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ z)]
  rw [← Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_mono (by linarith : x' ≤ x' + y)))]
  calc _ ≤ s.siftedSum + Nat.primeCounting ⌊z⌋₊ :=
        BoundingSieve.primeCounting_sub_le_primeInterval x' y z
    _ ≤ (s.totalMass / s.diagonalMass z +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2),
            (3 : ℝ) ^ ω d * |s.rem d|) + (z + 1) := by
        gcongr
        exact s.siftedSum_le_totalMass_div_diagonalMass_add_sum_three_pow hz
    _ ≤ y / Real.log z + z ^ 2 * (1 + 2 * Real.log z) ^ 2 + (z + 1) := by
        rw [BoundingSieve.primeInterval_totalMass]
        gcongr
        exact (s.sum_three_pow_mul_abs_rem_le_mul zero_le_one fun d _ ↦
          (BoundingSieve.abs_rem_primeInterval_lt_one x' y z hx' hy d).le).trans_eq (one_mul _)

/-- With `L = log y`, `a = log L ≥ 1` and `12 a ≤ L`, the sieving level `z = √y / L³` makes the
bound of `primeCounting_floor_add_sub_le_div_log_add` at most `2y / L + 30 y a / L²`. -/
private theorem primeCounting_floor_add_sub_le_of_log_le (x y : ℝ) (hy : 0 < y)
    (ha : 1 ≤ Real.log (Real.log y))
    (hL : 12 * Real.log (Real.log y) ≤ Real.log y) :
    (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤
      2 * y / Real.log y + 30 * y * Real.log (Real.log y) / Real.log y ^ 2 := by
  set L := Real.log y
  set a := Real.log L
  have hL0 : 0 < L := by linarith
  -- The sieving level `z = exp (L / 2 - 3a) = √y / L³`, and `E = y / L² = exp (L - 2a)`.
  have hyexp : Real.exp L = y := Real.exp_log hy
  have hLexp : Real.exp a = L := Real.exp_log hL0
  have hL2 : L ^ 2 = Real.exp (2 * a) := by
    rw [← hLexp, ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hE : y / L ^ 2 = Real.exp (L - 2 * a) := by
    rw [Real.exp_sub, hyexp, show 2 * a = a + a by ring, Real.exp_add, hLexp, sq]
  have hz : 1 < Real.exp (L / 2 - 3 * a) := Real.one_lt_exp_iff.mpr (by linarith)
  have hE1 : 1 ≤ Real.exp (L - 2 * a) := Real.one_le_exp (by linarith)
  refine (primeCounting_floor_add_sub_le_div_log_add x y hy.le hz).trans ?_
  rw [Real.log_exp]
  -- Main term: `y / (L / 2 - 3a) ≤ 2y / L + 24 a E`.
  have hmain : y / (L / 2 - 3 * a) ≤ 2 * y / L + 24 * a * (y / L ^ 2) := by
    rw [show 2 * y / L + 24 * a * (y / L ^ 2) = (2 * y * L + 24 * a * y) / L ^ 2 by
      field_simp, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a) hy.le)
      (sub_nonneg.mpr hL)]
  -- Remainder: `z² (1 + 2 log z)² ≤ 4 L² exp (L - 6a) = 4 exp (L - 4a) ≤ 4 a E`.
  have hrem : Real.exp (L / 2 - 3 * a) ^ 2 * (1 + 2 * (L / 2 - 3 * a)) ^ 2 ≤
      4 * a * (y / L ^ 2) := by
    have hsq : (1 + 2 * (L / 2 - 3 * a)) ^ 2 ≤ (2 * L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ ≤ Real.exp (L / 2 - 3 * a) ^ 2 * (2 * L) ^ 2 := by gcongr
      _ = 4 * (Real.exp (L / 2 - 3 * a) ^ 2 * L ^ 2) := by ring
      _ = 4 * Real.exp (L - 4 * a) := by
        rw [hL2, ← Real.exp_natCast_mul, ← Real.exp_add]
        ring_nf
      _ ≤ 4 * Real.exp (L - 2 * a) := by gcongr; linarith
      _ ≤ 4 * a * (y / L ^ 2) := by
        rw [hE, mul_assoc]
        gcongr
        exact le_mul_of_one_le_left (by positivity) ha
  -- Small primes: `z + 1 ≤ 2E ≤ 2 a E`, since `z ≤ E` and `1 ≤ E`.
  have hsmall : Real.exp (L / 2 - 3 * a) + 1 ≤ 2 * a * (y / L ^ 2) := by
    have hzE : Real.exp (L / 2 - 3 * a) ≤ Real.exp (L - 2 * a) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hE]
    nlinarith
  calc _ ≤ 2 * y / L + 24 * a * (y / L ^ 2) + 4 * a * (y / L ^ 2) +
        2 * a * (y / L ^ 2) := by gcongr
    _ = 2 * y / L + 30 * y * a / L ^ 2 := by ring

/-- **Brun–Titchmarsh in intervals.** There is an absolute constant `C` such that for every
real `x` and every `y > 1`, the interval `(x, x + y]` contains at most
`2y / log y + C y log log (3y) / (log y)²` primes. -/
theorem exists_primeCounting_floor_add_sub_le_two_mul_div_log_add :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 < y →
      (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤
        2 * y / Real.log y + C * y * Real.log (Real.log (3 * y)) / Real.log y ^ 2 := by
  -- Above some `L₀`, the level `z = √y / (log y)³` is admissible.
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 1 ≤ Real.log L ∧ 12 * Real.log L ≤ L := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 12 by norm_num),
      Filter.eventually_gt_atTop 0] with L h1 h2 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), id,
      abs_of_pos h3] at h2
    exact ⟨h1, by linarith⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  have hℓ₀ : 0 < Real.log (Real.log 3) := Real.log_pos <| by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  refine ⟨30 + 2 * L₀ ^ 2 / Real.log (Real.log 3), by positivity, fun x y hy ↦ ?_⟩
  have hL0 : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog3 : Real.log y ≤ Real.log (3 * y) := Real.log_le_log (by linarith) (by linarith)
  have hℓ : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * y)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  rcases le_or_gt L₀ (Real.log y) with hL | hL
  · obtain ⟨h1, h12⟩ := hL₀ _ hL
    refine (primeCounting_floor_add_sub_le_of_log_le x y (by linarith) h1 h12).trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  -- Below `L₀`, the trivial bound `y + 1 ≤ 2y` suffices.
  · have hC : 2 * Real.log y ^ 2 ≤
        (30 + 2 * L₀ ^ 2 / Real.log (Real.log 3)) * Real.log (Real.log (3 * y)) :=
      calc 2 * Real.log y ^ 2 ≤ 2 * L₀ ^ 2 := by gcongr
        _ = 2 * L₀ ^ 2 / Real.log (Real.log 3) * Real.log (Real.log 3) := by field_simp
        _ ≤ 2 * L₀ ^ 2 / Real.log (Real.log 3) * Real.log (Real.log (3 * y)) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num))
          (hℓ₀.le.trans hℓ)
    calc _ ≤ y + 1 := Nat.primeCounting_floor_add_sub_le_add_one x (by linarith)
      _ ≤ 2 * y := by linarith
      _ ≤ (30 + 2 * L₀ ^ 2 / Real.log (Real.log 3)) * y * Real.log (Real.log (3 * y)) /
          Real.log y ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hC (by linarith : (0 : ℝ) ≤ y)]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- **Brun–Titchmarsh in intervals, without the secondary term.** There is an absolute constant
`C` such that for every real `x` and every `y > 1`, the interval `(x, x + y]` contains at most
`C y / log y` primes. -/
theorem exists_primeCounting_floor_add_sub_le_mul_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 < y →
      (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊ ≤ C * y / Real.log y := by
  obtain ⟨C, hC, h⟩ := exists_primeCounting_floor_add_sub_le_two_mul_div_log_add
  refine ⟨2 + 2 * C, by positivity, fun x y hy ↦ ?_⟩
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos hy
  -- For `y < 2` use the trivial bound `y + 1`; for `y ≥ 2` the secondary term is absorbed,
  -- since `log log (3 y) ≤ 2 log y`.
  rcases lt_or_ge y 2 with hy2 | hy2
  · rw [le_div_iff₀ hL]
    calc ((Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊) * Real.log y
        ≤ (y + 1) * (y - 1) :=
          mul_le_mul (Nat.primeCounting_floor_add_sub_le_add_one x hy0.le)
            (Real.log_le_sub_one_of_pos hy0) hL.le (by linarith)
      _ ≤ 2 * y := by nlinarith
      _ ≤ (2 + 2 * C) * y := by nlinarith
  have h3 : Real.log (3 * y) = Real.log 3 + Real.log y := Real.log_mul (by norm_num) hy0.ne'
  have h32 : Real.log 3 - Real.log 2 ≤ 1 / 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have hL2 : Real.log 2 ≤ Real.log y := Real.log_le_log two_pos hy2
  have hpos : 0 < Real.log (3 * y) := Real.log_pos (by linarith)
  have hLL : Real.log (Real.log (3 * y)) ≤ 2 * Real.log y := by
    linarith [Real.log_le_sub_one_of_pos hpos, Real.log_pos one_lt_two]
  calc (Nat.primeCounting ⌊x + y⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊
      ≤ 2 * y / Real.log y + C * y * Real.log (Real.log (3 * y)) / Real.log y ^ 2 := h x y hy
    _ ≤ 2 * y / Real.log y + C * y * (2 * Real.log y) / Real.log y ^ 2 := by gcongr
    _ = (2 + 2 * C) * y / Real.log y := by
        field_simp

/-- **Selberg's sieve for primes in an arithmetic progression.** For every modulus `k`, every
residue class `a` modulo `k`, every real `x ≥ 0` and every sieving level `z > 1`,
`π(x; k, a) ≤ x / (φ(k) log z) + 2 z² (1 + 2 log z)² + z`. For `k = 0` the class is an integer,
at most one prime is counted, and the main term is `0`. -/
theorem primeCountAP_le_div_log_add (k : ℕ) (a : ZMod k) {x z : ℝ} (hx : 0 ≤ x)
    (hz : 1 < z) :
    (Chebyshev.primeCountAP k a x : ℝ) ≤
      x / (k.totient * Real.log z) + 2 * (z ^ 2 * (1 + 2 * Real.log z) ^ 2) + z := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hcard : Chebyshev.primeCountAP 0 a x ≤ 1 := by
      rw [Chebyshev.primeCountAP_def]
      exact card_le_one.2 fun p hp q hq ↦ Nat.cast_injective (R := ZMod 0)
        ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
    have h1 : (Chebyshev.primeCountAP 0 a x : ℝ) ≤ 1 := by exact_mod_cast hcard
    have h2 : 0 ≤ 2 * (z ^ 2 * (1 + 2 * Real.log z) ^ 2) := by positivity
    rw [Nat.totient_zero, Nat.cast_zero, zero_mul, div_zero]
    linarith
  have : NeZero k := ⟨hk⟩
  set s := BoundingSieve.primeProgression k a.val x z
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hφ : (0 : ℝ) < k.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hk))
  have hlog : 0 < Real.log z := Real.log_pos hz
  have hcount : (Chebyshev.primeCountAP k a x : ℝ) =
      #((Nat.primesLE ⌊x⌋₊).filter (· ≡ a.val [MOD k])) := by
    rw [← Chebyshev.primeCountAP_natCast, ZMod.natCast_zmod_val]
  have hG : (k.totient : ℝ) / k * Real.log z ≤ s.diagonalMass z :=
    s.totient_div_mul_log_le_diagonalMass k (by linarith)
      (fun p hp hpz hpk ↦ (BoundingSieve.prime_dvd_primeProgression_prodPrimes_iff hp).2
        ⟨Nat.le_floor hpz.le, hpk⟩)
      fun p _ _ _ ↦ by rw [BoundingSieve.primeProgression_nu_apply]
  have hmain : s.totalMass / s.diagonalMass z ≤ x / (k.totient * Real.log z) := by
    rw [BoundingSieve.primeProgression_totalMass]
    calc x / k / s.diagonalMass z ≤ x / k / ((k.totient : ℝ) / k * Real.log z) :=
          div_le_div_of_nonneg_left (div_nonneg hx hk0.le)
            (mul_pos (div_pos hφ hk0) hlog) hG
      _ = x / (k.totient * Real.log z) := by
          field_simp
  calc (Chebyshev.primeCountAP k a x : ℝ) ≤ s.siftedSum + ⌊z⌋₊ :=
        hcount ▸ BoundingSieve.card_primesLE_filter_modEq_le_siftedSum_primeProgression_add
    _ ≤ (s.totalMass / s.diagonalMass z +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < z ^ 2),
            (3 : ℝ) ^ ω d * |s.rem d|) + z :=
        add_le_add (s.siftedSum_le_totalMass_div_diagonalMass_add_sum_three_pow hz)
          (Nat.floor_le (by linarith))
    _ ≤ x / (k.totient * Real.log z) + 2 * (z ^ 2 * (1 + 2 * Real.log z) ^ 2) + z :=
        add_le_add_left (add_le_add hmain
          (s.sum_three_pow_mul_abs_rem_le_mul zero_le_two fun d hd ↦
            BoundingSieve.abs_rem_primeProgression_le hx
              (BoundingSieve.coprime_of_dvd_primeProgression_prodPrimes
                (Nat.dvd_of_mem_divisors (mem_filter.1 hd).1)))) z

/-- With `E = exp (L / 3)` and `L > 0`, the remainder and small-prime terms of the level
`z = E` are at most `903 exp L / L`: `L (1 + 2 L / 3)² ≤ 450 E` and `E L ≤ 3 E²`. -/
private theorem two_mul_exp_sq_mul_add_exp_le {L : ℝ} (hL : 0 < L) :
    2 * (Real.exp (L / 3) ^ 2 * (1 + 2 * (L / 3)) ^ 2) + Real.exp (L / 3) ≤
      903 * (Real.exp L / L) := by
  set E := Real.exp (L / 3) with hEdef
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hE3 : E ^ 3 = Real.exp L := by
    rw [hEdef, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)]
  have hcube : L ^ 3 / 162 ≤ E := by
    have h := Real.pow_div_factorial_le_exp (L / 3) (by linarith) 3
    have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h6] at h
    calc L ^ 3 / 162 = (L / 3) ^ 3 / 6 := by ring
      _ ≤ E := h
  have hLE : L / 3 ≤ E := by linarith [Real.add_one_le_exp (L / 3)]
  have h2 : 2 * (E ^ 2 * (1 + 2 * (L / 3)) ^ 2) ≤ 900 * Real.exp L / L := by
    rw [le_div_iff₀ hL]
    -- `L (1 + 2 L / 3)² ≤ 4 L / 3 + 16 L³ / 9 ≤ 292 E`, since `L² ≤ L³ + L / 4`,
    -- `L ≤ 3 E` and `L³ ≤ 162 E`.
    have hpoly : L * (1 + 2 * (L / 3)) ^ 2 ≤ 450 * E := by
      nlinarith [mul_nonneg hL.le (sq_nonneg (L - 1 / 2))]
    calc 2 * (E ^ 2 * (1 + 2 * (L / 3)) ^ 2) * L = 2 * E ^ 2 * (L * (1 + 2 * (L / 3)) ^ 2) := by
          ring
      _ ≤ 2 * E ^ 2 * (450 * E) := by gcongr
      _ = 900 * Real.exp L := by rw [← hE3]; ring
  have h3 : E ≤ 3 * Real.exp L / L := by
    rw [le_div_iff₀ hL]
    calc E * L ≤ E * (3 * E) := by gcongr; linarith
      _ = 3 * E ^ 2 := by ring
      _ ≤ 3 * E ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by norm_num)) (by norm_num)
      _ = 3 * Real.exp L := by rw [hE3]
  rw [mul_div_assoc] at h2 h3
  linarith

/-- **The Brun–Titchmarsh bound for primes in arithmetic progressions.** There is an absolute
constant `C` such that for every modulus `k ≥ 1`, every residue class `a` modulo `k` and every
real `x > k`, `π(x; k, a) ≤ C x / (φ(k) log (x / k))`. The class need not be reduced. -/
theorem exists_primeCountAP_le_mul_div_totient_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k] (a : ZMod k) (x : ℝ), (k : ℝ) < x →
      (Chebyshev.primeCountAP k a x : ℝ) ≤ C * x / (k.totient * Real.log (x / k)) := by
  refine ⟨906, by norm_num, fun k _ a x hx ↦ ?_⟩
  have hk : k ≠ 0 := NeZero.ne k
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hφ : (0 : ℝ) < k.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero hk))
  have hφk : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
  have hx0 : 0 ≤ x := hk0.le.trans hx.le
  have hu : 1 < x / k := (one_lt_div hk0).2 hx
  set L := Real.log (x / k)
  have hL : 0 < L := Real.log_pos hu
  have hexp : Real.exp L = x / k := Real.exp_log (by linarith)
  have hlevel := primeCountAP_le_div_log_add k a hx0
    (Real.one_lt_exp_iff.2 (by linarith : 0 < L / 3))
  rw [Real.log_exp] at hlevel
  have haux := two_mul_exp_sq_mul_add_exp_le hL
  rw [hexp] at haux
  have h1 : x / (k.totient * (L / 3)) = 3 * (x / (k.totient * L)) := by
    field_simp
  have h4 : x / k / L ≤ x / (k.totient * L) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left hx0 (mul_pos hφ (by linarith))
      (mul_le_mul_of_nonneg_right hφk (by linarith))
  calc (Chebyshev.primeCountAP k a x : ℝ)
      ≤ 3 * (x / (k.totient * L)) + 903 * (x / k / L) := by
        rw [← h1]
        linarith
    _ ≤ 906 * (x / (k.totient * L)) := by linarith
    _ = 906 * x / (k.totient * L) := by rw [mul_div_assoc]

/-- **The Brun–Titchmarsh bound, for natural residues.** There is an absolute constant `C` such
that for every modulus `k ≥ 1`, every natural number `a` and every real `x > k`, the number of
primes `p ≤ x` with `p ≡ a (mod k)` is at most `C x / (φ(k) log (x / k))`. The number `a` need
not be coprime to `k`. -/
theorem exists_card_primesLE_filter_modEq_le_mul_div_totient_mul_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (k a : ℕ) (x : ℝ), k ≠ 0 → (k : ℝ) < x →
      (#{p ∈ Nat.primesLE ⌊x⌋₊ | p ≡ a [MOD k]} : ℝ) ≤
        C * x / (k.totient * Real.log (x / k)) := by
  obtain ⟨C, hC, h⟩ := exists_primeCountAP_le_mul_div_totient_mul_log
  refine ⟨C, hC, fun k a x hk hx ↦ ?_⟩
  have : NeZero k := ⟨hk⟩
  rw [← Chebyshev.primeCountAP_natCast]
  exact h k a x hx

end TauCeti
