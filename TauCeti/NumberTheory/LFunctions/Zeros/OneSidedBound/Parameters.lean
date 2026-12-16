/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import TauCeti.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Group.Pow
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Parameters of the one-sided prime sum bound

The one-sided bound for the prime sums of the imaginary quadratic field `K = ℚ(√-d)` works with
fixed *parameters* `(q₀, d)`: a natural number `q₀` divisible by `1680 = 16 · 3 · 5 · 7`
and a prime `d` with `q₀ ∣ 2 (d + 1)` and `q₀ ∤ d + 1`, that is `d ≡ q₀ / 2 - 1 (mod q₀)`
(`TauCeti.OneSidedBound.Parameters.modEq_div_two_sub_one`, and `Parameters.ofModEq` for the
converse). The character `χ_K = (· / d)` is written `legendreSym P.d`. An
exponent `s : ℕ` then determines the numbers

* `l₀ s = 3 ^ (⌊log₃ s⌋ + 4)`, the least power of `3` above `27 s` for `s ≥ 1`
  (with `⌊log₃ 0⌋ = 0`, as for `Nat.log`);
* `towerDeg s = 3 · l₀ s · 2 ^ s`;
* `P.q₁ s = q₀ · towerDeg s`, the order of the roots of unity adjoined to `K`;
* `P.q₂ s = (q₀ d) ^ (s + 6)`.

This file proves the elementary facts about them: `d ≡ 7 (mod 8)` and `d > 64`; the bounds
`27 s < l₀ s ≤ 81 s`; every prime `p` of `q₁ s` divides `q₀`, divides `(d + 1) / 4` and has
`(p / d) = 1` (by reciprocity for the Jacobi symbol, since `d ≡ -1 (mod 4p)`). Every positive
integer with Legendre symbol different from `1` is at least `11`, and at least `13` if `11` splits.
Moreover, `q₁ s` is prime to `d` and `q₁ s · d ∣ q₂ s`;
`2 ^ (s + 6) ≤ q₂ s`, so `8 · 2 ^ e < q₂ s` for `e ≤ s + 2`; and no power of `d` is `-1`
modulo `q₀`, since `d ^ 2 ≡ 1` but `d ≢ -1`.

## Main definitions

* `TauCeti.OneSidedBound.Parameters`: the parameters `(q₀, d)`.
* `TauCeti.OneSidedBound.l₀`, `TauCeti.OneSidedBound.towerDeg`,
  `TauCeti.OneSidedBound.Parameters.q₁`, `TauCeti.OneSidedBound.Parameters.q₂`.

## Main results

* `TauCeti.OneSidedBound.Parameters.modEq_div_two_sub_one`, `Parameters.ofModEq`.
* `Parameters.q₀_pos`, `Parameters.d_mod_eight`, `Parameters.sixty_four_lt_d`,
  `Parameters.eight_hundred_thirty_nine_le_d` (the sharp form, `839 ≤ d`).
* `TauCeti.OneSidedBound.towerDeg_eq`: `towerDeg s = 3 ^ (⌊log₃ s⌋ + 5) · 2 ^ s`.
* `TauCeti.OneSidedBound.two_pow_le_towerDeg`: `2 ^ s ≤ towerDeg s`.
* `TauCeti.OneSidedBound.lt_l₀`, `TauCeti.OneSidedBound.l₀_le`, and the zero-inclusive
  upper bound `TauCeti.OneSidedBound.l₀_le_mul_max`.
* `Parameters.two_pow_succ_dvd_q₁`.
* `Parameters.five_thousand_forty_dvd_q₁`: the host order is divisible by `5040`;
  `Parameters.twelve_dvd_q₁`: in particular `12 ∣ q₁ s`.
* `Parameters.dvd_q₀_of_dvd_q₁`, `Parameters.primeFactors_q₁`,
  `Parameters.primeFactors_towerDeg_subset`, `Parameters.four_mul_dvd_d_add_one`,
  `Parameters.dvd_d_add_one_div_four`, `Parameters.q₁_dvd_norm_pow`,
  `Parameters.legendreSym_eq_one_of_dvd_q₁`, `Parameters.eleven_le_of_legendreSym_ne_one`.
* `Parameters.legendreSym_eq_one_of_dvd_q₀`: every divisor of the base modulus has symbol `1`.
  In particular, `11` splits whenever `11 ∣ q₀`.
* `Parameters.thirteen_le_of_legendreSym_ne_one`: if `11` splits, every positive integer with
  Legendre symbol different from `1` is at least `13`.
* `Parameters.coprime_q₁_d`, `Parameters.q₁_mul_d_dvd_q₂`, `Parameters.q₂_pos`.
* `Parameters.two_pow_add_six_le_q₂`, `Parameters.eight_mul_two_pow_lt_q₂`: `2 ^ (s + 6) ≤ q₂ s`,
  so `8 · 2 ^ e < q₂ s` for `e ≤ s + 2`.
* `Parameters.d_pow_ne_neg_one`.

## References

* The statements follow the formal proof in the folder `grh` of
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`:
  `New.Parameters`, `New.Parameters.instPrimeSevenModEight`, `New.Parameters.sixty_four_lt_d`,
  `New.l₀`, `New.towerDeg`, `New.Parameters.q₁`, `New.Parameters.q₂`,
  `New.Parameters.chiK_eq_one_of_dvd`, `New.Parameters.thirteen_le_of_chiK_ne_one`,
  `New.Parameters.coprime_q₁_d`, `New.Parameters.q₁_mul_d_dvd_q₂`,
  `New.Parameters.d_pow_ne_neg_one` and `New.dvd_two_mul_succ_and_not_dvd_succ`.
  There `q₀` is a multiple of `18480`; the factor `11` only serves to make a prime with
  `(p / d) ≠ 1` at least `13`, so here a multiple of `1680` suffices.
-/

public section

namespace TauCeti.OneSidedBound

/-- `l₀ s = 3 ^ (⌊log₃ s⌋ + 4)`, with `⌊log₃ 0⌋ = 0`: for `s ≥ 1` the least power of `3` above
`27 s` (`lt_l₀`, `l₀_le`). The `3`-part of `towerDeg s` is `3 · l₀ s`. -/
def l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

/-- The definition of `l₀`. -/
theorem l₀_def (s : ℕ) : l₀ s = 3 ^ (Nat.log 3 s + 4) := (rfl)

/-- The degree of the tower: `towerDeg s = 3 · l₀ s · 2 ^ s = 3 ^ (⌊log₃ s⌋ + 5) · 2 ^ s`
(`towerDeg_eq`). -/
def towerDeg (s : ℕ) : ℕ := 3 * l₀ s * 2 ^ s

/-- The definition of `towerDeg`. -/
theorem towerDeg_def (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := (rfl)

/-- The closed form `towerDeg s = 3 ^ (⌊log₃ s⌋ + 5) · 2 ^ s`. -/
theorem towerDeg_eq (s : ℕ) : towerDeg s = 3 ^ (Nat.log 3 s + 5) * 2 ^ s := by
  rw [towerDeg_def, l₀_def, ← pow_succ']

/-- `27 s < l₀ s` for every `s`. -/
theorem lt_l₀ (s : ℕ) : 27 * s < l₀ s := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) s
  rw [l₀_def, pow_add]
  omega

/-- `l₀ s ≤ 81 s` for `s ≠ 0`. -/
theorem l₀_le {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by
  have h := Nat.pow_log_le_self 3 hs
  rw [l₀_def, pow_add]
  omega

/-- The upper bound on `l₀ s` extends to `s = 0` by replacing `s` with `max 1 s`. -/
theorem l₀_le_mul_max (s : ℕ) : l₀ s ≤ 81 * max 1 s := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [l₀_def, Nat.log_zero_right, zero_add, Nat.reducePow,
      max_eq_left (Nat.zero_le 1), mul_one, le_refl]
  · exact (l₀_le hs.ne').trans (Nat.mul_le_mul_left _ (le_max_right _ _))

/-- `towerDeg s` is positive. -/
theorem towerDeg_pos (s : ℕ) : 0 < towerDeg s := by
  rw [towerDeg_eq]
  positivity

/-- The tower degree is at least its dyadic factor. -/
theorem two_pow_le_towerDeg (s : ℕ) : 2 ^ s ≤ towerDeg s := by
  rw [towerDeg_def]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by simp [l₀_def]))

/-- **Parameters** `(q₀, d)`: a natural number `q₀` divisible by `1680 = 16 · 3 · 5 · 7`
and a prime `d` with `q₀ ∣ 2 (d + 1)` and `q₀ ∤ d + 1`, that is `d ≡ q₀ / 2 - 1 (mod q₀)`
(`Parameters.modEq_div_two_sub_one`). The character `χ_K = (· / d)` is `legendreSym P.d`.
Two parameters are equal when their `q₀` and `d` are (`Parameters.ext`). -/
@[ext]
structure Parameters where
  /-- The modulus. -/
  q₀ : ℕ
  /-- The prime. -/
  d : ℕ
  /-- `1680 = 16 · 3 · 5 · 7` divides `q₀`. -/
  dvd_q₀ : 1680 ∣ q₀
  /-- `d` is prime. -/
  prime_d : d.Prime
  /-- `q₀ ∣ 2 (d + 1)`: with `not_q₀_dvd_d_add_one`, the congruence `d ≡ q₀ / 2 - 1`. -/
  q₀_dvd_two_mul_d_add_one : q₀ ∣ 2 * (d + 1)
  /-- `q₀ ∤ d + 1`: with `q₀_dvd_two_mul_d_add_one`, the congruence `d ≡ q₀ / 2 - 1`. -/
  not_q₀_dvd_d_add_one : ¬ q₀ ∣ d + 1

namespace Parameters

variable (P : Parameters)

/-- The prime `d` of parameters, as an instance, for `legendreSym P.d` and `ZMod P.d`. -/
instance fact_prime_d : Fact P.d.Prime := ⟨P.prime_d⟩

/-- `q₁ s = q₀ · towerDeg s`, the order of the roots of unity adjoined to `ℚ(√-d)`. -/
def q₁ (s : ℕ) : ℕ := P.q₀ * towerDeg s

/-- `q₂ s = (q₀ d) ^ (s + 6)`. -/
def q₂ (s : ℕ) : ℕ := (P.q₀ * P.d) ^ (s + 6)

/-- The definition of `q₁`. -/
theorem q₁_def (s : ℕ) : P.q₁ s = P.q₀ * towerDeg s := (rfl)

/-- The definition of `q₂`. -/
theorem q₂_def (s : ℕ) : P.q₂ s = (P.q₀ * P.d) ^ (s + 6) := (rfl)

/-- `q₀ > 0`, since `q₀` divides `2 (d + 1) ≠ 0`. -/
theorem q₀_pos : 0 < P.q₀ :=
  Nat.pos_of_dvd_of_pos P.q₀_dvd_two_mul_d_add_one (by omega)

/-- `q₀ ≠ 0`. -/
theorem q₀_ne_zero : P.q₀ ≠ 0 := P.q₀_pos.ne'

/-- `q₀ ≠ 0`, as an instance, for `ZMod P.q₀`. -/
instance neZero_q₀ : NeZero P.q₀ := ⟨P.q₀_ne_zero⟩

/-- `1680 ≤ q₀`. -/
theorem le_q₀ : 1680 ≤ P.q₀ := Nat.le_of_dvd P.q₀_pos P.dvd_q₀

/-- The negative unit is distinct from the identity at the base level. -/
theorem units_q₀_neg_one_ne_one : (-1 : (ZMod P.q₀)ˣ) ≠ 1 := by
  let : Fact (2 < P.q₀) := ⟨(by decide : 2 < 1680).trans_le P.le_q₀⟩
  intro h
  apply ZMod.neg_one_ne_one (n := P.q₀)
  simpa only [Units.val_neg, Units.val_one] using congrArg Units.val h

/-- `2 ∣ q₀`. -/
theorem two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 1680).trans P.dvd_q₀

/-- `4` divides the base modulus `q₀`. -/
theorem four_dvd_q₀ : 4 ∣ P.q₀ := (by decide : 4 ∣ 1680).trans P.dvd_q₀

/-- `3 ∣ q₀`. -/
theorem three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 1680).trans P.dvd_q₀

/-- `q₁ s > 0`. -/
theorem q₁_pos (s : ℕ) : 0 < P.q₁ s := Nat.mul_pos P.q₀_pos (towerDeg_pos s)

/-- `q₁ s ≠ 0`, as an instance, for `ZMod (P.q₁ s)` and roots of unity of order `q₁ s`. -/
instance neZero_q₁ (s : ℕ) : NeZero (P.q₁ s) := ⟨(P.q₁_pos s).ne'⟩

/-- The congruence `d ≡ q₀ / 2 - 1 (mod q₀)` stored in the two divisibilities. -/
theorem modEq_div_two_sub_one : P.d ≡ P.q₀ / 2 - 1 [MOD P.q₀] :=
  (Nat.modEq_div_two_sub_one_iff (even_iff_two_dvd.2 P.two_dvd_q₀) P.q₀_ne_zero).2
    ⟨P.q₀_dvd_two_mul_d_add_one, P.not_q₀_dvd_d_add_one⟩

/-- Parameters from the congruence `d ≡ q₀ / 2 - 1 (mod q₀)`. -/
def ofModEq {q₀ d : ℕ} (hq₀ : 1680 ∣ q₀) (hd : d.Prime) (h : d ≡ q₀ / 2 - 1 [MOD q₀]) :
    Parameters :=
  have hq₀' : q₀ ≠ 0 := by
    rintro rfl
    exact hd.ne_zero (by simpa [Nat.ModEq] using h)
  have h' := (Nat.modEq_div_two_sub_one_iff
    (even_iff_two_dvd.2 ((by norm_num : 2 ∣ 1680).trans hq₀)) hq₀').1 h
  ⟨q₀, d, hq₀, hd, h'.1, h'.2⟩

/-- The modulus of `ofModEq hq₀ hd h` is `q₀`. -/
@[simp] theorem ofModEq_q₀ {q₀ d : ℕ} (hq₀ : 1680 ∣ q₀) (hd : d.Prime)
    (h : d ≡ q₀ / 2 - 1 [MOD q₀]) : (ofModEq hq₀ hd h).q₀ = q₀ := (rfl)

/-- The prime of `ofModEq hq₀ hd h` is `d`. -/
@[simp] theorem ofModEq_d {q₀ d : ℕ} (hq₀ : 1680 ∣ q₀) (hd : d.Prime)
    (h : d ≡ q₀ / 2 - 1 [MOD q₀]) : (ofModEq hq₀ hd h).d = d := (rfl)

/-- `8 ∣ d + 1`, since `16 ∣ q₀ ∣ 2 (d + 1)`. -/
theorem eight_dvd_d_add_one : 8 ∣ P.d + 1 := by
  have := ((by norm_num : 16 ∣ 1680).trans P.dvd_q₀).trans P.q₀_dvd_two_mul_d_add_one
  omega

/-- `4 ∣ d + 1`. -/
theorem four_dvd_d_add_one : 4 ∣ P.d + 1 := (by norm_num : 4 ∣ 8).trans P.eight_dvd_d_add_one

/-- `d ≡ 7 (mod 8)`. -/
theorem d_mod_eight : P.d % 8 = 7 := by
  have hd := P.modEq_div_two_sub_one.of_dvd ((by decide : 8 ∣ 1680).trans P.dvd_q₀)
  have h₁₆ : 16 ∣ P.q₀ := (by norm_num : 16 ∣ 1680).trans P.dvd_q₀
  have h₇ := (Nat.sub_one_modEq_sub_one_iff_dvd (n := P.q₀ / 2) (m := 8)
    (by have := P.q₀_ne_zero; omega) (by norm_num)).2 (by omega)
  simp_all [Nat.ModEq]

/-- `d` is odd. -/
theorem odd_d : Odd P.d := Nat.odd_iff.2 (by have := P.d_mod_eight; omega)

/-- `d > 64`: indeed `1680 ≤ q₀ ≤ 2 (d + 1)`. -/
theorem sixty_four_lt_d : 64 < P.d := by
  have h₁ := P.le_q₀
  have h₂ := Nat.le_of_dvd (by omega) P.q₀_dvd_two_mul_d_add_one
  omega

/-- `d ≥ 839`: indeed `1680 ≤ q₀ ≤ 2 (d + 1)`, so `d + 1 ≥ 840`. This is the sharp form of
`sixty_four_lt_d` at the widened modulus `1680`; equality holds at `q₀ = 1680`, `d = 839`. -/
theorem eight_hundred_thirty_nine_le_d : 839 ≤ P.d := by
  have h₁ := P.le_q₀
  have h₂ := Nat.le_of_dvd (by omega) P.q₀_dvd_two_mul_d_add_one
  omega

/-- `2 ^ (s + 1) ∣ q₁ s`. -/
theorem two_pow_succ_dvd_q₁ (s : ℕ) : 2 ^ (s + 1) ∣ P.q₁ s := by
  rw [q₁_def, towerDeg_def, pow_succ', ← mul_assoc]
  exact mul_dvd_mul (P.two_dvd_q₀.mul_right _) dvd_rfl

/-- `q₀ ∣ q₁ s`. -/
theorem q₀_dvd_q₁ (s : ℕ) : P.q₀ ∣ P.q₁ s := dvd_mul_right _ _

/-- The order `q₁(s)` is a multiple of `5040`. A primitive `q₁(s)`-th root therefore gives a
primitive `5040`-th root by taking the `q₁(s) / 5040`-th power. -/
theorem five_thousand_forty_dvd_q₁ (s : ℕ) : 5040 ∣ P.q₁ s := by
  rw [q₁_def, towerDeg_def, mul_assoc 3]
  exact (by decide : 5040 ∣ 1680 * 3).trans
    (Nat.mul_dvd_mul P.dvd_q₀ (dvd_mul_right 3 _))

/-- `12 ∣ q₁ s`, since `12 ∣ 5040`. -/
theorem twelve_dvd_q₁ (s : ℕ) : 12 ∣ P.q₁ s :=
  (by decide : 12 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ s)

/-- Every prime factor of `q₁ s` divides `q₀`. -/
theorem dvd_q₀_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (h : p ∣ P.q₁ s) : p ∣ P.q₀ := by
  rw [q₁_def, towerDeg_eq, hp.dvd_mul, hp.dvd_mul] at h
  rcases h with h | h | h
  · exact h
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h)]
    exact P.three_dvd_q₀
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)]
    exact P.two_dvd_q₀

/-- The cyclotomic tower introduces no new prime factors of the level. -/
@[simp] theorem primeFactors_q₁ (s : ℕ) : (P.q₁ s).primeFactors = P.q₀.primeFactors := by
  refine Finset.Subset.antisymm (fun p hp ↦ ?_) (Nat.primeFactors_mono (P.q₀_dvd_q₁ s)
    (P.q₁_pos s).ne')
  obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp, P.dvd_q₀_of_dvd_q₁ hp hdvd, P.q₀_ne_zero⟩

/-- The tower degree introduces no prime factors outside the base modulus. -/
theorem primeFactors_towerDeg_subset (s : ℕ) : (towerDeg s).primeFactors ⊆ P.q₀.primeFactors := by
  rw [← P.primeFactors_q₁ s]
  exact Nat.primeFactors_mono (by rw [P.q₁_def]; exact dvd_mul_left _ _) (P.q₁_pos s).ne'

/-- Every prime factor `p` of `q₀` satisfies `d ≡ -1 (mod 4 p)`. -/
theorem four_mul_dvd_d_add_one {p : ℕ} (hp : p.Prime) (h : p ∣ P.q₀) : 4 * p ∣ P.d + 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact P.eight_dvd_d_add_one
  have h2 : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.2 (by omega)
  exact (h2.pow_left 2).mul_dvd_of_dvd_of_dvd P.four_dvd_d_add_one
    (h2.symm.dvd_of_dvd_mul_left (h.trans P.q₀_dvd_two_mul_d_add_one))

/-- Every prime factor of `q₁ s` divides `(d + 1) / 4`. -/
theorem dvd_d_add_one_div_four {p s : ℕ} (hp : p.Prime) (h : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 :=
  (Nat.dvd_div_iff_mul_dvd P.four_dvd_d_add_one).2
    (P.four_mul_dvd_d_add_one hp (P.dvd_q₀_of_dvd_q₁ hp h))

/-- Every cyclotomic-level prime divides the norm of the trace-one integer of `ℚ(√−d)`.
Consequently the level divides a power of that norm. -/
theorem q₁_dvd_norm_pow (s : ℕ) : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.q₁ s := by
  have hd : (P.d + 1) / 4 ≠ 0 := by have := P.sixty_four_lt_d; omega
  refine (Nat.dvd_pow_self_iff (P.q₁_pos s).ne' hd).mpr fun p hp ↦ ?_
  obtain ⟨hp, hq, _⟩ := Nat.mem_primeFactors.mp hp
  exact hp.mem_primeFactors (P.dvd_d_add_one_div_four hp hq) hd

/-- Every divisor `n` of `q₁ s` has `(n / d) = 1`; in particular `(p / d) = 1` for every prime
factor `p` of `q₁ s`. -/
theorem legendreSym_eq_one_of_dvd_q₁ {n s : ℕ} (h : n ∣ P.q₁ s) : legendreSym P.d n = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (Nat.eq_zero_of_zero_dvd h) (P.q₁_pos s).ne'
  | one => exact_mod_cast legendreSym.at_one P.d
  | prime p hp =>
    -- `d ≡ -1 (mod 4p)`, so reciprocity for the Jacobi symbol gives `(p / d) = (p / 1) = 1`
    have h4 := P.four_mul_dvd_d_add_one hp (P.dvd_q₀_of_dvd_q₁ hp h)
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym_eq_sign_mul_of_dvd_add (p : ℤ) odd_one
      (b' := P.d) (by simpa [add_comm] using h4), jacobiSym.one_right, mul_one,
      Int.sign_natCast_of_ne_zero hp.ne_zero]
  | mul a b ha hb =>
    rw [Nat.cast_mul, legendreSym.mul, ha (dvd_of_mul_right_dvd h),
      hb (dvd_of_mul_left_dvd h), one_mul]

/-- Every divisor of the base modulus has Legendre symbol `1`. -/
theorem legendreSym_eq_one_of_dvd_q₀ {n : ℕ} (h : n ∣ P.q₀) : legendreSym P.d n = 1 :=
  P.legendreSym_eq_one_of_dvd_q₁ (h.trans (P.q₀_dvd_q₁ 0))

/-- A prime that does not split is a unit modulo the base level: every prime dividing the
base level has Legendre symbol `1`. -/
theorem isUnit_natCast_of_legendreSym_ne_one (P : Parameters) {p : ℕ} (hp : p.Prime)
    (hχ : legendreSym P.d p ≠ 1) : IsUnit (p : ZMod P.q₀) :=
  ZMod.isUnit_prime_of_not_dvd hp fun h ↦ hχ (P.legendreSym_eq_one_of_dvd_q₀ h)

/-- Every positive integer with Legendre symbol different from `1` is at least `11`, since
the positive integers below `11` all divide `5040`. -/
theorem eleven_le_of_legendreSym_ne_one {n : ℕ} (hn : n ≠ 0) (hχ : legendreSym P.d n ≠ 1) :
    11 ≤ n := by
  by_contra! hlt
  have hdvd : n ∣ 5040 := by interval_cases n <;> norm_num at *
  exact hχ (P.legendreSym_eq_one_of_dvd_q₁ (hdvd.trans (P.five_thousand_forty_dvd_q₁ 0)))

/-- If `11` splits, every positive integer with Legendre symbol different from `1` is at
least `13`. In particular, this holds when `11 ∣ q₀`, since then `11 ∣ q₁(0)`. -/
theorem thirteen_le_of_legendreSym_ne_one (h₁₁ : legendreSym P.d 11 = 1) {n : ℕ}
    (hn : n ≠ 0) (hχ : legendreSym P.d n ≠ 1) : 13 ≤ n := by
  by_contra! hlt
  have hle := P.eleven_le_of_legendreSym_ne_one hn hχ
  obtain rfl | rfl : n = 11 ∨ n = 12 := by omega
  · exact hχ (by exact_mod_cast h₁₁)
  · exact hχ (P.legendreSym_eq_one_of_dvd_q₁
      ((by decide : 12 ∣ 5040).trans (P.five_thousand_forty_dvd_q₁ 0)))

/-- `q₁ s` is prime to `d`. -/
theorem coprime_q₁_d (s : ℕ) : (P.q₁ s).Coprime P.d := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd P.prime_d).2 fun h ↦ ?_)
  have h₁ := (P.dvd_q₀_of_dvd_q₁ P.prime_d h).trans P.q₀_dvd_two_mul_d_add_one
  have h₂ : P.d ∣ 2 := by
    rw [mul_add, mul_one] at h₁
    exact (Nat.dvd_add_right (dvd_mul_left _ _)).1 h₁
  have := Nat.le_of_dvd (by norm_num) h₂
  have := P.sixty_four_lt_d
  omega

/-- `q₁ s · d ∣ q₂ s`. -/
theorem q₁_mul_d_dvd_q₂ (s : ℕ) : P.q₁ s * P.d ∣ P.q₂ s := by
  have h₆ : 3 * 2 ∣ P.q₀ :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) P.three_dvd_q₀ P.two_dvd_q₀
  have hT : towerDeg s ∣ P.q₀ ^ (s + 5) := by
    refine Nat.dvd_trans ?_ (pow_dvd_pow_of_dvd h₆ _)
    rw [towerDeg_eq, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow 3 (by have := Nat.log_le_self 3 s; omega))
      (pow_dvd_pow 2 (by omega))
  -- regroup `q₂ s` as `q₀ · q₀ ^ (s + 5) · d ^ (s + 6)`, matching `q₀ · towerDeg s · d` factorwise
  rw [q₁_def, q₂_def, show (P.q₀ * P.d) ^ (s + 6) = P.q₀ * P.q₀ ^ (s + 5) * P.d ^ (s + 6) by ring]
  exact mul_dvd_mul (mul_dvd_mul_left _ hT) (dvd_pow_self _ (by omega))

/-- `2 ^ (s + 6) ≤ q₂ s`, since `q₀ d ≥ 2`. -/
theorem two_pow_add_six_le_q₂ (s : ℕ) : 2 ^ (s + 6) ≤ P.q₂ s := by
  have hbase : 2 ≤ P.q₀ * P.d :=
    ((by decide : 2 ≤ 1680).trans P.le_q₀).trans (Nat.le_mul_of_pos_right _ P.prime_d.pos)
  rw [q₂_def]
  exact Nat.pow_le_pow_left hbase _

/-- The progression modulus `q₂ s` is positive. -/
theorem q₂_pos (s : ℕ) : 0 < P.q₂ s :=
  (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (P.two_pow_add_six_le_q₂ s)

/-- `8 · 2 ^ e < q₂ s` whenever `e ≤ s + 2`. -/
theorem eight_mul_two_pow_lt_q₂ {e s : ℕ} (h : e ≤ s + 2) : 8 * 2 ^ e < P.q₂ s :=
  calc
    8 * 2 ^ e = 2 ^ (e + 3) := by rw [pow_add]; norm_num [mul_comm]
    _ < 2 ^ (s + 6) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    _ ≤ P.q₂ s := P.two_pow_add_six_le_q₂ s

/-- No power of `d` is `-1` modulo `q₀`: `d ^ 2 = 1` in `ZMod q₀`, so every power of `d` is `1`
or `d`, and neither is `-1` since `q₀ ∤ 2` and `q₀ ∤ d + 1`. -/
theorem d_pow_ne_neg_one (k : ℕ) : (P.d : ZMod P.q₀) ^ k ≠ -1 := by
  have h₂ : (2 * (P.d + 1) : ℕ) = (0 : ZMod P.q₀) :=
    (ZMod.natCast_eq_zero_iff _ _).2 P.q₀_dvd_two_mul_d_add_one
  have hsq : ((P.d + 1) * (P.d + 1) : ℕ) = (0 : ZMod P.q₀) :=
    (ZMod.natCast_eq_zero_iff _ _).2 (P.q₀_dvd_two_mul_d_add_one.trans
      (mul_dvd_mul_right P.odd_d.add_one.two_dvd _))
  push_cast at h₂ hsq
  rcases pow_eq_one_or_pow_eq_self_of_sq_eq_one (by linear_combination hsq - h₂) k with h | h <;>
    rw [h] <;> intro h'
  · have h2 : ((2 : ℕ) : ZMod P.q₀) = 0 := by push_cast; linear_combination h'
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
    have := P.le_q₀
    omega
  · exact P.not_q₀_dvd_d_add_one ((ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; rw [h']; ring))

end Parameters

end TauCeti.OneSidedBound
