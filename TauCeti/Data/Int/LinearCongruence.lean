/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Data.Nat.Factorization.DvdPow
import TauCeti.Data.ZMod.Divisibility

/-!
# Integer solutions to linear congruences

A solvable linear congruence modulo a positive integer `m` (one with `Int.gcd a m ∣ b`) has a
solution in the canonical interval of representatives `[0, m)`. For odd `n`, the congruence
`2 * h ≡ 1 (mod n)` has the explicit solution `h = (n + 1) / 2`.

The congruence `i * c ≡ n ^ i` modulo a power of `n` is always solvable for `i ≠ 0`. Its solutions
are the coefficients of a polynomial primitive of `dlog (1 + n a)` when `n` is nilpotent
(`Derivation.exists_apply_eq_logDeriv`).

## Main results

* `Int.exists_nonneg_lt_and_dvd_mul_sub`: for `0 < m`, an integer in `[0, m)` solving
  `a * r ≡ b (mod m)` whenever `Int.gcd a m ∣ b`.
* `Int.exists_lt_add_mul_modEq`: with `a` coprime to `0 < n`, every residue class modulo `n`
  contains `c + i * a` for some natural number `i < n`.
* `Int.exists_lt_mul_dvd_mul_add_mul`: with `c` coprime to `0 < n` and `N ∣ c * a`, some shift
  `a + N * m` with `m < n` satisfies `n * N ∣ c * (a + N * m)`.
* `Int.eq_of_add_mul_modEq`: with `a` coprime to `n`, the `c + i * a` with `i < n` lie in
  pairwise distinct residue classes modulo `n`.
* `Int.two_mul_add_one_ediv_two_modEq`: for odd `n`, `2 * ((n + 1) / 2) ≡ 1 (mod n)`.
* `Int.exists_mul_eq_pow_add_pow_mul`: for `i ≠ 0`, the congruence `i * c ≡ n ^ i (mod n ^ N)` has
  a solution `c`.
-/

public section

namespace Int

/-- **A reduced integer solution to a linear congruence.** For `0 < m`, whenever
`Int.gcd a m ∣ b` there is an `r` in `[0, m)` solving `a * r ≡ b (mod m)`.

This is `ZMod.exists_dvd_sub_val_mul_iff_gcd_dvd` repackaged from a residue class into its canonical
integer representative. -/
lemma exists_nonneg_lt_and_dvd_mul_sub (a b : ℤ) (m : ℕ) (hm_pos : 0 < m)
    (hab : (Int.gcd a m : ℤ) ∣ b) :
    ∃ r : ℤ, 0 ≤ r ∧ r < m ∧ (m : ℤ) ∣ a * r - b := by
  have : NeZero m := ⟨hm_pos.ne'⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_dvd_sub_val_mul_iff_gcd_dvd m b a).mpr hab
  refine ⟨(r.val : ℤ), Int.natCast_nonneg _, by exact_mod_cast r.val_lt, ?_⟩
  rw [← neg_sub, mul_comm]
  exact dvd_neg.mpr hr

/-- With `a` coprime to `0 < n`, every residue class modulo `n` contains `c + i * a` for some
natural number `i < n`: the steps `c, c + a, c + 2 a, …` meet every class modulo `n` within `n`
steps. -/
theorem exists_lt_add_mul_modEq (a : ℤ) {n : ℕ} (hn : 0 < n) (ha : Int.gcd a n = 1) (c d : ℤ) :
    ∃ i : ℕ, i < n ∧ c + i * a ≡ d [ZMOD n] := by
  obtain ⟨r, hr0, hrn, hdvd⟩ :=
    exists_nonneg_lt_and_dvd_mul_sub a (d - c) n hn (by rw [ha]; exact one_dvd _)
  refine ⟨r.toNat, by omega, Int.modEq_iff_dvd.mpr ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  convert hdvd.neg_right using 1
  ring

/-- **Lifting a divisibility to a multiple of the modulus.** If `N ∣ c * a` and `c` is coprime to
`0 < n`, then `n * N ∣ c * (a + N * m)` for some natural number `m < n`: some representative of the
class of `a` modulo `N` satisfies the divisibility modulo `n * N`. -/
theorem exists_lt_mul_dvd_mul_add_mul {c N a : ℤ} {n : ℕ} (hn : 0 < n) (hc : Int.gcd c n = 1)
    (ha : N ∣ c * a) : ∃ m : ℕ, m < n ∧ n * N ∣ c * (a + N * m) := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨m, hm, hmod⟩ := exists_lt_add_mul_modEq c hn hc b 0
  obtain ⟨t, ht⟩ := Int.modEq_zero_iff_dvd.mp hmod
  exact ⟨m, hm, t, by linear_combination N * ht + hb⟩

/-- With `a` coprime to `n`, the steps `c, c + a, …, c + (n - 1) a` lie in pairwise distinct
residue classes modulo `n`; with `Int.exists_lt_add_mul_modEq`, each class contains exactly one
of them. -/
theorem eq_of_add_mul_modEq (a : ℤ) {n : ℕ} (ha : Int.gcd a n = 1) {c : ℤ} {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : c + i * a ≡ c + j * a [ZMOD n]) : i = j := by
  have h := Int.ModEq.cancel_right_div_gcd (by omega) (hij.add_left_cancel' c)
  rw [Int.gcd_comm, ha, Nat.cast_one, Int.ediv_one, Int.ModEq,
    Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  exact_mod_cast h

/-- Every odd integer has a unique odd representative `2i + 1`, with `i : Fin n`,
modulo `2n`, for positive `n`. -/
theorem existsUnique_fin_odd_modEq {n : ℕ} (hn : 0 < n) {θ : ℤ} (hθ : Odd θ) :
    ∃! i : Fin n, 2 * (i : ℤ) + 1 ≡ θ [ZMOD (2 * (n : ℤ))] := by
  have hres : ∃ i : Fin n, 2 * (i : ℤ) + 1 = θ % (2 * n) := by
    have hbound := Int.emod_lt_of_pos θ (by positivity : (0 : ℤ) < 2 * n)
    have hnonneg := Int.emod_nonneg θ (by positivity : (2 * (n : ℤ)) ≠ 0)
    have hr2 : θ % (2 * n) % 2 = 1 := by
      have h := (Int.mod_modEq θ (2 * n)).of_dvd (dvd_mul_right 2 (n : ℤ))
      calc
        θ % (2 * n) % 2 = θ % 2 := h
        _ = 1 := Int.odd_iff.mp hθ
    refine ⟨⟨((θ % (2 * n) - 1) / 2).toNat, by omega⟩, ?_⟩
    dsimp only
    omega
  obtain ⟨i, hi⟩ := hres
  have hiθ : 2 * (i : ℤ) + 1 ≡ θ [ZMOD (2 * (n : ℤ))] := by
    rw [hi]
    exact Int.mod_modEq θ (2 * n)
  refine ⟨i, hiθ, ?_⟩
  intro j hj
  have hij := hj.trans hiθ.symm
  have hi0 : (i : ℤ) < n := by exact_mod_cast i.isLt
  have hj0 : (j : ℤ) < n := by exact_mod_cast j.isLt
  simp only [Int.ModEq] at hij
  rw [Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at hij
  apply Fin.ext
  omega

/-- For odd `n`, the integer `(n + 1) / 2` is an inverse of `2` modulo `n`. -/
theorem two_mul_add_one_ediv_two_modEq {n : ℤ} (hn : Odd n) : 2 * ((n + 1) / 2) ≡ 1 [ZMOD n] := by
  rw [two_mul_ediv_two_of_even hn.add_one]
  simp [Int.ModEq]

/-- For `i ≠ 0`, the congruence `i c ≡ n ^ i` modulo `n ^ N` has a solution `c`: the gcd of `i` and
`n ^ N` divides `n ^ i`. -/
theorem exists_mul_eq_pow_add_pow_mul (n N : ℕ) {i : ℕ} (hi : i ≠ 0) :
    ∃ c b : ℤ, (i : ℤ) * c = (n : ℤ) ^ i + (n : ℤ) ^ N * b := by
  have hdvd : i.gcd (n ^ N) ∣ n ^ i := by
    refine Nat.dvd_pow_of_le_two_pow_of_forall_prime_dvd _ (Nat.gcd_pos_of_pos_left _ hi.bot_lt).ne'
      ((Nat.gcd_le_left _ hi.bot_lt).trans Nat.lt_two_pow_self.le) fun q hq h ↦ ?_
    exact hq.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨x, y, h⟩ := Int.gcd_dvd_iff.mp (by rwa [Int.gcd_natCast_natCast] :
    Int.gcd (i : ℤ) ((n ^ N : ℕ) : ℤ) ∣ n ^ i)
  push_cast at h
  exact ⟨x, -y, by linear_combination -h⟩

end Int
