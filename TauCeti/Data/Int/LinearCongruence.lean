/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import TauCeti.RingTheory.Bezout.LinearCongruence
import Mathlib.Tactic.Positivity
import TauCeti.Data.ZMod.Divisibility

/-!
# Reduced integer solutions to linear congruences

A solvable linear congruence modulo a positive integer `m` (one with `Int.gcd a m ∣ b`) has a
solution in the canonical interval of representatives `[0, m)`. For odd `n`, the congruence
`2 * h ≡ 1 (mod n)` has the explicit solution `h = (n + 1) / 2`.

If a prime `q` divides `S` at most as often as it divides `l`, then the congruence
`i * S + l ≡ 0` has a solution modulo every power of `q`.

## Main results

* `Int.exists_nonneg_lt_and_dvd_mul_sub`: for `0 < m`, an integer in `[0, m)` solving
  `a * r ≡ b (mod m)` whenever `Int.gcd a m ∣ b`.
* `Int.exists_lt_add_mul_modEq`: with `a` coprime to `0 < n`, every residue class modulo `n`
  contains `c + i * a` for some natural number `i < n`.
* `Int.eq_of_add_mul_modEq`: with `a` coprime to `n`, the `c + i * a` with `i < n` lie in
  pairwise distinct residue classes modulo `n`.
* `Int.eq_two_and_dvd_of_forall_not_dvd`: if `k ≢ 1` and `l * k ≡ l` modulo `p ^ m`, and
  `i * (1 + k + ⋯ + k ^ (p - 1))` is never `-l`, then `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`.
* `Int.two_mul_add_one_ediv_two_modEq`: for odd `n`, `2 * ((n + 1) / 2) ≡ 1 (mod n)`.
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

/-! ### Congruences with a geometric sum -/

/-- The case `p = 2` of the next theorem, where `k ≡ -1` modulo `4`. -/
private theorem two_pow_dvd_of_forall_not_dvd {n : ℕ} {k l : ℤ}
    (hlk : (2 : ℤ) ^ (n + 1) ∣ l * (k - 1))
    (hno : ∀ i : ℤ, ¬ (2 : ℤ) ^ (n + 1) ∣ i * (k + 1) + l) (h4 : (2 : ℤ) ^ 2 ∣ k + 1) :
    (2 : ℤ) ^ (n + 1) ∣ k + 1 ∧ (2 : ℤ) ^ (n + 1) ∣ l - 2 ^ n := by
  obtain ⟨c, hc⟩ := h4
  -- `k - 1` is twice an odd number.
  have key : ∀ x : ℤ, (2 : ℤ) ^ (n + 1) ∣ x * (k - 1) → (2 : ℤ) ^ n ∣ x := by
    rintro x ⟨d, hd⟩
    have hcop : IsCoprime ((2 : ℤ) ^ n) (2 * c - 1) := IsCoprime.pow_left ⟨c, -1, by ring⟩
    refine hcop.dvd_of_dvd_mul_right ⟨d, ?_⟩
    have hk1 : k - 1 = 2 * (2 * c - 1) := by linear_combination hc
    rw [hk1, pow_succ] at hd
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination hd
  have hl := key _ hlk
  have h1 : (2 : ℤ) ^ (n + 1) ∣ k + 1 := by
    by_contra h
    obtain ⟨i, hi⟩ := _root_.Prime.exists_pow_dvd_mul_add Int.prime_two h hl (n + 1)
    exact hno i hi
  refine ⟨h1, ?_⟩
  obtain ⟨f, hf⟩ := hl
  obtain ⟨u, hu | hu⟩ := Int.even_or_odd' f
  · exact (hno 0 ⟨u, by rw [hf, hu, pow_succ]; ring⟩).elim
  · exact ⟨u, by rw [hf, hu, pow_succ]; ring⟩

/-- Let `p` be prime, `k ≢ 1` and `l * k ≡ l` modulo `p ^ m`. If `i * (1 + k + ⋯ + k ^ (p - 1))`
is never `-l` modulo `p ^ m`, then `p = 2`, `k ≡ -1` and `l ≡ 2 ^ (m - 1)`. -/
theorem eq_two_and_dvd_of_forall_not_dvd {p : ℕ} [Fact p.Prime] {m : ℕ} {k l : ℤ}
    (hlk : (p : ℤ) ^ m ∣ l * (k - 1)) (hk : ¬ (p : ℤ) ^ m ∣ k - 1)
    (hno : ∀ i : ℤ, ¬ (p : ℤ) ^ m ∣ i * ∑ j ∈ Finset.range p, k ^ j + l) :
    p = 2 ∧ (p : ℤ) ^ m ∣ k + 1 ∧ ∃ n, m = n + 1 ∧ (p : ℤ) ^ m ∣ l - 2 ^ n := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    exact hk (by rw [pow_zero]; exact one_dvd _))
  have hpl : (p : ℤ) ∣ l := by
    by_contra h
    exact hk (hp.pow_dvd_of_dvd_mul_left _ h hlk)
  have hpk : (p : ℤ) ∣ k - 1 := by
    by_contra h
    exact hno 0 (by simpa using hp.pow_dvd_of_dvd_mul_right _ h hlk)
  have hpS2 : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range p, k ^ j := by
    by_contra h
    obtain ⟨i, hi⟩ := _root_.Prime.exists_pow_dvd_mul_add hp h ((pow_one _).dvd.trans hpl) (n + 1)
    exact hno i hi
  rcases (Fact.out : p.Prime).eq_two_or_odd' with rfl | hodd
  · simp only [geom_sum_two, Nat.cast_ofNat] at hlk hno hpS2
    obtain ⟨h1, h2⟩ := two_pow_dvd_of_forall_not_dvd hlk hno hpS2
    exact ⟨rfl, by simpa only [Nat.cast_ofNat] using h1, n, rfl,
      by simpa only [Nat.cast_ofNat] using h2⟩
  · -- For odd `p` the sum `1 + k + ⋯ + k ^ (p - 1)` is divisible by `p` exactly once.
    have hpk' : ¬ (p : ℤ) ∣ k := fun h ↦ hp.not_dvd_one (by
      have := dvd_sub h hpk
      rwa [sub_sub_cancel] at this)
    have h := emultiplicity_geom_sum₂_eq_one (y := 1) hp hodd hpk hpk'
    simp only [geom_sum₂_with_one] at h
    refine absurd hpS2 (emultiplicity_lt_iff_not_dvd.mp ?_)
    rw [h]
    exact_mod_cast Nat.one_lt_two

end Int
