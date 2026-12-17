/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Data.ZMod.Units

/-!
# Terms of arithmetic progressions in `ℤ`

A progression with positive step contains a positive odd term if either its initial
term or its step is odd. The index can be chosen nonnegative. This is useful when a translation
must fix a congruence class while also arranging the sign and parity of a matrix entry.

When the initial term and the step are coprime, the progression also contains a term coprime to
any prescribed nonzero integer `m`.

For every non-unit `d`, the progression `1 + max |d| 2 * ℤ` avoids the multiples of `d`, so
integers of arbitrarily large absolute value avoid them.

The indices `i < k` at which a modulus `r` divides the term `n + i * d` are counted with the
rounding error kept explicit. When `r` is coprime to `d` they form one residue class modulo `r`,
so there are `k / r` of them up to an error less than one. When the progression is primitive and
`r` shares a factor with `d` there are none. In both cases there are at most `k / r + 1`, also
when `r > k`. These are the remainder terms of a sieve over the terms of a progression, as in
the count of exceptional indices in Bennett and Siksek, *A conjecture of Erdős, supersingular
primes and short character sums*, Proposition 12.3.

## Main results

* `Int.progressionTerm`: the term at a nonnegative index.
* `Int.progressionTerm_add_progressionTerm_of_add_eq`: index pairs with equal sums give term
  pairs with equal sums.
* `Int.progressionTerm_mul_progressionTerm_sub_progressionTerm_mul_progressionTerm_of_add_eq`:
  for such pairs, `tᵢ tₕ - tⱼ tₗ = (i h - j l) d²`.
* `Int.sub_mul_progressionTerm_add_sub_mul_progressionTerm_add_sub_mul_progressionTerm_eq_zero`:
  the linear relation `(h - j) tᵢ + (i - h) tⱼ + (j - i) tₕ = 0` between any three terms.
* `Int.exists_nat_add_mul_pos_odd`: a positive odd term at a nonnegative index.
* `Int.not_dvd_one_add_max_abs_mul`: `d ∤ 1 + max |d| 2 * k` for a non-unit `d`.
* `IsCoprime.exists_isCoprime_add_mul`: a progression `a + ℤ * b` with `a` and `b` coprime
  contains a term coprime to any nonzero `m : ℤ`.
* `Int.gcd_progressionTerm_dvd_dist`: in a primitive progression, the gcd of two terms
  divides the distance between their indices.
* `Int.eq_of_dvd_progressionTerm_of_length_le`: a modulus at least the progression length
  divides at most one term of a primitive progression.
* `Int.exists_dvd_progressionTerm_iff_modEq`: for `d` coprime to `r > 0`, the indices of the
  terms divisible by `r` form one residue class modulo `r`.
* `Int.progressionDvdIndices`: the indices `i < k` at which `r` divides the term.
* `Int.progressionDvdIndices_eq_empty`: in a primitive progression there are none when
  `gcd(d, r) ≠ 1`.
* `Int.card_progressionDvdIndices_le`: in a primitive progression there are at most `k / r + 1`.
* `Int.div_le_card_progressionDvdIndices`, `Int.abs_card_progressionDvdIndices_sub_div_lt`: for
  `d` coprime to `r` there are at least `k / r`, and for `r > 0` their number differs from
  `k / r` by less than one.
-/

public section

namespace Int

/-- The term with zero-based index `i` of the progression starting at `n` with difference `d`. -/
def progressionTerm (n d : ℤ) (i : ℕ) : ℤ := n + i * d

theorem progressionTerm_def (n d : ℤ) (i : ℕ) : n.progressionTerm d i = n + i * d := (rfl)

@[simp] theorem progressionTerm_zero (n d : ℤ) : n.progressionTerm d 0 = n := by
  simp [progressionTerm]

@[simp] theorem progressionTerm_succ (n d : ℤ) (i : ℕ) :
    n.progressionTerm d (i + 1) = n.progressionTerm d i + d := by
  simp [progressionTerm, add_mul, add_assoc]

/-- Index pairs with equal sums give term pairs with equal sums. -/
theorem progressionTerm_add_progressionTerm_of_add_eq (n d : ℤ) {i j h l : ℕ}
    (hs : i + h = j + l) :
    n.progressionTerm d i + n.progressionTerm d h =
      n.progressionTerm d j + n.progressionTerm d l := by
  have hs' : (i : ℤ) + h = j + l := by exact_mod_cast hs
  simp only [progressionTerm_def]
  linear_combination d * hs'

/-- The middle term of three indices in progression is the average of the outer two. -/
theorem progressionTerm_add_progressionTerm_of_add_eq_two_mul (n d : ℤ) {i j h : ℕ}
    (hs : i + h = 2 * j) :
    n.progressionTerm d i + n.progressionTerm d h = 2 * n.progressionTerm d j := by
  rw [two_mul]
  exact progressionTerm_add_progressionTerm_of_add_eq n d (hs.trans (two_mul j))

/-- Index pairs with equal sums give term products differing by the product difference of the
indices times the square of the step: `tᵢ tₕ - tⱼ tₗ = (i h - j l) d²` when `i + h = j + l`. -/
theorem progressionTerm_mul_progressionTerm_sub_progressionTerm_mul_progressionTerm_of_add_eq
    (n d : ℤ) {i j h l : ℕ} (hs : i + h = j + l) :
    n.progressionTerm d i * n.progressionTerm d h -
        n.progressionTerm d j * n.progressionTerm d l =
      ((i : ℤ) * h - j * l) * d ^ 2 := by
  have hs' : (i : ℤ) + h = j + l := by exact_mod_cast hs
  simp only [progressionTerm_def]
  linear_combination n * d * hs'

/-- Any three terms satisfy the linear relation `(h - j) tᵢ + (i - h) tⱼ + (j - i) tₕ = 0`. -/
theorem sub_mul_progressionTerm_add_sub_mul_progressionTerm_add_sub_mul_progressionTerm_eq_zero
    (n d : ℤ) (i j h : ℕ) :
    ((h : ℤ) - j) * n.progressionTerm d i + ((i : ℤ) - h) * n.progressionTerm d j +
      ((j : ℤ) - i) * n.progressionTerm d h = 0 := by
  simp only [progressionTerm_def]
  ring

/-- A progression with positive step contains a positive odd term at a nonnegative index if its
initial term or its step is odd. -/
theorem exists_nat_add_mul_pos_odd (a : ℤ) {c : ℤ} (hc : 0 < c)
    (hodd : Odd a ∨ Odd c) : ∃ j : ℕ, 0 < a + j * c ∧ Odd (a + j * c) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  have hpos : 0 < a + (2 * (n + 1) : ℕ) * c := by
    push_cast
    have : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    nlinarith
  by_cases ha : Odd a
  · refine ⟨2 * (n + 1), hpos, ?_⟩
    have hj : Even (((2 * (n + 1) : ℕ) : ℤ)) := by exact_mod_cast even_two_mul (n + 1)
    exact ha.add_even (hj.mul_right c)
  · have hcodd := hodd.resolve_left ha
    refine ⟨2 * (n + 1) + 1, ?_, ?_⟩
    · push_cast at hpos ⊢
      nlinarith
    · have hj : Odd (((2 * (n + 1) + 1 : ℕ) : ℤ)) := by
        exact_mod_cast odd_two_mul_add_one (n + 1)
      exact (Int.not_odd_iff_even.mp ha).add_odd (hj.mul hcodd)

/-- Every member of the progression `1 + max |d| 2 * ℤ` avoids the multiples of a non-unit `d`.

The modulus is `|d|` in the intended case, `2` being needed only for `d = 0`: there the multiples
of `d` are `{0}` alone, and what has to be said is that `1 + 2 * k` is odd, hence nonzero. -/
theorem not_dvd_one_add_max_abs_mul {d : ℤ} (hd : ¬ IsUnit d) (k : ℤ) :
    ¬ d ∣ 1 + max |d| 2 * k := by
  intro hdvd
  rcases eq_or_ne d 0 with rfl | hd0
  · simp at hdvd
    omega
  · have hd2 : 2 ≤ |d| := by
      have := abs_pos.mpr hd0
      have := isUnit_iff_abs_eq.not.mp hd
      omega
    rw [max_eq_left hd2, add_comm] at hdvd
    exact hd <| isUnit_of_dvd_one <|
      (dvd_add_right (((dvd_abs d d).mpr dvd_rfl).mul_right k)).mp hdvd

/-- The gcd of two terms of a primitive progression divides the distance between their indices.
See Bennett and Siksek, *A conjecture of Erdős, supersingular primes and short character sums*,
Lemma 3.1(i). -/
theorem gcd_progressionTerm_dvd_dist {n d : ℤ} (h : n.gcd d = 1) (i j : ℕ) :
    (n.progressionTerm d i).gcd (n.progressionTerm d j) ∣ Nat.dist i j := by
  simp only [progressionTerm_def]
  let g := (n + i * d).gcd (n + j * d)
  have hcop : IsCoprime (g : ℤ) d :=
    ((Int.isCoprime_iff_gcd_eq_one.mpr h).add_mul_right_left (i : ℤ)).of_isCoprime_of_dvd_left
      (Int.gcd_dvd_left ..)
  have hsub : (g : ℤ) ∣ ((j : ℤ) - i) * d := by
    simpa only [g, sub_mul, add_sub_add_left_eq_sub] using
      dvd_sub (Int.gcd_dvd_right (n + i * d) (n + j * d)) (Int.gcd_dvd_left ..)
  have hdist : ((j : ℤ) - i).natAbs = Nat.dist i j := by
    unfold Nat.dist
    omega
  exact hdist ▸ Int.ofNat_dvd_left.mp (hcop.dvd_of_dvd_mul_right hsub)

/-- A modulus at least the length divides at most one term of a primitive progression. -/
theorem eq_of_dvd_progressionTerm_of_length_le {n d : ℤ} {k q i j : ℕ}
    (h : n.gcd d = 1) (hq : k ≤ q) (hi : i < k) (hj : j < k) (hqi : (q : ℤ) ∣ n.progressionTerm d i)
    (hqj : (q : ℤ) ∣ n.progressionTerm d j) : i = j := by
  by_contra hne
  have := Nat.le_of_dvd (Nat.dist_pos_of_ne hne)
    ((Int.dvd_gcd hqi hqj).trans (gcd_progressionTerm_dvd_dist h i j))
  unfold Nat.dist at this
  omega

/-- In a progression whose difference `d` is coprime to `r > 0`, the indices at which `r` divides
the term form a single residue class modulo `r`. -/
theorem exists_dvd_progressionTerm_iff_modEq (n : ℤ) {d : ℤ} {r : ℕ} (hr : 0 < r)
    (hd : d.gcd r = 1) : ∃ v < r, ∀ i : ℕ, (r : ℤ) ∣ n.progressionTerm d i ↔ i ≡ v [MOD r] := by
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨u, hu⟩ := isUnit_intCast_iff_gcd_eq_one.mpr hd
  refine ⟨(-(n : ZMod r) * ↑u⁻¹).val, ZMod.val_lt _, fun i ↦ ?_⟩
  -- `r` divides the term exactly when it vanishes in `ZMod r`
  have hdvd : (r : ℤ) ∣ n.progressionTerm d i ↔ (n : ZMod r) + i * d = 0 := by
    simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, progressionTerm_def]
  -- solve `n + i * d = 0` for `i` using the unit `u = d`
  have hsolve : (n : ZMod r) + i * d = 0 ↔ (i : ZMod r) = -n * ↑u⁻¹ := by
    rw [Units.eq_mul_inv_iff_mul_eq, hu, add_eq_zero_iff_eq_neg']
  -- an equality of residues in `ZMod r` is a congruence modulo `r`
  rw [hdvd, hsolve, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- The indices `i < k` at which `r` divides the term `n + i * d` of the progression with initial
term `n` and difference `d`. -/
def progressionDvdIndices (n d : ℤ) (k r : ℕ) : Finset ℕ :=
  {i ∈ Finset.range k | (r : ℤ) ∣ n.progressionTerm d i}

section progressionDvdIndices

open Finset

variable {n d : ℤ} {k r s i : ℕ}

theorem progressionDvdIndices_def :
    n.progressionDvdIndices d k r = {i ∈ range k | (r : ℤ) ∣ n.progressionTerm d i} := (rfl)

@[simp] theorem mem_progressionDvdIndices :
    i ∈ n.progressionDvdIndices d k r ↔ i < k ∧ (r : ℤ) ∣ n.progressionTerm d i := by
  simp [progressionDvdIndices_def]

theorem progressionDvdIndices_subset_range : n.progressionDvdIndices d k r ⊆ range k :=
  filter_subset ..

@[simp] theorem progressionDvdIndices_one : n.progressionDvdIndices d k 1 = range k := by
  ext
  simp

/-- The indices at which a multiple of `r` divides the term are among those at which `r` does. -/
theorem progressionDvdIndices_subset_of_dvd (h : r ∣ s) :
    n.progressionDvdIndices d k s ⊆ n.progressionDvdIndices d k r := fun _ hi ↦ by
  rw [mem_progressionDvdIndices] at hi ⊢
  exact ⟨hi.1, (Int.natCast_dvd_natCast.mpr h).trans hi.2⟩

/-- In a primitive progression, `r` divides no term when it shares a factor with the
difference `d`, since a common divisor of `r` and `d` would also divide the initial term. -/
theorem progressionDvdIndices_eq_empty (h : n.gcd d = 1) (hd : d.gcd r ≠ 1) :
    n.progressionDvdIndices d k r = ∅ := by
  refine eq_empty_of_forall_notMem fun i hi ↦ hd (Nat.eq_one_of_dvd_one ?_)
  have hgr : (d.gcd r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have hgd : (d.gcd r : ℤ) ∣ d := Int.gcd_dvd_left ..
  have hgn : (d.gcd r : ℤ) ∣ n := by
    simpa [progressionTerm_def] using
      dvd_sub (hgr.trans (mem_progressionDvdIndices.mp hi).2) (hgd.mul_left i)
  rw [← h]
  exact Int.dvd_gcd hgn hgd

/-- For a difference coprime to `r > 0`, the count is `k / r`, plus one when the residue class
of the indices is among the first `k % r` residues. -/
private theorem exists_card_progressionDvdIndices_eq (hr : 0 < r) (hd : d.gcd r = 1) :
    ∃ v < r, #(n.progressionDvdIndices d k r) = k / r + if v < k % r then 1 else 0 := by
  obtain ⟨v, hv, hiff⟩ := exists_dvd_progressionTerm_iff_modEq n hr hd
  have hI : n.progressionDvdIndices d k r = {i ∈ range k | i ≡ v [MOD r]} :=
    filter_congr fun i _ ↦ hiff i
  refine ⟨v, hv, ?_⟩
  rw [hI, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card k hr, Nat.mod_eq_of_lt hv]

/-- For a difference coprime to `r`, at least `k / r` of the first `k` terms are divisible
by `r`. -/
theorem div_le_card_progressionDvdIndices (hd : d.gcd r = 1) :
    k / r ≤ #(n.progressionDvdIndices d k r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨v, -, hcard⟩ := exists_card_progressionDvdIndices_eq (n := n) (k := k) hr hd
  omega

/-- In a primitive progression, at most `k / r + 1` of the first `k` terms are divisible by `r`.
The extra one is needed even when `r > k`. -/
theorem card_progressionDvdIndices_le (h : n.gcd d = 1) :
    #(n.progressionDvdIndices d k r) ≤ k / r + 1 := by
  by_cases hd : d.gcd r = 1
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · -- `0` divides only a vanishing term, and the difference `d = ±1` is not zero
      have hd0 : d ≠ 0 := by
        rintro rfl
        simp at hd
      rw [Nat.div_zero, zero_add, card_le_one]
      intro i hi j hj
      simp only [mem_progressionDvdIndices, Nat.cast_zero, zero_dvd_iff, progressionTerm_def]
        at hi hj
      exact_mod_cast mul_right_cancel₀ hd0 (by linarith : (i : ℤ) * d = j * d)
    · obtain ⟨v, -, hcard⟩ := exists_card_progressionDvdIndices_eq (n := n) (k := k) hr hd
      split_ifs at hcard <;> omega
  · simp [progressionDvdIndices_eq_empty h hd]

/-- For a difference coprime to `r > 0`, the number of the first `k` terms divisible by `r`
differs from `k / r` by less than one. -/
theorem abs_card_progressionDvdIndices_sub_div_lt {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hr : 0 < r) (hd : d.gcd r = 1) :
    |(#(n.progressionDvdIndices d k r) : K) - k / r| < 1 := by
  obtain ⟨v, -, hcard⟩ := exists_card_progressionDvdIndices_eq (n := n) (k := k) hr hd
  have hr' : (0 : K) < r := by exact_mod_cast hr
  have hk : (k : K) / r = (k / r : ℕ) + (k % r : ℕ) / r := by
    field_simp
    exact_mod_cast (Nat.div_add_mod k r).symm
  have hlt : ((k % r : ℕ) : K) / r < 1 := (div_lt_one hr').mpr (by exact_mod_cast k.mod_lt hr)
  have hnn : 0 ≤ ((k % r : ℕ) : K) / r := by positivity
  rw [hcard, hk, abs_sub_lt_iff]
  split_ifs with hv
  · -- the extra index forces a nonzero remainder `k % r > v ≥ 0`
    have hpos : 0 < ((k % r : ℕ) : K) / r := div_pos (by exact_mod_cast hv.trans_le' v.zero_le) hr'
    push_cast
    constructor <;> linarith
  · push_cast
    constructor <;> linarith

end progressionDvdIndices

end Int

/-- An arithmetic progression `a + ℤ * b` with coprime initial term `a` and step `b` contains a
term coprime to any nonzero integer `m`. The hypothesis `m ≠ 0` is needed because at `m = 0`
coprimality to `m` means `±1`, which `3 + 5 * ℤ` never attains. -/
theorem IsCoprime.exists_isCoprime_add_mul {a b m : ℤ} (hab : IsCoprime a b) (hm : m ≠ 0) :
    ∃ k : ℤ, IsCoprime (a + k * b) m := by
  have : NeZero m.natAbs := ⟨Int.natAbs_ne_zero.mpr hm⟩
  let u : (ZMod b.natAbs)ˣ :=
    ZMod.unitOfIsCoprime a (hab.of_isCoprime_of_dvd_right Int.natAbs_dvd_self)
  obtain ⟨t, ht_cop, ht_eq⟩ := ZMod.exists_isCoprime_mul_intCast_eq m.natAbs u
  rw [ZMod.coe_unitOfIsCoprime] at ht_eq
  obtain ⟨k, hk⟩ : b ∣ t - a := Int.natAbs_dvd.mp
    ((ZMod.intCast_eq_intCast_iff_dvd_sub a t b.natAbs).mp ht_eq.symm)
  have ht : a + k * b = t := by linarith
  have hcop' : IsCoprime t ((m.natAbs : ℤ) * b.natAbs) := by simpa only [Nat.cast_mul] using ht_cop
  exact ⟨k, ht ▸ hcop'.of_mul_right_left.of_isCoprime_of_dvd_right Int.dvd_natAbs_self⟩
