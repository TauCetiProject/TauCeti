/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Fib.Zeckendorf
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Convergents
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio
public import Mathlib.Data.Finsupp.Weight

/-!
# Ostrowski numeration

The convergent denominators `qₖ = ξ.convDen k` are the place values in Ostrowski numeration.
Mathlib’s `Finsupp.weight ξ.convDen b` evaluates a finitely supported string of natural digits.
`TauCeti.IsOstrowskiRep ξ b` requires each partial sum through position `k` to be less than
`qₖ₊₁`. For irrational `ξ`, `TauCeti.isOstrowskiRep_iff` characterizes this by the familiar
three digit conditions: the first digit is less than `a₁`, later digits are at most their
partial quotients, and a maximal digit forces the preceding digit to vanish.

The partial-sum formulation also locates the support from the value: an admissible string
is supported below `k` exactly when its value is less than `qₖ`. This relates digit strings
to the greedy decomposition of integers in convergent denominators.

**Ostrowski's theorem** (`TauCeti.existsUnique_isOstrowskiRep`): when `ξ` is irrational, every
natural number is the value of exactly one admissible digit string. Uniqueness
(`TauCeti.injOn_weight_convDen`) uses only that the `qₖ` are positive and monotone, so it holds
for every real `ξ`. Existence is the greedy algorithm
(`TauCeti.exists_isOstrowskiRep_of_lt_convDen`): the leading digit of `N < qₖ₊₁` is `N / qₖ`,
and the remainder `N % qₖ` is represented below `k`; every `N` is reached because the `qₖ` of an
irrational number tend to infinity. For `√2` the place values are `1, 2, 5, 12, 29, …`, and
`28 = 2 * 12 + 2 * 2`.

For the golden ratio the place values are the Fibonacci numbers and all partial quotients are
`1`, so Ostrowski's representation is Zeckendorf's representation `Nat.zeckendorf`
(`TauCeti.IsOstrowskiRep.goldenRatio_apply`).

The Ostrowski digits of `N` decompose the first `N` points of the rotation by `ξ` into blocks of
lengths `qₖ`; this is how one bounds the discrepancy of the sequence `{j ξ}` by the partial
quotients of `ξ`.

## References

* M. Mittal and D. Sharma, *On the representation of an integer in Ostrowski and recurrence
  numeration systems*, arXiv:2409.06232, §1, conditions (i)–(iii) and equation (2), citing
  Allouche and Shallit, *Automatic Sequences*, Theorem 3.9.1.
* A. Ostrowski, *Bemerkungen zur Theorie der Diophantischen Approximationen*, Abh. Math. Sem.
  Univ. Hamburg 1 (1922), 77–98.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992,
  Theorem 3.3.
-/

public section

namespace TauCeti

open Finset

/-- Each partial sum through position `k` is smaller than the next place value. -/
def IsOstrowskiRep (ξ : ℝ) (b : ℕ →₀ ℕ) : Prop :=
  ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1)

/-- The partial-sum characterization of admissibility. -/
theorem isOstrowskiRep_def (ξ : ℝ) (b : ℕ →₀ ℕ) :
    IsOstrowskiRep ξ b ↔
      ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1) := Iff.rfl

variable {ξ : ℝ} {b : ℕ →₀ ℕ} {k d N : ℕ}

/-- The zero digit string is admissible, even for rational inputs. -/
@[simp]
theorem isOstrowskiRep_zero (ξ : ℝ) : IsOstrowskiRep ξ 0 := by
  intro k
  simpa using ξ.convDen_pos (k + 1)

/-- Since `q₀ = 1`, the condition at `k = 0` is vacuous: `b` is admissible exactly when the
partial sum below every index `k` is less than `qₖ`. -/
theorem isOstrowskiRep_iff_forall_sum_range_lt :
    IsOstrowskiRep ξ b ↔ ∀ k, ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k :=
  ⟨fun h k ↦ k.casesOn (by simp) h, fun h k ↦ h (k + 1)⟩

/-- The partial sum below `k` is smaller than its place value, including at `k = 0`. -/
theorem IsOstrowskiRep.sum_range_lt (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k :=
  isOstrowskiRep_iff_forall_sum_range_lt.1 hb k

/-- The first digit is strictly smaller than the first partial quotient. -/
theorem IsOstrowskiRep.apply_zero_lt (hb : IsOstrowskiRep ξ b)
    (hξ : ¬(GenContFract.of ξ).TerminatedAt 0) :
    b 0 < ξ.partQuot 0 := by
  have h := hb 0
  simpa [Real.convDen_one_eq_partQuot hξ] using h

/-- A digit at a positive index is bounded by its partial quotient. -/
theorem IsOstrowskiRep.apply_succ_le (hb : IsOstrowskiRep ξ b) {k : ℕ}
    (hξ : ¬(GenContFract.of ξ).TerminatedAt (k + 1)) : b (k + 1) ≤ ξ.partQuot (k + 1) := by
  have hsum := hb (k + 1)
  rw [sum_range_succ, Real.convDen_add_two_eq_partQuot_mul_add hξ] at hsum
  have hmono : ξ.convDen k ≤ ξ.convDen (k + 1) := Real.monotone_convDen ξ k.le_succ
  by_contra h
  have hmul := Nat.mul_le_mul_right (ξ.convDen (k + 1)) (Nat.succ_le_of_lt (by omega :
    ξ.partQuot (k + 1) < b (k + 1)))
  simp only [Nat.succ_eq_add_one, add_mul, one_mul] at hmul
  omega

/-- A maximal digit at a positive index forces the preceding digit to be zero. -/
theorem IsOstrowskiRep.apply_eq_zero_of_succ_eq (hb : IsOstrowskiRep ξ b)
    {k : ℕ} (hξ : ¬(GenContFract.of ξ).TerminatedAt (k + 1))
    (h : b (k + 1) = ξ.partQuot (k + 1)) : b k = 0 := by
  have hsum := hb (k + 1)
  rw [sum_range_succ, h, Real.convDen_add_two_eq_partQuot_mul_add hξ] at hsum
  have hterm : b k * ξ.convDen k ≤ ∑ j ∈ range (k + 1), b j * ξ.convDen j :=
    single_le_sum (f := fun j ↦ b j * ξ.convDen j) (fun _ _ ↦ Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self k))
  nlinarith [ξ.convDen_pos k]

/-- The three digit conditions imply all the partial-sum bounds. -/
theorem isOstrowskiRep_of_digits (hξ : Irrational ξ)
    (hzero : b 0 < ξ.partQuot 0)
    (hle : ∀ k, b (k + 1) ≤ ξ.partQuot (k + 1))
    (hmax : ∀ k, b (k + 1) = ξ.partQuot (k + 1) → b k = 0) :
    IsOstrowskiRep ξ b := by
  have hsum (n : ℕ) : ∑ j ∈ range n, b j * ξ.convDen j < ξ.convDen n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simpa [Real.convDen_one_eq_partQuot (hξ.not_of_terminatedAt 0)] using hzero
    | more k ih₀ ih₁ =>
      rw [sum_range_succ, Real.convDen_add_two_eq_partQuot_mul_add
        (hξ.not_of_terminatedAt (k + 1))]
      rcases (hle k).eq_or_lt with heq | hlt
      · have hprev := hmax k heq
        rw [sum_range_succ, hprev, zero_mul, add_zero, heq]
        omega
      · have hmul := Nat.mul_le_mul_right (ξ.convDen (k + 1))
          (Nat.succ_le_of_lt hlt)
        nlinarith
  exact fun k ↦ hsum (k + 1)

/-- Ostrowski admissibility is equivalent to the three digit conditions: the first digit
is strictly bounded, later digits are bounded, and a maximal digit has a zero predecessor. -/
theorem isOstrowskiRep_iff (hξ : Irrational ξ) :
    IsOstrowskiRep ξ b ↔
      b 0 < ξ.partQuot 0 ∧ (∀ k, b (k + 1) ≤ ξ.partQuot (k + 1)) ∧
        ∀ k, b (k + 1) = ξ.partQuot (k + 1) → b k = 0 := by
  exact ⟨fun hb ↦ ⟨hb.apply_zero_lt (hξ.not_of_terminatedAt 0),
    fun k ↦ hb.apply_succ_le (hξ.not_of_terminatedAt (k + 1)),
    fun k ↦ hb.apply_eq_zero_of_succ_eq (hξ.not_of_terminatedAt (k + 1))⟩,
    fun ⟨hzero, hle, hmax⟩ ↦
      isOstrowskiRep_of_digits hξ hzero hle hmax⟩

/-! ### Values of digit strings -/

/-- The value of a digit string supported below `k` is its partial sum up to `k`. -/
theorem weight_convDen_eq_sum_range (h : b.support ⊆ range k) :
    Finsupp.weight ξ.convDen b = ∑ j ∈ range k, b j * ξ.convDen j := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset b h (fun j c ↦ c • ξ.convDen j)
    (by simp)]
  simp only [smul_eq_mul]

/-- Every partial sum of a digit string is at most its value. -/
theorem sum_range_le_weight_convDen (ξ : ℝ) (b : ℕ →₀ ℕ) (k : ℕ) :
    ∑ j ∈ range k, b j * ξ.convDen j ≤ Finsupp.weight ξ.convDen b := by
  obtain ⟨K, hK⟩ := b.support.exists_nat_subset_range
  rw [weight_convDen_eq_sum_range (hK.trans (range_subset_range.2 (le_max_right k K)))]
  exact sum_le_sum_of_subset (range_subset_range.2 (le_max_left k K))

/-- An admissible string is supported below `k` exactly when its value is smaller than `qₖ`.
No irrationality hypothesis is needed for this support criterion. -/
theorem IsOstrowskiRep.support_subset_range_iff (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    b.support ⊆ range k ↔ Finsupp.weight ξ.convDen b < ξ.convDen k := by
  refine ⟨fun hs ↦ weight_convDen_eq_sum_range hs ▸ hb.sum_range_lt k, fun h j hj ↦ ?_⟩
  apply mem_range.mpr
  by_contra hjk
  exact (not_le_of_gt h) ((Real.monotone_convDen ξ (by omega : k ≤ j)).trans
    (Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.mp hj)))

/-- Adding a digit at position `k` to a string supported below `k` gives a string supported
below `k + 1`. -/
theorem support_add_single_subset_range (h : b.support ⊆ range k) :
    (b + Finsupp.single k d).support ⊆ range (k + 1) :=
  Finsupp.support_add.trans <| union_subset (h.trans (range_subset_range.2 k.le_succ))
    (Finsupp.support_single_subset.trans (by simp))

/-- Appending a top digit: if `b` is supported below `k`, then `b + single k d` is admissible
exactly when `b` is admissible and its value plus `d * qₖ` is less than `qₖ₊₁`. -/
theorem isOstrowskiRep_add_single_iff (h : b.support ⊆ range k) :
    IsOstrowskiRep ξ (b + Finsupp.single k d) ↔
      IsOstrowskiRep ξ b ∧ Finsupp.weight ξ.convDen b + d * ξ.convDen k < ξ.convDen (k + 1) := by
  have hsupp := support_add_single_subset_range (d := d) h
  have hval : Finsupp.weight ξ.convDen (b + Finsupp.single k d) =
      Finsupp.weight ξ.convDen b + d * ξ.convDen k := by
    simp [Finsupp.weight_single]
  -- Below `k + 1` the partial sums of `b` and `b + single k d` agree.
  have hlow : ∀ j ≤ k, ∑ i ∈ range j, (b + Finsupp.single k d) i * ξ.convDen i =
      ∑ i ∈ range j, b i * ξ.convDen i := fun j hj ↦ sum_congr rfl fun i hi ↦ by
    simp [(mem_range.1 hi |>.trans_le hj).ne']
  simp only [isOstrowskiRep_iff_forall_sum_range_lt]
  refine ⟨fun hc ↦ ⟨fun j ↦ (sum_le_sum fun i _ ↦ ?_).trans_lt (hc j), ?_⟩, fun ⟨hb, hd⟩ j ↦ ?_⟩
  · exact Nat.mul_le_mul_right _ (by simp)
  · rw [← hval, weight_convDen_eq_sum_range hsupp]
    exact hc (k + 1)
  · rcases le_or_gt j k with hj | hj
    · exact hlow j hj ▸ hb j
    · calc ∑ i ∈ range j, (b + Finsupp.single k d) i * ξ.convDen i
          ≤ Finsupp.weight ξ.convDen (b + Finsupp.single k d) := sum_range_le_weight_convDen ξ _ j
        _ < ξ.convDen (k + 1) := hval ▸ hd
        _ ≤ ξ.convDen j := Real.monotone_convDen ξ hj

/-! ### Existence and uniqueness -/

/-- **Greedy algorithm.** Every `N < qₖ` is the value of an admissible string supported
below `k`. -/
theorem exists_isOstrowskiRep_of_lt_convDen (hN : N < ξ.convDen k) :
    ∃ b, IsOstrowskiRep ξ b ∧ b.support ⊆ range k ∧ Finsupp.weight ξ.convDen b = N := by
  induction k generalizing N with
  | zero => exact ⟨0, isOstrowskiRep_zero ξ, by simp, by simp_all⟩
  | succ k ih =>
    have hq := ξ.convDen_pos k
    obtain ⟨b, hb, hsupp, hval⟩ := ih (Nat.mod_lt N hq)
    have hN' : Finsupp.weight ξ.convDen b + N / ξ.convDen k * ξ.convDen k = N := by
      rw [hval, mul_comm, Nat.mod_add_div]
    exact ⟨b + Finsupp.single k (N / ξ.convDen k),
      (isOstrowskiRep_add_single_iff hsupp).2 ⟨hb, hN'.symm ▸ hN⟩,
      support_add_single_subset_range hsupp, by simpa [Finsupp.weight_single] using hN'⟩

/-- Splitting off the top digit: an admissible string supported below `k + 1` is
`b.erase k + single k (b k)`, where `b.erase k` is admissible of value `N % qₖ` and
`b k = N / qₖ`. -/
private theorem IsOstrowskiRep.div_mod (hb : IsOstrowskiRep ξ b) (h : b.support ⊆ range (k + 1)) :
    IsOstrowskiRep ξ (b.erase k) ∧ (b.erase k).support ⊆ range k ∧
      b k = Finsupp.weight ξ.convDen b / ξ.convDen k ∧
      Finsupp.weight ξ.convDen (b.erase k) = Finsupp.weight ξ.convDen b % ξ.convDen k := by
  have herase : (b.erase k).support ⊆ range k := by
    intro j hj
    rw [Finsupp.support_erase, mem_erase] at hj
    have := mem_range.1 (h hj.2)
    rw [mem_range]
    omega
  have hdecomp := Finsupp.erase_add_single k b
  obtain ⟨hb', -⟩ := (isOstrowskiRep_add_single_iff (d := b k) herase).1 (hdecomp.symm ▸ hb)
  have hlt := (hb'.support_subset_range_iff k).1 herase
  have hval : Finsupp.weight ξ.convDen b =
      Finsupp.weight ξ.convDen (b.erase k) + ξ.convDen k * b k := by
    conv_lhs => rw [← hdecomp]
    simp [Finsupp.weight_single, mul_comm]
  obtain ⟨hdiv, hmod⟩ := (Nat.div_mod_unique (ξ.convDen_pos k)).2 ⟨hval.symm, hlt⟩
  exact ⟨hb', herase, hdiv.symm, hmod.symm⟩

/-- **Uniqueness of Ostrowski representations.** Two admissible strings with the same value
are equal. This holds for every real `ξ`. -/
theorem injOn_weight_convDen (ξ : ℝ) :
    Set.InjOn (Finsupp.weight ξ.convDen) {b | IsOstrowskiRep ξ b} := by
  intro b hb c hc hbc
  obtain ⟨k, hk⟩ := (b.support ∪ c.support).exists_nat_subset_range
  induction k generalizing b c with
  | zero =>
    simp only [range_zero, subset_empty, union_eq_empty, Finsupp.support_eq_empty] at hk
    rw [hk.1, hk.2]
  | succ k ih =>
    obtain ⟨hb', hbs, hbk, hbv⟩ := IsOstrowskiRep.div_mod hb
      (subset_union_left.trans hk)
    obtain ⟨hc', hcs, hck, hcv⟩ := IsOstrowskiRep.div_mod hc
      (subset_union_right.trans hk)
    rw [← Finsupp.erase_add_single k b, ← Finsupp.erase_add_single k c,
      ih hb' hc' (by rw [hbv, hcv, hbc]) (union_subset hbs hcs), hbk, hck, hbc]

/-- **Ostrowski's theorem.** For irrational `ξ`, every natural number `N` has exactly one
Ostrowski representation: there is exactly one admissible digit string `b` with
`∑ₖ b k * ξ.convDen k = N`. -/
theorem existsUnique_isOstrowskiRep (hξ : Irrational ξ) (N : ℕ) :
    ∃! b : ℕ →₀ ℕ, IsOstrowskiRep ξ b ∧ Finsupp.weight ξ.convDen b = N := by
  have hN : N < ξ.convDen (N + 2) :=
    Nat.lt_of_succ_le ((Real.strictMono_convDen_succ hξ).id_le (N + 1))
  obtain ⟨b, hb, -, hval⟩ := exists_isOstrowskiRep_of_lt_convDen hN
  exact ⟨b, ⟨hb, hval⟩, fun c ⟨hc, hcv⟩ ↦ injOn_weight_convDen ξ hc hb (hcv.trans hval.symm)⟩

/-! ### The golden ratio and Zeckendorf's representation

The convergent denominators of `φ` are `qₖ = fib (k + 1)` and all its partial quotients are `1`,
so an admissible string for `φ` has digits in `{0, 1}`, a zero digit at `q₀ = q₁ = 1`, and no two
consecutive nonzero digits. These are Zeckendorf's representations, and the index `k + 1` of
`Nat.zeckendorf` corresponds to the digit position `k`.
-/

open scoped goldenRatio

/-- The digit string with a digit `1` at position `i - 1` for each entry `i` of `l`. -/
private noncomputable def zeckendorfDigits (l : List ℕ) : ℕ →₀ ℕ :=
  (l.map fun i ↦ Finsupp.single (i - 1) 1).sum

/-- If the entries of `l` are positive, the digit of `zeckendorfDigits l` at `k` counts the
occurrences of `k + 1` in `l`. -/
private theorem zeckendorfDigits_apply {l : List ℕ} (hl : ∀ i ∈ l, 1 ≤ i) (k : ℕ) :
    zeckendorfDigits l k = l.count (k + 1) := by
  induction l with
  | nil => simp [zeckendorfDigits]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    rw [zeckendorfDigits, List.map_cons, List.sum_cons, Finsupp.add_apply, ← zeckendorfDigits,
      ih fun i hi ↦ hl i (List.mem_cons_of_mem a hi), List.count_cons, Finsupp.single_apply]
    by_cases h : a = k + 1
    · simp [h, add_comm]
    · simp [h, show a - 1 ≠ k by omega]

/-- A Zeckendorf representation `l` gives the admissible string `zeckendorfDigits l` for `φ` of
value `∑ i ∈ l, fib i`. -/
private theorem isOstrowskiRep_zeckendorfDigits {l : List ℕ} (hl : l.IsZeckendorfRep) :
    IsOstrowskiRep φ (zeckendorfDigits l) ∧
      Finsupp.weight (Real.convDen φ) (zeckendorfDigits l) = (l.map Nat.fib).sum := by
  induction l with
  | nil => simp [zeckendorfDigits]
  | cons a l ih =>
    obtain ⟨ha, hlt, htail⟩ := List.isZeckendorfRep_cons_iff.1 hl
    obtain ⟨ihrep, ihval⟩ := ih htail
    have hdig : zeckendorfDigits (a :: l) = zeckendorfDigits l + Finsupp.single (a - 1) 1 := by
      rw [zeckendorfDigits, List.map_cons, List.sum_cons, add_comm, ← zeckendorfDigits]
    have hval : Finsupp.weight (Real.convDen φ) (zeckendorfDigits (a :: l)) =
        Finsupp.weight (Real.convDen φ) (zeckendorfDigits l) + Nat.fib a := by
      rw [hdig, map_add, Finsupp.weight_single, convDen_goldenRatio, one_smul,
        Nat.sub_add_cancel (by omega)]
    -- The digits of the tail sit below `a - 1`, since its entries are at most `a - 2`.
    have hsupp : (zeckendorfDigits l).support ⊆ range (a - 1) := fun k hk ↦ by
      rw [Finsupp.mem_support_iff,
        zeckendorfDigits_apply fun i hi ↦ (htail.two_le hi).trans' one_le_two, Ne,
        List.count_eq_zero, not_not] at hk
      have := hlt _ hk
      rw [mem_range]
      omega
    refine ⟨hdig ▸ (isOstrowskiRep_add_single_iff hsupp).2 ⟨ihrep, ?_⟩,
      by simp [hval, ihval, add_comm]⟩
    rw [ihval, convDen_goldenRatio, convDen_goldenRatio, one_mul, Nat.sub_add_cancel (by omega)]
    have hsum : (l.map Nat.fib).sum < Nat.fib (a - 1) :=
      htail.sum_fib_lt fun x hx ↦ by
        rcases List.mem_append.1 (List.mem_of_mem_head? hx) with hx | hx
        · have := hlt x hx
          omega
        · rw [List.mem_singleton.1 hx]
          omega
    rw [Nat.fib_add_one (by omega)]
    omega

/-- **Ostrowski meets Zeckendorf.** For the golden ratio, whose convergent denominators are
`qₖ = fib (k + 1)`, the Ostrowski representation of `N` is its Zeckendorf representation: the
digit at position `k` is `1` when the index `k + 1` occurs in `Nat.zeckendorf N`, and `0`
otherwise. Since `Nat.zeckendorf N` lists indices of at least `2`, the digit at position `0`
is always `0`. -/
theorem IsOstrowskiRep.goldenRatio_apply {b : ℕ →₀ ℕ} (hb : IsOstrowskiRep φ b) (k : ℕ) :
    b k = if k + 1 ∈ Nat.zeckendorf (Finsupp.weight (Real.convDen φ) b) then 1 else 0 := by
  set l := Nat.zeckendorf (Finsupp.weight (Real.convDen φ) b)
  have hl : l.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  obtain ⟨hrep, hval⟩ := isOstrowskiRep_zeckendorfDigits hl
  have hbl : b = zeckendorfDigits l :=
    injOn_weight_convDen φ hb hrep (by rw [hval, Nat.sum_zeckendorf_fib])
  -- Every digit of an admissible string for `φ` is at most `1`.
  have hle : b k ≤ 1 := by
    obtain ⟨h₀, hle, -⟩ := (isOstrowskiRep_iff Real.goldenRatio_irrational).1 hb
    rcases k with _ | k
    · simpa using h₀.le
    · simpa using hle k
  rw [hbl, zeckendorfDigits_apply fun i hi ↦ (hl.two_le hi).trans' one_le_two] at hle ⊢
  split_ifs with hk
  · exact le_antisymm hle (List.count_pos_iff.2 hk)
  · exact List.count_eq_zero.2 hk

end TauCeti
