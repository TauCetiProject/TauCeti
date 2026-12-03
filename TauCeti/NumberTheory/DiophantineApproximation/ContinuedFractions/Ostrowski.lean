/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Fib.Zeckendorf
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.GoldenRatio

/-!
# Ostrowski numeration

Let `q₀ = 1, q₁, q₂, …` be the denominators `ξ.convDen k` of the convergents of a real number `ξ`.
A digit string is a finitely supported `b : ℕ →₀ ℕ`, where `b k` is the digit of `qₖ`; its value
is `∑ₖ b k * qₖ`. The string is an *Ostrowski representation* when every partial sum is smaller
than the next denominator:

  `b 0 * q₀ + ⋯ + b k * qₖ < qₖ₊₁` for every `k`.

**Ostrowski's theorem**: when `ξ` is irrational, every natural number is the value of exactly one
Ostrowski representation. In terms of the partial quotients `aₖ₊₁ = ξ.partQuot k`, the partial-sum
condition says that `b 0 < a₁`, that `b k ≤ aₖ₊₁` for `k ≥ 1`, and that `b k = aₖ₊₁` forces
`b (k - 1) = 0`. For the golden ratio the denominators are the Fibonacci numbers and this is
Zeckendorf's representation; for `√2` they are `1, 2, 5, 12, 29, …`, and `28 = 2 * 12 + 2 * 2`.

The Ostrowski digits of `N` decompose the first `N` points of the rotation by `ξ` into blocks of
lengths `qₖ`; this is how one bounds the discrepancy of the sequence `{j ξ}` by the partial
quotients of `ξ`.

Uniqueness and `Real.IsOstrowskiRep.support_subset_range_iff` use only that the `qₖ` are positive
and monotone, so they hold for every real `ξ`. Existence is the greedy algorithm: the leading
digit of `N < qₖ₊₁` is `N / qₖ`, and the remainder `N % qₖ` is represented below `k`; every `N` is
reached because the `qₖ` of an irrational number tend to infinity.

## Main definitions

* `Real.ostrowskiValue ξ b`: the value `∑ₖ b k * ξ.convDen k` of the digit string `b`.
* `Real.IsOstrowskiRep ξ b`: every partial sum `∑_{j ≤ k} b j * ξ.convDen j` is less than
  `ξ.convDen (k + 1)`.

## Main statements

* `Real.isOstrowskiRep_iff`: for irrational `ξ`, the partial-sum condition is equivalent to the
  three digit conditions in terms of `ξ.partQuot`.
* `Real.IsOstrowskiRep.support_subset_range_iff`: a representation is supported below `k` exactly
  when its value is less than `ξ.convDen k`.
* `Real.injOn_ostrowskiValue`: distinct representations have distinct values.
* `Real.existsUnique_isOstrowskiRep`: for irrational `ξ`, every natural number has exactly one
  Ostrowski representation.
* `Real.IsOstrowskiRep.goldenRatio_apply`: for the golden ratio, the Ostrowski representation is
  Zeckendorf's representation `Nat.zeckendorf`.

## References

* A. Ostrowski, *Bemerkungen zur Theorie der Diophantischen Approximationen*, Abh. Math. Sem.
  Univ. Hamburg 1 (1922), 77–98.
* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  Theorem 3.9.1.
* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, SIAM, 1992,
  Theorem 3.3.
-/

public section

open Finset

namespace Real

variable {ξ : ℝ} {b : ℕ →₀ ℕ} {k d N : ℕ}

/-! ### Digit strings and their values -/

/-- The value `∑ₖ b k * qₖ` of the digit string `b` in the convergent denominators
`qₖ = ξ.convDen k` of `ξ`. -/
noncomputable def ostrowskiValue (ξ : ℝ) (b : ℕ →₀ ℕ) : ℕ :=
  b.sum fun k d ↦ d * ξ.convDen k

theorem ostrowskiValue_def (ξ : ℝ) (b : ℕ →₀ ℕ) :
    ostrowskiValue ξ b = b.sum fun k d ↦ d * ξ.convDen k := (rfl)

@[simp]
theorem ostrowskiValue_zero (ξ : ℝ) : ostrowskiValue ξ 0 = 0 := by
  simp [ostrowskiValue_def]

@[simp]
theorem ostrowskiValue_single (ξ : ℝ) (k d : ℕ) :
    ostrowskiValue ξ (Finsupp.single k d) = d * ξ.convDen k := by
  simp [ostrowskiValue_def]

@[simp]
theorem ostrowskiValue_add (ξ : ℝ) (b c : ℕ →₀ ℕ) :
    ostrowskiValue ξ (b + c) = ostrowskiValue ξ b + ostrowskiValue ξ c :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

/-- The value of a digit string supported below `k` is its partial sum up to `k`. -/
theorem ostrowskiValue_eq_sum_range (h : b.support ⊆ range k) :
    ostrowskiValue ξ b = ∑ j ∈ range k, b j * ξ.convDen j :=
  Finsupp.sum_of_support_subset b h _ fun _ _ ↦ zero_mul _

/-- Every partial sum of a digit string is at most its value. -/
theorem sum_range_le_ostrowskiValue (ξ : ℝ) (b : ℕ →₀ ℕ) (k : ℕ) :
    ∑ j ∈ range k, b j * ξ.convDen j ≤ ostrowskiValue ξ b := by
  obtain ⟨K, hK⟩ := b.support.exists_nat_subset_range
  rw [ostrowskiValue_eq_sum_range (hK.trans (range_subset_range.2 (le_max_right k K)))]
  exact sum_le_sum_of_subset (range_subset_range.2 (le_max_left k K))

/-- A single digit contributes at most the value of the string. -/
theorem mul_convDen_le_ostrowskiValue (ξ : ℝ) (b : ℕ →₀ ℕ) (k : ℕ) :
    b k * ξ.convDen k ≤ ostrowskiValue ξ b :=
  (single_le_sum (f := fun j ↦ b j * ξ.convDen j) (fun _ _ ↦ Nat.zero_le _)
    (self_mem_range_succ k)).trans (sum_range_le_ostrowskiValue ξ b (k + 1))

/-! ### Ostrowski representations -/

/-- The digit string `b` is an *Ostrowski representation* for `ξ` when every partial sum
`b 0 * q₀ + ⋯ + b k * qₖ` is less than the next convergent denominator `qₖ₊₁ = ξ.convDen (k + 1)`.
For irrational `ξ`, `Real.isOstrowskiRep_iff` restates this as conditions on the digits. -/
def IsOstrowskiRep (ξ : ℝ) (b : ℕ →₀ ℕ) : Prop :=
  ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1)

theorem isOstrowskiRep_def :
    IsOstrowskiRep ξ b ↔ ∀ k, ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1) :=
  Iff.rfl

/-- Since `q₀ = 1`, the condition at `k = 0` is vacuous: `b` is a representation exactly when
the partial sum below every index `k` is less than `qₖ`. -/
theorem isOstrowskiRep_iff_forall_sum_range_lt :
    IsOstrowskiRep ξ b ↔ ∀ k, ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k :=
  ⟨fun h k ↦ k.casesOn (by simp) h, fun h k ↦ h (k + 1)⟩

theorem IsOstrowskiRep.sum_range_lt (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k :=
  isOstrowskiRep_iff_forall_sum_range_lt.1 hb k

@[simp]
theorem isOstrowskiRep_zero (ξ : ℝ) : IsOstrowskiRep ξ 0 := fun k ↦ by
  simpa using convDen_pos ξ (k + 1)

/-- A representation is supported below `k` exactly when its value is less than `qₖ`. In
particular the leading digit of a representation of `N ≥ 1` sits at the largest `l` with
`qₗ ≤ N`. -/
theorem IsOstrowskiRep.support_subset_range_iff (hb : IsOstrowskiRep ξ b) (k : ℕ) :
    b.support ⊆ range k ↔ ostrowskiValue ξ b < ξ.convDen k := by
  refine ⟨fun h ↦ ostrowskiValue_eq_sum_range h ▸ hb.sum_range_lt k, fun h j hj ↦ ?_⟩
  rw [mem_range]
  by_contra hjk
  have hbj : 1 ≤ b j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  have := mul_convDen_le_ostrowskiValue ξ b j
  have := monotone_convDen ξ (not_lt.1 hjk)
  nlinarith

/-- Appending a top digit: if `b` is supported below `k`, then `b + single k d` is a
representation exactly when `b` is one and `ostrowskiValue ξ b + d * qₖ < qₖ₊₁`. -/
theorem isOstrowskiRep_add_single_iff (h : b.support ⊆ range k) :
    IsOstrowskiRep ξ (b + Finsupp.single k d) ↔
      IsOstrowskiRep ξ b ∧ ostrowskiValue ξ b + d * ξ.convDen k < ξ.convDen (k + 1) := by
  have hsupp : (b + Finsupp.single k d).support ⊆ range (k + 1) :=
    Finsupp.support_add.trans <| union_subset (h.trans (range_subset_range.2 k.le_succ))
      (Finsupp.support_single_subset.trans (by simp))
  have hval : ostrowskiValue ξ (b + Finsupp.single k d) = ostrowskiValue ξ b + d * ξ.convDen k :=
    by simp
  -- Below `k + 1` the partial sums of `b` and `b + single k d` agree.
  have hlow : ∀ j ≤ k, ∑ i ∈ range j, (b + Finsupp.single k d) i * ξ.convDen i =
      ∑ i ∈ range j, b i * ξ.convDen i := fun j hj ↦ sum_congr rfl fun i hi ↦ by
    simp [(mem_range.1 hi |>.trans_le hj).ne']
  simp only [isOstrowskiRep_iff_forall_sum_range_lt]
  refine ⟨fun hc ↦ ⟨fun j ↦ (sum_le_sum fun i _ ↦ ?_).trans_lt (hc j), ?_⟩, fun ⟨hb, hd⟩ j ↦ ?_⟩
  · exact Nat.mul_le_mul_right _ (by simp)
  · rw [← hval, ostrowskiValue_eq_sum_range hsupp]
    exact hc (k + 1)
  · rcases le_or_gt j k with hj | hj
    · exact hlow j hj ▸ hb j
    · calc ∑ i ∈ range j, (b + Finsupp.single k d) i * ξ.convDen i
          ≤ ostrowskiValue ξ (b + Finsupp.single k d) := sum_range_le_ostrowskiValue ξ _ j
        _ < ξ.convDen (k + 1) := hval ▸ hd
        _ ≤ ξ.convDen j := monotone_convDen ξ hj

/-! ### Existence and uniqueness -/

/-- **Greedy algorithm.** Every `N < qₖ` is the value of a representation supported below `k`. -/
theorem exists_isOstrowskiRep_of_lt_convDen (hN : N < ξ.convDen k) :
    ∃ b, IsOstrowskiRep ξ b ∧ b.support ⊆ range k ∧ ostrowskiValue ξ b = N := by
  induction k generalizing N with
  | zero => exact ⟨0, isOstrowskiRep_zero ξ, by simp, by simp_all⟩
  | succ k ih =>
    have hq := convDen_pos ξ k
    obtain ⟨b, hb, hsupp, hval⟩ := ih (Nat.mod_lt N hq)
    have hN' : ostrowskiValue ξ b + N / ξ.convDen k * ξ.convDen k = N := by
      rw [hval, mul_comm, Nat.mod_add_div]
    refine ⟨b + Finsupp.single k (N / ξ.convDen k),
      (isOstrowskiRep_add_single_iff hsupp).2 ⟨hb, hN'.symm ▸ hN⟩, ?_, by simpa using hN'⟩
    exact Finsupp.support_add.trans <| union_subset (hsupp.trans (range_subset_range.2 k.le_succ))
      (Finsupp.support_single_subset.trans (by simp))

/-- Splitting off the top digit: a representation supported below `k + 1` is
`b.erase k + single k (b k)`, where `b.erase k` is a representation of value `N % qₖ` and
`b k = N / qₖ`. -/
private theorem IsOstrowskiRep.div_mod (hb : IsOstrowskiRep ξ b) (h : b.support ⊆ range (k + 1)) :
    IsOstrowskiRep ξ (b.erase k) ∧ (b.erase k).support ⊆ range k ∧
      b k = ostrowskiValue ξ b / ξ.convDen k ∧
      ostrowskiValue ξ (b.erase k) = ostrowskiValue ξ b % ξ.convDen k := by
  have herase : (b.erase k).support ⊆ range k := by
    intro j hj
    rw [Finsupp.support_erase, mem_erase] at hj
    have := mem_range.1 (h hj.2)
    rw [mem_range]
    omega
  have hdecomp := Finsupp.erase_add_single k b
  obtain ⟨hb', -⟩ := (isOstrowskiRep_add_single_iff (d := b k) herase).1 (hdecomp.symm ▸ hb)
  have hlt := (hb'.support_subset_range_iff k).1 herase
  have hval : ostrowskiValue ξ b = ostrowskiValue ξ (b.erase k) + ξ.convDen k * b k := by
    conv_lhs => rw [← hdecomp]
    simp [mul_comm]
  obtain ⟨hdiv, hmod⟩ := (Nat.div_mod_unique (convDen_pos ξ k)).2 ⟨hval.symm, hlt⟩
  exact ⟨hb', herase, hdiv.symm, hmod.symm⟩

/-- **Uniqueness of Ostrowski representations.** Two representations with the same value are
equal. This holds for every real `ξ`. -/
theorem injOn_ostrowskiValue (ξ : ℝ) :
    Set.InjOn (ostrowskiValue ξ) {b | IsOstrowskiRep ξ b} := by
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
Ostrowski representation: there is exactly one digit string `b` with `IsOstrowskiRep ξ b` and
`∑ₖ b k * ξ.convDen k = N`. -/
theorem existsUnique_isOstrowskiRep (hξ : Irrational ξ) (N : ℕ) :
    ∃! b : ℕ →₀ ℕ, IsOstrowskiRep ξ b ∧ ostrowskiValue ξ b = N := by
  have hN : N < ξ.convDen (N + 2) :=
    Nat.lt_of_succ_le ((strictMono_convDen_succ hξ).id_le (N + 1))
  obtain ⟨b, hb, -, hval⟩ := exists_isOstrowskiRep_of_lt_convDen hN
  exact ⟨b, ⟨hb, hval⟩, fun c ⟨hc, hcv⟩ ↦ injOn_ostrowskiValue ξ hc hb (hcv.trans hval.symm)⟩

/-! ### The digit conditions -/

/-- **The digit conditions.** For irrational `ξ`, with partial quotients `aₖ₊₁ = ξ.partQuot k`,
a digit string `b` is an Ostrowski representation exactly when `b 0 < a₁`, `b k ≤ aₖ₊₁` for
`k ≥ 1`, and `b k = aₖ₊₁` implies `b (k - 1) = 0` for `k ≥ 1`. -/
theorem isOstrowskiRep_iff (hξ : Irrational ξ) :
    IsOstrowskiRep ξ b ↔
      b 0 < ξ.partQuot 0 ∧ (∀ k, b (k + 1) ≤ ξ.partQuot (k + 1)) ∧
        ∀ k, b (k + 1) = ξ.partQuot (k + 1) → b k = 0 := by
  have hq₁ := convDen_one_eq_partQuot (hξ.not_of_terminatedAt 0)
  have hq k := convDen_add_two_eq_partQuot_mul_add (hξ.not_of_terminatedAt (k + 1))
  have hmono (k : ℕ) : ξ.convDen k ≤ ξ.convDen (k + 1) := monotone_convDen ξ k.le_succ
  rw [isOstrowskiRep_iff_forall_sum_range_lt]
  refine ⟨fun h ↦ ⟨?_, fun k ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h₀, hle, hzero⟩ ↦ ?_⟩
  · simpa [hq₁] using h 1
  · have := h (k + 2)
    rw [sum_range_succ, hq] at this
    by_contra! hlt
    have := Nat.mul_le_mul_right (ξ.convDen (k + 1)) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    have := hmono k
    omega
  · have := h (k + 2)
    rw [sum_range_succ, sum_range_succ, hq, hk] at this
    by_contra hbk
    have := Nat.mul_le_mul_right (ξ.convDen k) (Nat.one_le_iff_ne_zero.2 hbk)
    rw [one_mul] at this
    omega
  · -- By induction, the partial sums below `k` and below `k + 1` are less than `qₖ` and `qₖ₊₁`.
    have key k : ∑ j ∈ range k, b j * ξ.convDen j < ξ.convDen k ∧
        ∑ j ∈ range (k + 1), b j * ξ.convDen j < ξ.convDen (k + 1) := by
      induction k with
      | zero => simpa [hq₁] using h₀
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [sum_range_succ, hq]
        rcases (hle k).lt_or_eq with hlt | heq
        · have := Nat.mul_le_mul_right (ξ.convDen (k + 1)) hlt
          nlinarith [ih.2]
        · rw [sum_range_succ, hzero k heq, heq]
          linarith [ih.1]
    exact fun k ↦ (key k).1

/-! ### The golden ratio and Zeckendorf's representation

The convergent denominators of `φ` are `qₖ = fib (k + 1)` and all its partial quotients are `1`,
so a representation for `φ` has digits in `{0, 1}`, a zero digit at `q₀ = q₁ = 1`, and no two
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

/-- A Zeckendorf representation `l` gives the Ostrowski representation `zeckendorfDigits l` for
`φ` of value `∑ i ∈ l, fib i`. -/
private theorem isOstrowskiRep_zeckendorfDigits {l : List ℕ} (hl : l.IsZeckendorfRep) :
    IsOstrowskiRep φ (zeckendorfDigits l) ∧
      ostrowskiValue φ (zeckendorfDigits l) = (l.map Nat.fib).sum := by
  have hq (k : ℕ) : convDen φ k = Nat.fib (k + 1) := by
    rw [convDen_def, TauCeti.den_convergent_goldenRatio]
  induction l with
  | nil => simp [zeckendorfDigits]
  | cons a l ih =>
    obtain ⟨ha, hlt, htail⟩ := List.isZeckendorfRep_cons_iff.1 hl
    obtain ⟨ihrep, ihval⟩ := ih htail
    have hdig : zeckendorfDigits (a :: l) = zeckendorfDigits l + Finsupp.single (a - 1) 1 := by
      rw [zeckendorfDigits, List.map_cons, List.sum_cons, add_comm, ← zeckendorfDigits]
    have hval : ostrowskiValue φ (zeckendorfDigits (a :: l)) =
        ostrowskiValue φ (zeckendorfDigits l) + Nat.fib a := by
      rw [hdig, ostrowskiValue_add, ostrowskiValue_single, hq, one_mul,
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
    rw [ihval, hq, hq, one_mul, Nat.sub_add_cancel (by omega)]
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
digit of `qₖ` is `1` when `fib (k + 1)` occurs in the Zeckendorf representation of `N`, and `0`
otherwise. -/
theorem IsOstrowskiRep.goldenRatio_apply {b : ℕ →₀ ℕ} (hb : IsOstrowskiRep φ b) (k : ℕ) :
    b k = if k + 1 ∈ Nat.zeckendorf (ostrowskiValue φ b) then 1 else 0 := by
  set l := Nat.zeckendorf (ostrowskiValue φ b)
  have hl : l.IsZeckendorfRep := Nat.isZeckendorfRep_zeckendorf _
  obtain ⟨hrep, hval⟩ := isOstrowskiRep_zeckendorfDigits hl
  have hbl : b = zeckendorfDigits l :=
    injOn_ostrowskiValue φ hb hrep (by rw [hval, Nat.sum_zeckendorf_fib])
  -- Every digit of a representation for `φ` is at most `1`.
  have hle : b k ≤ 1 := by
    obtain ⟨h₀, hle, -⟩ := (isOstrowskiRep_iff goldenRatio_irrational).1 hb
    rcases k with _ | k
    · simpa using h₀.le
    · simpa using hle k
  rw [hbl, zeckendorfDigits_apply fun i hi ↦ (hl.two_le hi).trans' one_le_two] at hle ⊢
  split_ifs with hk
  · exact le_antisymm hle (List.count_pos_iff.2 hk)
  · exact List.count_eq_zero.2 hk

end Real
