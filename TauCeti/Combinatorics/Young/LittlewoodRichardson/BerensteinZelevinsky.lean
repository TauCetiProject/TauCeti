/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Hive.LittlewoodRichardson
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LittlewoodRichardson

/-!
# Berenstein–Zelevinsky patterns

A **Berenstein–Zelevinsky pattern** of size `r` is an integer labelling `y` of the triangular array
of nodes `(i, j, k)` with `i, j, k < r` and `i + j + k = r`. Its sums along the lines `i = c`,
`j = c` and `k = c`, for `1 ≤ c < r`, are prescribed, and the partial sums along these lines are
nonnegative. The labels themselves may be negative.

For Young diagrams `λ, μ, ν` with at most `r` rows and `|λ| = |μ| + |ν|`, the patterns whose line
sums are the differences of consecutive row lengths of `λ`, `μ` and `ν` are counted by the
Littlewood–Richardson coefficient `c^λ_{μ ν}` (`TauCeti.natCard_bzPattern`). This turns the
coefficient into the number of integer points of a polytope defined by partial sums along the three
directions of a triangle, one direction for each diagram.

The count comes from an explicit bijection with the Littlewood–Richardson tableaux of shape `λ / ν`
and content `μ`. If `a p q` is the number of letters `q` in row `p` of a tableau `T`, extend `a` by

* `a p p := -(ν_p + a p 0 + ⋯ + a p (p - 1))` on the diagonal, and
* `a r q := μ_{q - 1} - μ_q` in an additional row `r`.

The pattern of `T` has the value `a (i + j) i - a (i + j - 1) (i - 1)` at `(i, j, k)`, without the
second term if `i = 0`. The three conditions defining a Littlewood–Richardson tableau are then the
three families of inequalities of a pattern:

* the partial sums along `j = c` are the row counts `a p q` with `p - q = c`
  (`TauCeti.LRTableau.sum_bzLabeling_snd`);
* the partial sums along `k = r - p` are the slacks of column strictness between the rows `p - 1`
  and `p` (`TauCeti.LRTableau.sum_bzLabeling_thd`);
* the partial sums along `i = c` are the slacks of the ballot condition for the letters `c - 1`
  and `c` (`TauCeti.LRTableau.sum_bzLabeling_fst`).

## Main definitions

* `TauCeti.bzIndex`: the triangular index set of the patterns of size `r`.
* `TauCeti.IsBZPattern`: Berenstein–Zelevinsky patterns with given line sums.
* `TauCeti.BZPattern`: the patterns with the line sums given by three Young diagrams.
* `TauCeti.LRTableau.bzLabeling`: the pattern of a Littlewood–Richardson tableau.
* `TauCeti.lrTableauEquivBZPattern`: the bijection between tableaux and patterns.

## Main results

* `TauCeti.IsBZPattern.ext`: a pattern is determined by its values at the nodes.
* `TauCeti.isBZPattern_congr`: only the values of the line sums at `1, …, r - 1` matter.
* `TauCeti.finite_isBZPattern`: there are finitely many patterns with given line sums.
* `TauCeti.LRTableau.isBZPattern_bzLabeling`: the pattern of a tableau is a
  Berenstein–Zelevinsky pattern.
* `TauCeti.natCast_rowCount_lrTableauEquivBZPattern_symm`: the row counts of the tableau of a
  pattern below the diagonal (`q < p`) are partial sums of the pattern along the lines `j = p - q`.
* `TauCeti.natCard_bzPattern`: the number of patterns is `c^λ_{μ ν}`.

## References

* A. D. Berenstein and A. V. Zelevinsky, *Triple multiplicities for `sl(r + 1)` and the spectrum of
  the exterior algebra of the adjoint representation*, J. Algebraic Combin. **1** (1992), 7–22.
* I. Pak and E. Vallejo, *Combinatorics and geometry of Littlewood–Richardson cones*, European J.
  Combin. **26** (2005), 995–1008. The hexagonal labellings there are nonnegative and differ from
  the patterns of this file.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999, Chapter 7,
  Appendix 1, Definition A1.3.10 and Theorem A1.3.11.
-/

public section

open Finset

namespace TauCeti

/-! ### Patterns -/

/-- The nodes `(i, j, k)` of a Berenstein–Zelevinsky pattern of size `r`: the triples of naturals
smaller than `r` with sum `r`. -/
def bzIndex (r : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {x ∈ range r ×ˢ range r ×ˢ range r | x.1 + x.2.1 + x.2.2 = r}

@[simp]
theorem mem_bzIndex {r : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ bzIndex r ↔ x.1 < r ∧ x.2.1 < r ∧ x.2.2 < r ∧ x.1 + x.2.1 + x.2.2 = r := by
  simp [bzIndex, and_assoc]

/-- **Berenstein–Zelevinsky patterns** of size `r` with line sums `l`, `m`, `n`: integer functions
on the nodes `(i, j, k) ∈ bzIndex r`, extended by zero, such that for `1 ≤ c < r` the sum along
the line `i = c`, `j = c`, `k = c` is `l (r - c)`, `m (r - c)`, `n (r - c)` respectively, and the
partial sums along these lines, taken in increasing order of `k`, `i`, `j` respectively, are
nonnegative.
Only the values of `l`, `m`, `n` at `1, …, r - 1` matter (`TauCeti.isBZPattern_congr`). -/
structure IsBZPattern (r : ℕ) (l m n : ℕ → ℕ) (y : ℕ × ℕ × ℕ → ℤ) : Prop where
  /-- The function vanishes off the nodes. -/
  eq_zero_of_notMem : ∀ x ∉ bzIndex r, y x = 0
  /-- The sum along the line `i = c` is `l (r - c)`. -/
  sum_fst : ∀ c, 1 ≤ c → c < r →
    ∑ t ∈ range (r - c + 1), y (c, r - c - t, t) = l (r - c)
  /-- The partial sums along the line `i = c`, starting at `k = 0`, are nonnegative. -/
  sum_fst_nonneg : ∀ c, 1 ≤ c → c < r → ∀ s ≤ r - c,
    0 ≤ ∑ t ∈ range (s + 1), y (c, r - c - t, t)
  /-- The sum along the line `j = c` is `m (r - c)`. -/
  sum_snd : ∀ c, 1 ≤ c → c < r →
    ∑ t ∈ range (r - c + 1), y (t, c, r - c - t) = m (r - c)
  /-- The partial sums along the line `j = c`, starting at `i = 0`, are nonnegative. -/
  sum_snd_nonneg : ∀ c, 1 ≤ c → c < r → ∀ s ≤ r - c,
    0 ≤ ∑ t ∈ range (s + 1), y (t, c, r - c - t)
  /-- The sum along the line `k = c` is `n (r - c)`. -/
  sum_thd : ∀ c, 1 ≤ c → c < r →
    ∑ t ∈ range (r - c + 1), y (r - c - t, t, c) = n (r - c)
  /-- The partial sums along the line `k = c`, starting at `j = 0`, are nonnegative. -/
  sum_thd_nonneg : ∀ c, 1 ≤ c → c < r → ∀ s ≤ r - c,
    0 ≤ ∑ t ∈ range (s + 1), y (r - c - t, t, c)

/-- A pattern is determined by its values at the nodes. -/
theorem IsBZPattern.ext {r : ℕ} {l m n l' m' n' : ℕ → ℕ} {y y' : ℕ × ℕ × ℕ → ℤ}
    (hy : IsBZPattern r l m n y) (hy' : IsBZPattern r l' m' n' y')
    (h : ∀ x ∈ bzIndex r, y x = y' x) : y = y' := by
  funext x
  by_cases hx : x ∈ bzIndex r
  · exact h x hx
  · rw [hy.eq_zero_of_notMem x hx, hy'.eq_zero_of_notMem x hx]

/-- Being a Berenstein–Zelevinsky pattern depends only on the values of the line sums at
`1, …, r - 1`. -/
theorem isBZPattern_congr {r : ℕ} {l m n l' m' n' : ℕ → ℕ} {y : ℕ × ℕ × ℕ → ℤ}
    (hl : ∀ i, 1 ≤ i → i < r → l i = l' i) (hm : ∀ i, 1 ≤ i → i < r → m i = m' i)
    (hn : ∀ i, 1 ≤ i → i < r → n i = n' i) :
    IsBZPattern r l m n y ↔ IsBZPattern r l' m' n' y := by
  have aux : ∀ {l m n l' m' n' : ℕ → ℕ}, (∀ i, 1 ≤ i → i < r → l i = l' i) →
      (∀ i, 1 ≤ i → i < r → m i = m' i) → (∀ i, 1 ≤ i → i < r → n i = n' i) →
      IsBZPattern r l m n y → IsBZPattern r l' m' n' y := fun hl hm hn hy =>
    { hy with
      sum_fst c hc hcr := by rw [hy.sum_fst c hc hcr, hl _ (by omega) (by omega)]
      sum_snd c hc hcr := by rw [hy.sum_snd c hc hcr, hm _ (by omega) (by omega)]
      sum_thd c hc hcr := by rw [hy.sum_thd c hc hcr, hn _ (by omega) (by omega)] }
  exact ⟨aux hl hm hn, aux (fun i h h' => (hl i h h').symm) (fun i h h' => (hm i h h').symm)
    fun i h h' => (hn i h h').symm⟩

/-- The Berenstein–Zelevinsky patterns of size `r` attached to the diagrams `λ`, `μ`, `ν`: the
line sums are `l i = λ_{r - i - 1} - λ_{r - i}`, `m i = μ_{i - 1} - μ_i` and
`n i = ν_{i - 1} - ν_i`, with row lengths indexed from zero. If the diagrams have at most `r` rows
and `|λ| = |μ| + |ν|`, there are `c^λ_{μ ν}` of them (`TauCeti.natCard_bzPattern`). -/
abbrev BZPattern (r : ℕ) (lam μ ν : YoungDiagram) : Type :=
  {y : ℕ × ℕ × ℕ → ℤ // IsBZPattern r
    (fun i => lam.rowLen (r - i - 1) - lam.rowLen (r - i))
    (fun i => μ.rowLen (i - 1) - μ.rowLen i)
    (fun i => ν.rowLen (i - 1) - ν.rowLen i) y}

/-- There are no nodes in size at most one, so the zero function is the only pattern. -/
theorem isBZPattern_iff_eq_zero_of_le_one {r : ℕ} (hr : r ≤ 1) {l m n : ℕ → ℕ}
    {y : ℕ × ℕ × ℕ → ℤ} : IsBZPattern r l m n y ↔ y = 0 := by
  constructor
  · exact fun hy => funext fun x => hy.eq_zero_of_notMem x (by simp; omega)
  · rintro rfl
    constructor <;> intros <;> first | rfl | omega

-- Berenstein–Zelevinsky patterns can have negative values: here is one of size four with the
-- value `-1` at `(2, 1, 1)`.
example :
    IsBZPattern 4 (![0, 1, 2, 0] ∘ Fin.ofNat 4) (![0, 1, 1, 0] ∘ Fin.ofNat 4)
      (![0, 1, 2, 1] ∘ Fin.ofNat 4) fun x =>
        if x = (2, 0, 2) then 2 else if x = (2, 1, 1) then -1
        else if x ∈ ({(2, 2, 0), (3, 0, 1), (0, 1, 3), (0, 3, 1)} : Finset (ℕ × ℕ × ℕ)) then 1
        else 0 := by
  constructor
  · intro x hx
    split_ifs with h₁ h₂ h₃
    · exact absurd (h₁ ▸ by decide) hx
    · exact absurd (h₂ ▸ by decide) hx
    · exact absurd ((by decide : _ ⊆ bzIndex 4) h₃) hx
    · rfl
  all_goals
    intro c hc hc4
    interval_cases c <;> decide

/-! ### The pattern of an array of row counts -/

section Array

variable {r : ℕ} {lam μ ν : ℕ → ℤ} {a : ℕ → ℕ → ℤ}

/-- The array `a`, extended by the diagonal values `-(ν p + a p 0 + ⋯ + a p (p - 1))` and by the
differences `μ (q - 1) - μ q` in row `r`. Its successive differences along the lines `p - q = j` are
the values of a Berenstein–Zelevinsky pattern. -/
private def extArray (r : ℕ) (μ ν : ℕ → ℤ) (a : ℕ → ℕ → ℤ) (p q : ℕ) : ℤ :=
  if p = r then μ (q - 1) - μ q
  else if q = p then -(ν p + ∑ t ∈ range p, a p t) else a p q

private theorem extArray_top (q : ℕ) :
    extArray r μ ν a r q = μ (q - 1) - μ q := ite_eq_left rfl

private theorem extArray_diag {p : ℕ} (hp : p < r) :
    extArray r μ ν a p p = -(ν p + ∑ t ∈ range p, a p t) := by
  rw [extArray, ite_eq_right hp.ne, ite_eq_left rfl]

private theorem extArray_of_lt {p q : ℕ} (hq : q < p) (hp : p < r) :
    extArray r μ ν a p q = a p q := by
  rw [extArray, ite_eq_right hp.ne, ite_eq_right hq.ne]

/-- The Berenstein–Zelevinsky pattern of an array `a`, read off the extended array. -/
private def arrayPattern (r : ℕ) (μ ν : ℕ → ℤ) (a : ℕ → ℕ → ℤ) (x : ℕ × ℕ × ℕ) : ℤ :=
  if x ∈ bzIndex r then
    extArray r μ ν a (x.1 + x.2.1) x.1 -
      if x.1 = 0 then 0 else extArray r μ ν a (x.1 + x.2.1 - 1) (x.1 - 1)
  else 0

private theorem arrayPattern_zero {j k : ℕ} (hj : j < r) (hk : k < r) (h : j + k = r) :
    arrayPattern r μ ν a (0, j, k) = a j 0 := by
  have hx : (0, j, k) ∈ bzIndex r := by simp; omega
  rw [arrayPattern, ite_eq_left hx, ite_eq_left rfl, sub_zero, zero_add,
    extArray_of_lt (by omega) hj]

private theorem arrayPattern_succ {i j k : ℕ} (hi : i + 1 < r) (h : i + 1 + j + k = r) :
    arrayPattern r μ ν a (i + 1, j, k) =
      extArray r μ ν a (i + 1 + j) (i + 1) - extArray r μ ν a (i + j) i := by
  have hx : (i + 1, j, k) ∈ bzIndex r := by simp; omega
  rw [arrayPattern, ite_eq_left hx, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel,
    show i + 1 + j - 1 = i + j by omega]

/-! The values at the nodes with `i ≠ 0` in terms of the array. The indices of the entries are free
arguments, so that each use can choose their form. -/

/-- At a node with three positive coordinates, the value is a difference of two entries of `a`. -/
private theorem arrayPattern_of_lt {i j k p p' q : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : i + j + k = r) (hp' : p' = i + j) (hp : p + 1 = i + j) (hq : q + 1 = i) :
    arrayPattern r μ ν a (i, j, k) = a p' i - a p q := by
  subst hp' hq
  obtain rfl : p = q + j := by omega
  rw [arrayPattern_succ (by omega) h, extArray_of_lt (by omega) (by omega),
    extArray_of_lt (by omega) (by omega)]

/-- The values on the side `k = 0`. -/
private theorem arrayPattern_top {i j p q : ℕ} (hj : 1 ≤ j) (h : i + j = r) (hp : p + 1 = r)
    (hq : q + 1 = i) : arrayPattern r μ ν a (i, j, 0) = μ q - μ i - a p q := by
  subst hq
  obtain rfl : p = q + j := by omega
  rw [arrayPattern_succ (by omega) h, h, extArray_top, extArray_of_lt (by omega) (by omega),
    Nat.add_sub_cancel]

/-- The values on the side `j = 0`. -/
private theorem arrayPattern_diag {i j k q : ℕ} (hj : j = 0) (hk : 1 ≤ k) (h : i + k = r)
    (hq : q + 1 = i) :
    arrayPattern r μ ν a (i, j, k) =
      (ν q + ∑ t ∈ range q, a q t) - (ν i + ∑ t ∈ range i, a i t) := by
  subst hj hq
  rw [arrayPattern_succ (by omega) h, add_zero, add_zero, extArray_diag (by omega),
    extArray_diag (by omega)]
  ring

/-- `Finset.sum_range_succ` with a free upper bound. -/
private theorem sum_range_of_succ_eq (f : ℕ → ℤ) {m n : ℕ} (h : m + 1 = n) :
    ∑ t ∈ range n, f t = ∑ t ∈ range m, f t + f m := h ▸ sum_range_succ f m

/-- Along a line `j = c` the partial sums telescope to the entries of the extended array. -/
private theorem sum_arrayPattern_snd {c s : ℕ} (hc : 1 ≤ c) (hcr : c < r) (hs : s ≤ r - c) :
    ∑ t ∈ range (s + 1), arrayPattern r μ ν a (t, c, r - c - t) = extArray r μ ν a (s + c) s := by
  induction s with
  | zero =>
    rw [sum_range_one, arrayPattern_zero hcr (by omega) (by omega), zero_add,
      extArray_of_lt (by omega) hcr]
  | succ s ih =>
    rw [sum_range_succ, ih (by omega), arrayPattern_succ (by omega) (by omega),
      add_sub_cancel]

/-- Along a line `k = r - p` the partial sums are the slacks of column strictness between the rows
`p - 1` and `p`. -/
private theorem sum_arrayPattern_thd {p s : ℕ} (hp : p + 1 < r) (hs : s ≤ p + 1) :
    ∑ t ∈ range (s + 1), arrayPattern r μ ν a (p + 1 - t, t, r - (p + 1)) =
      (ν p + ∑ q ∈ range (p - s), a p q) -
        (ν (p + 1) + ∑ q ∈ range (p + 1 - s), a (p + 1) q) := by
  induction s with
  | zero =>
    rw [sum_range_one, Nat.sub_zero, Nat.sub_zero, arrayPattern_diag rfl (by omega) (by omega) rfl]
  | succ s ih =>
    rw [sum_range_succ, ih (by omega)]
    rcases (Nat.succ_le_succ_iff.mp hs).eq_or_lt with rfl | hsp
    · rw [Nat.sub_self (s + 1), arrayPattern_zero hp (by omega) (by omega), Nat.sub_self,
        Nat.sub_eq_zero_of_le (Nat.le_succ s), Nat.add_sub_cancel_left, sum_range_one,
        sum_range_zero, sum_range_zero]
      ring
    · rw [arrayPattern_of_lt (p := p) (p' := p + 1) (q := p - (s + 1)) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega),
        sum_range_of_succ_eq (a p) (m := p - (s + 1)) (by omega),
        sum_range_of_succ_eq (a (p + 1)) (m := p + 1 - (s + 1)) (by omega)]
      ring

/-- The whole sum along a line `k = r - (p + 1)`. -/
private theorem sum_arrayPattern_thd_top {p : ℕ} (hp : p + 1 < r) :
    ∑ t ∈ range (p + 1 + 1), arrayPattern r μ ν a (p + 1 - t, t, r - (p + 1)) =
      ν p - ν (p + 1) := by
  rw [sum_arrayPattern_thd hp le_rfl, Nat.sub_self, Nat.sub_eq_zero_of_le (Nat.le_succ p),
    sum_range_zero, sum_range_zero, add_zero, add_zero]

/-- Along a line `i = c + 1`, short of its last term, the partial sums are the slacks of the ballot
condition, corrected by the defects of the column sums. -/
private theorem sum_arrayPattern_fst {c s : ℕ} (hs : s + (c + 1) < r) :
    ∑ t ∈ range (s + 1), arrayPattern r μ ν a (c + 1, r - (c + 1) - t, t) =
      (μ c - ∑ p ∈ range r, a p c) - (μ (c + 1) - ∑ p ∈ range r, a p (c + 1)) +
        (∑ p ∈ range (r - 1 - s), a p c - ∑ p ∈ range (r - s), a p (c + 1)) := by
  induction s with
  | zero =>
    rw [sum_range_one, arrayPattern_top (p := r - 1) (by omega) (by omega) (by omega) rfl,
      sum_range_of_succ_eq (fun p => a p c) (m := r - 1) (n := r) (by omega), Nat.sub_zero,
      Nat.sub_zero]
    ring
  | succ s ih =>
    rw [sum_range_succ, ih (by omega),
      arrayPattern_of_lt (p := r - 1 - (s + 1)) (p' := r - (s + 1)) (by omega) (by omega)
        (by omega) (by omega) (by omega) rfl,
      sum_range_of_succ_eq (fun p => a p c) (m := r - 1 - (s + 1)) (n := r - 1 - s) (by omega),
      sum_range_of_succ_eq (fun p => a p (c + 1)) (m := r - (s + 1)) (n := r - s) (by omega)]
    ring

/-- The whole sum along a line `i = c + 1`. -/
private theorem sum_arrayPattern_fst_top {c : ℕ} (hc : c + 1 < r)
    (hzero : ∀ p q, p < q → a p q = 0) :
    ∑ t ∈ range (r - (c + 1) + 1), arrayPattern r μ ν a (c + 1, r - (c + 1) - t, t) =
      (μ c - ∑ p ∈ range r, a p c) - (μ (c + 1) - ∑ p ∈ range r, a p (c + 1)) +
        ((ν c + ∑ q ∈ range (c + 1), a c q) -
          (ν (c + 1) + ∑ q ∈ range (c + 1 + 1), a (c + 1) q)) := by
  obtain ⟨d, hd⟩ : ∃ d, r - (c + 1) = d + 1 := ⟨r - (c + 1) - 1, by omega⟩
  have h₁ : ∑ p ∈ range (r - 1 - d), a p c = a c c := by
    rw [sum_range_of_succ_eq _ (m := c) (by omega),
      sum_eq_zero fun p hp => hzero p c (mem_range.mp hp), zero_add]
  have h₂ : ∑ p ∈ range (r - d), a p (c + 1) = a (c + 1) (c + 1) := by
    rw [sum_range_of_succ_eq _ (m := c + 1) (by omega),
      sum_eq_zero fun p hp => hzero p (c + 1) (mem_range.mp hp), zero_add]
  have h₃ := sum_arrayPattern_fst (r := r) (μ := μ) (ν := ν) (a := a) (c := c) (s := d) (by omega)
  rw [← hd, h₁, h₂] at h₃
  rw [sum_range_succ, h₃, arrayPattern_diag (Nat.sub_self _) (by omega) (by omega) rfl,
    sum_range_succ (a c) c, sum_range_succ (a (c + 1)) (c + 1)]
  ring

/-- The pattern of an array depends only on its entries below the diagonal. -/
private theorem arrayPattern_congr {b : ℕ → ℕ → ℤ} (h : ∀ p q, q < p → p < r → a p q = b p q) :
    arrayPattern r μ ν a = arrayPattern r μ ν b := by
  have hext : ∀ p q, q ≤ p → p ≤ r → extArray r μ ν a p q = extArray r μ ν b p q := by
    intro p q hq hp
    unfold extArray
    split_ifs with h₁ h₂
    · rfl
    · rw [sum_congr rfl fun t ht => h p t (mem_range.mp ht) (by omega)]
    · exact h p q (by omega) (by omega)
  funext x
  unfold arrayPattern
  split_ifs with hx h₀
  · rw [hext _ _ (by omega) (by simp at hx; omega)]
  · rw [mem_bzIndex] at hx
    rw [hext _ _ (by omega) (by omega), hext _ _ (by omega) (by omega)]
  · rfl

/-! ### The array of a pattern -/

/-- The entry `(p, q)` of the array of a pattern `y`: below the diagonal, a partial sum of `y` along
the line `j = p - q`; on the diagonal, what is missing to a row sum `λ p - ν p`. -/
private def patternArray (r : ℕ) (lam ν : ℕ → ℤ) (y : ℕ × ℕ × ℕ → ℤ) (p q : ℕ) : ℤ :=
  if q < p then ∑ t ∈ range (q + 1), y (t, p - q, r - (p - q) - t)
  else if q = p then
    lam p - ν p - ∑ q' ∈ range p, ∑ t ∈ range (q' + 1), y (t, p - q', r - (p - q') - t)
  else 0

variable {y : ℕ × ℕ × ℕ → ℤ} {l m n : ℕ → ℕ}

private theorem patternArray_of_lt {p q : ℕ} (h : q < p) :
    patternArray r lam ν y p q = ∑ t ∈ range (q + 1), y (t, p - q, r - (p - q) - t) :=
  ite_eq_left h

private theorem patternArray_of_gt {p q : ℕ} (h : p < q) : patternArray r lam ν y p q = 0 := by
  rw [patternArray, ite_eq_right h.not_gt, ite_eq_right h.ne']

private theorem add_sum_patternArray (p : ℕ) :
    ν p + ∑ q ∈ range (p + 1), patternArray r lam ν y p q = lam p := by
  rw [sum_range_succ, sum_congr rfl fun q hq => patternArray_of_lt (mem_range.mp hq),
    patternArray, ite_eq_right (lt_irrefl p), ite_eq_left rfl]
  ring

private theorem patternArray_nonneg (hy : IsBZPattern r l m n y) {p q : ℕ} (hq : q < p)
    (hp : p < r) : 0 ≤ patternArray r lam ν y p q := by
  rw [patternArray_of_lt hq]
  exact hy.sum_snd_nonneg (p - q) (by omega) (by omega) q (by omega)

/-- Off the line `j = 0`, a Berenstein–Zelevinsky pattern is the pattern of its array, since both
terms of the latter are partial sums along a line `j = c`. -/
private theorem arrayPattern_patternArray_of_one_le (hy : IsBZPattern r l m n y)
    (hm : ∀ i, 1 ≤ i → i < r → (m i : ℤ) = μ (i - 1) - μ i) {i j k : ℕ} (hj : 1 ≤ j)
    (hx : (i, j, k) ∈ bzIndex r) :
    arrayPattern r μ ν (patternArray r lam ν y) (i, j, k) = y (i, j, k) := by
  have hext : ∀ i, i + j ≤ r → j < r → extArray r μ ν (patternArray r lam ν y) (i + j) i =
      ∑ t ∈ range (i + 1), y (t, j, r - j - t) := by
    intro i hij hjr
    rcases hij.eq_or_lt with h | h
    · rw [h, extArray_top, ← hm i (by omega) (by omega), show i = r - j by omega,
        hy.sum_snd j hj hjr]
    · rw [extArray_of_lt (by omega) h, patternArray_of_lt (by omega), Nat.add_sub_cancel_left]
  simp only [mem_bzIndex] at hx
  obtain rfl : k = r - j - i := by omega
  cases i with
  | zero =>
    rw [arrayPattern_zero (by omega) (by omega) (by omega), patternArray_of_lt (by omega),
      sum_range_one, Nat.sub_zero, Nat.sub_zero]
  | succ i =>
    rw [arrayPattern_succ (by omega) (by omega),
      hext _ (by omega) (by omega), hext _ (by omega) (by omega), sum_range_succ _ (i + 1),
      add_sub_cancel_left]

/-- A Berenstein–Zelevinsky pattern is the pattern of its array. -/
private theorem arrayPattern_patternArray (hy : IsBZPattern r l m n y)
    (hm : ∀ i, 1 ≤ i → i < r → (m i : ℤ) = μ (i - 1) - μ i)
    (hn : ∀ i, 1 ≤ i → i < r → (n i : ℤ) = ν (i - 1) - ν i) :
    arrayPattern r μ ν (patternArray r lam ν y) = y := by
  funext ⟨i, j, k⟩
  by_cases hx : (i, j, k) ∈ bzIndex r
  swap
  · rw [hy.eq_zero_of_notMem _ hx, arrayPattern, ite_eq_right hx]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  swap
  · exact arrayPattern_patternArray_of_one_le hy hm hj hx
  -- On the line `j = 0` the value is what is missing to the sum along the line `k = r - i`.
  simp only [mem_bzIndex] at hx
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have h₁ := sum_arrayPattern_thd_top (μ := μ) (ν := ν) (a := patternArray r lam ν y) hx.1
  have h₂ := hy.sum_thd (r - (p + 1)) (by omega) (by omega)
  rw [show r - (r - (p + 1)) = p + 1 by omega, hn (p + 1) (by omega) hx.1, Nat.add_sub_cancel] at h₂
  rw [← h₂, sum_range_succ' _ (p + 1), sum_range_succ' _ (p + 1)] at h₁
  rw [sum_congr rfl fun t ht => arrayPattern_patternArray_of_one_le (i := p + 1 - (t + 1))
    (j := t + 1) (k := r - (p + 1)) hy hm (by omega) (by
    have := mem_range.mp ht
    simp only [mem_bzIndex]
    omega), add_right_inj, Nat.sub_zero] at h₁
  rwa [show k = r - (p + 1) by omega]

/-- An array whose pattern is a Berenstein–Zelevinsky pattern has the column sums `μ`, if its row
sums are `λ - ν` and the sizes add up. -/
private theorem sum_col_eq_of_isBZPattern (hy : IsBZPattern r l m n (arrayPattern r μ ν a))
    (hl : ∀ c, c + 1 < r → (l (r - (c + 1)) : ℤ) = lam c - lam (c + 1))
    (hzero : ∀ p q, p < q → a p q = 0)
    (hrow : ∀ p, ν p + ∑ q ∈ range (p + 1), a p q = lam p)
    (hsize : ∑ i ∈ range r, lam i = ∑ i ∈ range r, μ i + ∑ i ∈ range r, ν i) {c : ℕ} (hc : c < r) :
    ∑ p ∈ range r, a p c = μ c := by
  -- The defects of the column sums are all equal, and they add up to zero.
  have hstep : ∀ c, c + 1 < r → μ (c + 1) - ∑ p ∈ range r, a p (c + 1) =
      μ c - ∑ p ∈ range r, a p c := by
    intro c hc
    have h := hy.sum_fst (c + 1) (by omega) hc
    rw [sum_arrayPattern_fst_top hc hzero, hrow, hrow, hl c hc] at h
    linarith
  have hconst : ∀ c < r, μ c - ∑ p ∈ range r, a p c = μ 0 - ∑ p ∈ range r, a p 0 := by
    intro c
    induction c with
    | zero => exact fun _ => rfl
    | succ c ih => exact fun hc => (hstep c hc).trans (ih (by omega))
  have hrow' : ∀ p ∈ range r, ∑ q ∈ range r, a p q = lam p - ν p := by
    intro p hp
    rw [← hrow p, add_sub_cancel_left]
    exact (sum_subset (range_subset_range.mpr (mem_range.mp hp)) fun q _ hq =>
      hzero p q (by simpa using hq)).symm
  have hsum := sum_congr rfl fun c hc => hconst c (mem_range.mp hc)
  rw [sum_sub_distrib, sum_comm, sum_congr rfl hrow', sum_sub_distrib, hsize, sum_const,
    card_range, nsmul_eq_mul] at hsum
  have h₀ : (r : ℤ) * (μ 0 - ∑ p ∈ range r, a p 0) = 0 := by rw [← hsum]; ring
  have := hconst c hc
  rw [(mul_eq_zero.mp h₀).resolve_left (by exact_mod_cast (by omega : r ≠ 0))] at this
  linarith

/-- The rows of the array of a pattern are bounded, because the first terms along the lines `k = c`
are nonnegative. -/
private theorem add_sum_patternArray_nonpos (hy : IsBZPattern r l m n y)
    (hm : ∀ i, 1 ≤ i → i < r → (m i : ℤ) = μ (i - 1) - μ i)
    (hn : ∀ i, 1 ≤ i → i < r → (n i : ℤ) = ν (i - 1) - ν i) (hν : ν 0 ≤ 0) {p : ℕ} (hp : p < r) :
    ν p + ∑ q ∈ range p, patternArray r lam ν y p q ≤ 0 := by
  induction p with
  | zero => simpa using hν
  | succ p ih =>
    have h := hy.sum_thd_nonneg (r - (p + 1)) (by omega) (by omega) 0 (Nat.zero_le _)
    rw [show r - (r - (p + 1)) = p + 1 by omega, ← arrayPattern_patternArray (lam := lam) hy hm hn,
      sum_arrayPattern_thd hp (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero] at h
    linarith [ih (by omega)]

end Array

/-! ### Finiteness -/

/-- There are finitely many Berenstein–Zelevinsky patterns of a given size with given line sums. -/
instance finite_isBZPattern (r : ℕ) (l m n : ℕ → ℕ) :
    Finite {y : ℕ × ℕ × ℕ → ℤ // IsBZPattern r l m n y} := by
  -- A pattern is determined by its array for these two sequences, whose entries are bounded.
  let μ : ℕ → ℤ := fun i => -∑ j ∈ range i, (m (j + 1) : ℤ)
  let ν : ℕ → ℤ := fun i => -∑ j ∈ range i, (n (j + 1) : ℤ)
  have hstep : ∀ (f : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      (f i : ℤ) = -∑ j ∈ range (i - 1), (f (j + 1) : ℤ) - -∑ j ∈ range i, (f (j + 1) : ℤ) := by
    intro f i hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel, sum_range_succ]
    ring
  have hm : ∀ i, 1 ≤ i → i < r → (m i : ℤ) = μ (i - 1) - μ i := fun i hi _ => hstep m i hi
  have hn : ∀ i, 1 ≤ i → i < r → (n i : ℤ) = ν (i - 1) - ν i := fun i hi _ => hstep n i hi
  have hνr : ∀ p ≤ r, ν r ≤ ν p := fun p hp => neg_le_neg
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hp) fun _ _ _ => Nat.cast_nonneg _)
  have hmem : ∀ y, IsBZPattern r l m n y → ∀ p q : Fin r,
      (if q < p then patternArray r 0 ν y p q else 0) ∈ Set.Icc (0 : ℤ) (-ν r) := by
    intro y hy p q
    split_ifs with hqp
    · refine ⟨patternArray_nonneg hy hqp p.isLt, ?_⟩
      have h := single_le_sum (f := fun q => patternArray r 0 ν y p q)
        (fun q hq => patternArray_nonneg hy (mem_range.mp hq) p.isLt) (mem_range.mpr hqp)
      linarith [add_sum_patternArray_nonpos (lam := 0) hy hm hn (by simp [ν]) p.isLt,
        hνr p p.isLt.le]
    · exact ⟨le_rfl, neg_nonneg.mpr ((hνr 0 (Nat.zero_le r)).trans (by simp [ν]))⟩
  refine Finite.of_injective (β := Fin r → Fin r → Set.Icc (0 : ℤ) (-ν r))
    (fun y p q => ⟨_, hmem y.val y.property p q⟩) fun y y' h => Subtype.ext ?_
  rw [← arrayPattern_patternArray (lam := 0) y.property hm hn,
    ← arrayPattern_patternArray (lam := 0) y'.property hm hn]
  refine arrayPattern_congr fun p q hq hp => ?_
  simpa [hq] using congrArg Subtype.val (congrFun (congrFun h ⟨p, hp⟩) ⟨q, hq.trans hp⟩)

/-! ### The pattern of a Littlewood–Richardson tableau -/

namespace LRTableau

variable {r : ℕ} {lam μ ν : YoungDiagram}

/-- The **Berenstein–Zelevinsky pattern of a Littlewood–Richardson tableau** `T` of shape `λ / ν`
and content `μ`. With `a p q` the number of letters `q` in row `p` of `T`, extended by
`a p p := -(ν_p + a p 0 + ⋯ + a p (p - 1))` for `p < r` and `a r q := μ_{q - 1} - μ_q`, its value at
a node `(i, j, k)` is `a (i + j) i - a (i + j - 1) (i - 1)`, without the second term if `i = 0`. The
values are spelled out in `bzLabeling_zero`, `bzLabeling_succ`, `bzLabeling_succ_of_snd_eq_zero`
and `bzLabeling_succ_of_thd_eq_zero`. -/
def bzLabeling (r : ℕ) (T : LRTableau ν lam μ) : ℕ × ℕ × ℕ → ℤ :=
  arrayPattern r (fun i => μ.rowLen i) (fun i => ν.rowLen i) fun p q => T.val.rowCount p q

theorem bzLabeling_eq_zero_of_notMem (T : LRTableau ν lam μ) {x : ℕ × ℕ × ℕ}
    (hx : x ∉ bzIndex r) : T.bzLabeling r x = 0 := ite_eq_right hx

/-- On the side `i = 0` the pattern holds the numbers of letters `0` in the rows. -/
theorem bzLabeling_zero (T : LRTableau ν lam μ) {j k : ℕ} (hj : j < r) (hk : k < r)
    (h : j + k = r) : T.bzLabeling r (0, j, k) = T.val.rowCount j 0 :=
  arrayPattern_zero hj hk h

/-- At a node with three positive coordinates, the pattern holds a difference of two row counts. -/
theorem bzLabeling_succ (T : LRTableau ν lam μ) {i j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : i + 1 + j + k = r) :
    T.bzLabeling r (i + 1, j, k) =
      (T.val.rowCount (i + 1 + j) (i + 1) : ℤ) - T.val.rowCount (i + j) i :=
  arrayPattern_of_lt hj hk h rfl (by omega) rfl

/-- The values of the pattern on the side `j = 0`. -/
theorem bzLabeling_succ_of_snd_eq_zero (T : LRTableau ν lam μ) {i k : ℕ} (hk : 1 ≤ k)
    (h : i + 1 + k = r) :
    T.bzLabeling r (i + 1, 0, k) =
      ((ν.rowLen i + ∑ q ∈ range i, T.val.rowCount i q : ℕ) : ℤ) -
        (ν.rowLen (i + 1) + ∑ q ∈ range (i + 1), T.val.rowCount (i + 1) q : ℕ) := by
  unfold bzLabeling
  rw [arrayPattern_diag rfl hk h rfl]
  push_cast
  ring

/-- The values of the pattern on the side `k = 0`. -/
theorem bzLabeling_succ_of_thd_eq_zero (T : LRTableau ν lam μ) {i j : ℕ} (hj : 1 ≤ j)
    (h : i + 1 + j = r) :
    T.bzLabeling r (i + 1, j, 0) =
      (μ.rowLen i : ℤ) - μ.rowLen (i + 1) - T.val.rowCount (r - 1) i :=
  arrayPattern_top hj h (by omega) rfl

/-- The proper partial sums of the pattern of a tableau along a line `j = c` are the row counts of
the tableau off the diagonal. -/
theorem sum_bzLabeling_snd (T : LRTableau ν lam μ) {c s : ℕ} (hc : 1 ≤ c) (hs : s + c < r) :
    ∑ t ∈ range (s + 1), T.bzLabeling r (t, c, r - c - t) = T.val.rowCount (s + c) s := by
  unfold bzLabeling
  rw [sum_arrayPattern_snd hc (by omega) (by omega), extArray_of_lt (by omega) hs]

/-- The partial sums of the pattern of a tableau along a line `k = r - (p + 1)` are the slacks of
column strictness between the rows `p` and `p + 1`, in the row-count form
`TauCeti.SkewSemistandardYoungTableau.rowLen_add_sum_range_rowCount_succ_le`. -/
theorem sum_bzLabeling_thd (T : LRTableau ν lam μ) {p s : ℕ} (hp : p + 1 < r) (hs : s ≤ p + 1) :
    ∑ t ∈ range (s + 1), T.bzLabeling r (p + 1 - t, t, r - (p + 1)) =
      ((ν.rowLen p + ∑ q ∈ range (p - s), T.val.rowCount p q : ℕ) : ℤ) -
        (ν.rowLen (p + 1) + ∑ q ∈ range (p + 1 - s), T.val.rowCount (p + 1) q : ℕ) := by
  unfold bzLabeling
  rw [sum_arrayPattern_thd hp hs]
  push_cast
  ring

private theorem sum_bzLabeling_thd_top (T : LRTableau ν lam μ) {p : ℕ} (hp : p + 1 < r) :
    ∑ t ∈ range (p + 1 + 1), T.bzLabeling r (p + 1 - t, t, r - (p + 1)) =
      ν.rowLen p - ν.rowLen (p + 1) := by
  unfold bzLabeling
  exact sum_arrayPattern_thd_top hp

private theorem sum_rowCount_col (hlam : lam.colLen 0 ≤ r) (T : LRTableau ν lam μ) (k : ℕ) :
    ∑ p ∈ range r, (T.val.rowCount p k : ℤ) = μ.rowLen k := by
  rw [← Nat.cast_sum, T.val.sum_range_rowCount_eq_content k hlam, T.property.1]

/-- The proper partial sums of the pattern of a tableau along a line `i = c + 1` are the slacks of
the ballot condition for the letters `c` and `c + 1`, in the row-count form
`TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff`. -/
theorem sum_bzLabeling_fst (hlam : lam.colLen 0 ≤ r) (T : LRTableau ν lam μ) {c s : ℕ}
    (hs : s + (c + 1) < r) :
    ∑ t ∈ range (s + 1), T.bzLabeling r (c + 1, r - (c + 1) - t, t) =
      ((∑ p ∈ range (r - 1 - s), T.val.rowCount p c : ℕ) : ℤ) -
        (∑ p ∈ range (r - s), T.val.rowCount p (c + 1) : ℕ) := by
  unfold bzLabeling
  rw [sum_arrayPattern_fst hs, sum_rowCount_col hlam, sum_rowCount_col hlam]
  push_cast
  ring

private theorem rowLen_add_sum_rowCount (T : LRTableau ν lam μ) (p : ℕ) :
    (ν.rowLen p : ℤ) + ∑ q ∈ range (p + 1), (T.val.rowCount p q : ℤ) = lam.rowLen p := by
  have := YoungDiagram.rowLen_le_of_le T.val.le p
  rw [← Nat.cast_sum, T.sum_range_rowCount_of_lt (Nat.lt_succ_self p)]
  omega

private theorem sum_bzLabeling_fst_top (hlam : lam.colLen 0 ≤ r) (T : LRTableau ν lam μ) {c : ℕ}
    (hc : c + 1 < r) :
    ∑ t ∈ range (r - (c + 1) + 1), T.bzLabeling r (c + 1, r - (c + 1) - t, t) =
      lam.rowLen c - lam.rowLen (c + 1) := by
  unfold bzLabeling
  rw [sum_arrayPattern_fst_top hc fun p q h => by rw [T.rowCount_eq_zero_of_lt h, Nat.cast_zero],
    sum_rowCount_col hlam, sum_rowCount_col hlam, rowLen_add_sum_rowCount,
    rowLen_add_sum_rowCount]
  ring

/-- The pattern of a Littlewood–Richardson tableau of shape `λ / ν` and content `μ` is a
Berenstein–Zelevinsky pattern with the line sums given by `λ`, `μ`, `ν`. -/
theorem isBZPattern_bzLabeling (hlam : lam.colLen 0 ≤ r) (T : LRTableau ν lam μ) :
    IsBZPattern r (fun i => lam.rowLen (r - i - 1) - lam.rowLen (r - i))
      (fun i => μ.rowLen (i - 1) - μ.rowLen i) (fun i => ν.rowLen (i - 1) - ν.rowLen i)
      (T.bzLabeling r) := by
  have hsnd : ∀ c, 1 ≤ c → c < r → ∑ t ∈ range (r - c + 1), T.bzLabeling r (t, c, r - c - t) =
      (μ.rowLen (r - c - 1) - μ.rowLen (r - c) : ℕ) := by
    intro c hc hcr
    unfold bzLabeling
    rw [sum_arrayPattern_snd hc hcr le_rfl, Nat.sub_add_cancel hcr.le, extArray_top,
      Nat.cast_sub (μ.rowLen_anti _ _ (Nat.sub_le _ _))]
  refine ⟨fun x hx => T.bzLabeling_eq_zero_of_notMem hx, ?_, ?_, hsnd, ?_, ?_, ?_⟩
  · intro c hc hcr
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
    rw [T.sum_bzLabeling_fst_top hlam hcr, show r - (r - (c + 1)) = c + 1 by omega,
      Nat.add_sub_cancel, Nat.cast_sub (lam.rowLen_anti _ _ (Nat.le_succ c))]
  · intro c hc hcr s hs
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc
    rcases hs.eq_or_lt with rfl | hs
    · rw [T.sum_bzLabeling_fst_top hlam hcr]
      have := lam.rowLen_anti c (c + 1) (Nat.le_succ c)
      omega
    · rw [T.sum_bzLabeling_fst hlam (by omega)]
      have h := T.val.isLatticeWord_readingWord_iff.mp T.property.2 c (r - 1 - s)
      rw [show r - 1 - s + 1 = r - s by omega] at h
      omega
  · intro c hc hcr s hs
    rcases hs.eq_or_lt with rfl | hs
    · rw [hsnd c hc hcr]
      exact Nat.cast_nonneg _
    · rw [T.sum_bzLabeling_snd hc (by omega)]
      exact Nat.cast_nonneg _
  · intro c hc hcr
    obtain ⟨p, hp⟩ : ∃ p, r - c = p + 1 := ⟨r - c - 1, by omega⟩
    have h := T.sum_bzLabeling_thd_top (r := r) (p := p) (by omega)
    rw [show r - (p + 1) = c by omega] at h
    rw [hp, h, Nat.add_sub_cancel, Nat.cast_sub (ν.rowLen_anti _ _ (Nat.le_succ p))]
  · intro c hc hcr s hs
    obtain ⟨p, hp⟩ : ∃ p, r - c = p + 1 := ⟨r - c - 1, by omega⟩
    obtain rfl : c = r - (p + 1) := by omega
    rw [hp] at hs ⊢
    rcases hs.eq_or_lt with rfl | hs
    · rw [T.sum_bzLabeling_thd_top (by omega), sub_nonneg, Nat.cast_le]
      exact ν.rowLen_anti _ _ (Nat.le_succ p)
    · rw [T.sum_bzLabeling_thd (by omega) hs.le, sub_nonneg, Nat.cast_le,
        show p + 1 - s = p - s + 1 by omega]
      exact T.val.rowLen_add_sum_range_rowCount_succ_le p (p - s)

/-- A Littlewood–Richardson tableau is determined by its Berenstein–Zelevinsky pattern. -/
theorem bzLabeling_injective (hlam : lam.colLen 0 ≤ r) :
    Function.Injective (bzLabeling r : LRTableau ν lam μ → _) := by
  intro T T' h
  have hlt : ∀ p q, q < p → p < r → T.val.rowCount p q = T'.val.rowCount p q := by
    intro p q hq hp
    have h₁ := T.sum_bzLabeling_snd (r := r) (c := p - q) (s := q) (by omega) (by omega)
    rw [h, T'.sum_bzLabeling_snd (by omega) (by omega), Nat.add_sub_cancel' hq.le] at h₁
    exact_mod_cast h₁.symm
  refine Subtype.ext (SkewSemistandardYoungTableau.eq_of_rowCount_eq fun p q => ?_)
  rcases le_or_gt r p with hp | hp
  · rw [T.val.rowCount_eq_zero_of_colLen_le (hlam.trans hp),
      T'.val.rowCount_eq_zero_of_colLen_le (hlam.trans hp)]
  rcases lt_trichotomy q p with hq | rfl | hq
  · exact hlt p q hq hp
  · have h₁ := T.sum_range_rowCount_of_lt (Nat.lt_succ_self q)
    have h₂ := T'.sum_range_rowCount_of_lt (Nat.lt_succ_self q)
    rw [sum_range_succ, sum_congr rfl fun i hi => hlt q i (mem_range.mp hi) hp] at h₁
    rw [sum_range_succ] at h₂
    exact Nat.add_left_cancel (h₁.trans h₂.symm)
  · rw [T.rowCount_eq_zero_of_lt hq, T'.rowCount_eq_zero_of_lt hq]

end LRTableau

/-! ### The equivalence -/

section Equiv

variable {r : ℕ} {lam μ ν : YoungDiagram}

/-- Every Berenstein–Zelevinsky pattern is the pattern of a Littlewood–Richardson tableau. -/
private theorem exists_bzLabeling_eq (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) (hcard : lam.card = μ.card + ν.card) (y : BZPattern r lam μ ν) :
    ∃ T : LRTableau ν lam μ, T.bzLabeling r = y := by
  obtain ⟨y, hy⟩ := y
  set a := patternArray r (fun i => lam.rowLen i) (fun i => ν.rowLen i) y with ha
  have hya : arrayPattern r (fun i => μ.rowLen i) (fun i => ν.rowLen i) a = y :=
    arrayPattern_patternArray hy
      (fun i _ _ => Nat.cast_sub (μ.rowLen_anti _ _ (Nat.sub_le i 1)))
      fun i _ _ => Nat.cast_sub (ν.rowLen_anti _ _ (Nat.sub_le i 1))
  have hzero : ∀ p q, p < q → a p q = 0 := fun p q h => patternArray_of_gt h
  have hrow : ∀ p, (ν.rowLen p : ℤ) + ∑ q ∈ range (p + 1), a p q = lam.rowLen p :=
    fun p => add_sum_patternArray (ν := fun i => (ν.rowLen i : ℤ)) p
  have hcol : ∀ q < r, ∑ p ∈ range r, a p q = μ.rowLen q := by
    intro q hq
    refine sum_col_eq_of_isBZPattern (lam := fun i => (lam.rowLen i : ℤ))
      (μ := fun i => (μ.rowLen i : ℤ)) (ν := fun i => (ν.rowLen i : ℤ)) (hya ▸ hy)
      (fun c hc => ?_) hzero hrow ?_ hq
    · rw [show r - (r - (c + 1)) = c + 1 by omega, Nat.add_sub_cancel,
        Nat.cast_sub (lam.rowLen_anti _ _ (Nat.le_succ c))]
    · rw [lam.card_eq_sum_range_rowLen hlam, μ.card_eq_sum_range_rowLen hμ,
        ν.card_eq_sum_range_rowLen hν] at hcard
      exact_mod_cast hcard
  obtain ⟨T, hT⟩ := LRTableau.exists_forall_rowCount_eq hν hlam hμ (a := a)
    (fun p q h _ => hzero p q h)
    (fun p q hq hp => patternArray_nonneg hy hq hp)
    (fun p _ => hrow p) hcol
    (fun p q hq hp => by
      have h := hy.sum_thd_nonneg (r - (p + 1)) (by omega) (by omega) (p - q) (by omega)
      rw [show r - (r - (p + 1)) = p + 1 by omega, ← hya, sum_arrayPattern_thd hp (by omega),
        show p - (p - q) = q by omega, show p + 1 - (p - q) = q + 1 by omega] at h
      exact sub_nonneg.mp h)
    fun p q hq hp => by
      have h := hy.sum_fst_nonneg (q + 1) (by omega) (by omega) (r - 1 - p) (by omega)
      rw [← hya, sum_arrayPattern_fst (by omega), hcol q (by omega), hcol (q + 1) (by omega),
        sub_self, sub_self, sub_self, zero_add, show r - 1 - (r - 1 - p) = p by omega,
        show r - (r - 1 - p) = p + 1 by omega] at h
      exact sub_nonneg.mp h
  exact ⟨T, (arrayPattern_congr fun p q _ hp => hT p hp q).trans hya⟩

/-- **Littlewood–Richardson tableaux and Berenstein–Zelevinsky patterns**: for diagrams `λ, μ, ν`
with at most `r` rows and `|λ| = |μ| + |ν|`, the map `TauCeti.LRTableau.bzLabeling` is a bijection
from the Littlewood–Richardson tableaux of shape `λ / ν` and content `μ` to the patterns of `λ`,
`μ`, `ν`. Its inverse is described by `TauCeti.natCast_rowCount_lrTableauEquivBZPattern_symm`. -/
noncomputable def lrTableauEquivBZPattern (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) (hcard : lam.card = μ.card + ν.card) :
    LRTableau ν lam μ ≃ BZPattern r lam μ ν :=
  .ofBijective (fun T => ⟨T.bzLabeling r, T.isBZPattern_bzLabeling hlam⟩)
    ⟨fun _ _ h => LRTableau.bzLabeling_injective hlam (congrArg Subtype.val h), fun y =>
      (exists_bzLabeling_eq hlam hμ hν hcard y).imp fun _ hT => Subtype.ext hT⟩

@[simp]
theorem coe_lrTableauEquivBZPattern_apply (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r)
    (hν : ν.colLen 0 ≤ r) (hcard : lam.card = μ.card + ν.card) (T : LRTableau ν lam μ) :
    (lrTableauEquivBZPattern hlam hμ hν hcard T).val = T.bzLabeling r := (rfl)

/-- The number of letters `q` in row `p` of the tableau of a pattern, for `q < p`, is a partial sum
of the pattern along the line `j = p - q`. The letters `p` fill up the rest of row `p`. -/
theorem natCast_rowCount_lrTableauEquivBZPattern_symm (hlam : lam.colLen 0 ≤ r)
    (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r) (hcard : lam.card = μ.card + ν.card)
    (y : BZPattern r lam μ ν) {p q : ℕ} (hq : q < p) (hp : p < r) :
    (((lrTableauEquivBZPattern hlam hμ hν hcard).symm y).val.rowCount p q : ℤ) =
      ∑ t ∈ range (q + 1), y.val (t, p - q, r - (p - q) - t) := by
  have h := ((lrTableauEquivBZPattern hlam hμ hν hcard).symm y).sum_bzLabeling_snd (r := r)
    (c := p - q) (s := q) (by omega) (by omega)
  rw [← coe_lrTableauEquivBZPattern_apply hlam hμ hν hcard, Equiv.apply_symm_apply,
    Nat.add_sub_cancel' hq.le] at h
  exact h.symm

/-- **The Berenstein–Zelevinsky form of the Littlewood–Richardson rule**: for diagrams `λ, μ, ν`
with at most `r` rows and `|λ| = |μ| + |ν|`, the number of Berenstein–Zelevinsky patterns of `λ`,
`μ`, `ν` is the Littlewood–Richardson coefficient `c^λ_{μ ν}`, the number of Littlewood–Richardson
tableaux of shape `λ / μ` and content `ν`. -/
theorem natCard_bzPattern (hlam : lam.colLen 0 ≤ r) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (hcard : lam.card = μ.card + ν.card) :
    Nat.card (BZPattern r lam μ ν) = Nat.card (LRTableau μ lam ν) :=
  (Nat.card_congr (lrTableauEquivBZPattern hlam hμ hν hcard)).symm.trans
    (natCard_lrTableau_comm ν μ lam)

end Equiv

end TauCeti
