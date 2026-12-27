/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Hereditary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.Floor.Abs

/-!
# Linear discrepancy of a real matrix

Let `A` be a real matrix with rows indexed by `ι` and columns by `V`, and let a colouring be a map
`x : V → ℤˣ`. For finite `ι` and `V`, the linear discrepancy
of `A` is the largest, over weight vectors `w ∈ [-1, 1]^V`, of the least sup-norm `‖A (x - w)‖∞`
over colourings `x`: it measures how well every vector of weights can be rounded to a vector of
signs. The definition uses real suprema, so this description needs bounded families: for
infinite `ι`, an unbounded supremum over the rows has the value `0`.

The rounding theorem says that linear discrepancy is at most twice hereditary discrepancy. Write
`h` for the hereditary discrepancy. For two colourings `a` and `b`, the vector `(a + b) / 2` has
entries in `{-1, 0, 1}`; colouring its zero entries by a colouring of the corresponding column
submatrix gives a colouring `x` with `‖A (x - (a + b) / 2)‖∞ ≤ h`. An induction on `q` then rounds
every weight vector with entries in `2^(-q) ℤ ∩ [-1, 1]` with error at most `2 h`, and an
approximation of an arbitrary weight vector by such vectors gives the bound `2 h` in general.

## Main definitions

* `Matrix.linearDiscrepancy A`: the linear discrepancy of a real matrix `A`.

## Main statements

* `Matrix.exists_not_bddAbove_abs_sum_mul_sub`: if some column of `A` is unbounded, then for
  every `w` some colouring `x` has unbounded row errors `|∑ k, A i k * (x k - w k)|`.
* `Matrix.linearDiscrepancy_le_two_mul_hereditaryDiscrepancy`: for finitely many columns, the
  linear discrepancy is at most twice the hereditary discrepancy.
* `Matrix.linearDiscrepancy_le_iff`: for finitely many rows and columns, the linear discrepancy
  is at most `c ≥ 0` exactly when every weight vector can be rounded with every row error within
  `[-c, c]`.
* `Matrix.exists_int_forall_abs_sum_mul_sub_le_linearDiscrepancy_div_two`: for finitely many rows
  and columns, every real vector has an integer approximation with row errors at most half the
  linear discrepancy.
* `Matrix.discrepancy_le_linearDiscrepancy`: for finitely many columns, the discrepancy is at
  most the linear discrepancy.

## References

* L. Lovász, J. Spencer and K. Vesztergombi, *Discrepancy of set-systems and matrices*,
  European J. Combin. 7 (1986), 151-160.
* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), Theorem 1.4 (the `0/1` form `lindisc ≤ herdisc`, equivalent to the
  `±1` bound with constant `2`).
-/

public section

namespace Matrix

open Finset

variable {ι V : Type*}

/-! ### Linear discrepancy -/

/-- The linear discrepancy of a real matrix `A`: the supremum, over weight vectors
`w ∈ [-1, 1]^V`, of the least, over colourings `x : V → ℤˣ`, of the supremum over the rows `i`
of `|∑ j, A i j * (x j - w j)|`. The supremum over rows is a real supremum, so it takes its junk
value `0` for unbounded rows; for finite `ι` this does not happen. -/
noncomputable def linearDiscrepancy [Fintype V] (A : Matrix ι V ℝ) : ℝ :=
  ⨆ w : V → Set.Icc (-1 : ℝ) 1, ⨅ x : V → ℤˣ,
    ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|

/-- Unfolding the linear discrepancy. -/
theorem linearDiscrepancy_def [Fintype V] (A : Matrix ι V ℝ) :
    A.linearDiscrepancy = ⨆ w : V → Set.Icc (-1 : ℝ) 1, ⨅ x : V → ℤˣ,
      ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))| :=
  (rfl)

/-- The linear discrepancy is nonnegative. -/
theorem linearDiscrepancy_nonneg [Fintype V] (A : Matrix ι V ℝ) : 0 ≤ A.linearDiscrepancy :=
  Real.iSup_nonneg fun _ ↦ Real.iInf_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- A matrix with no rows has linear discrepancy `0`. -/
@[simp]
theorem linearDiscrepancy_of_isEmpty_left [IsEmpty ι] [Fintype V] (A : Matrix ι V ℝ) :
    A.linearDiscrepancy = 0 := by
  simp [linearDiscrepancy_def]

/-- A matrix with no columns has linear discrepancy `0`. -/
@[simp]
theorem linearDiscrepancy_of_isEmpty_right [Fintype V] [IsEmpty V] (A : Matrix ι V ℝ) :
    A.linearDiscrepancy = 0 := by
  simp [linearDiscrepancy_def]

/-- If every weight vector `w ∈ [-1, 1]^V` can be rounded to a colouring `x` with every row of
`A (x - w)` within `[-c, c]`, where `c ≥ 0`, then the linear discrepancy is at most `c`. -/
theorem linearDiscrepancy_le_of_forall [Fintype V] (A : Matrix ι V ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : V → Set.Icc (-1 : ℝ) 1, ∃ x : V → ℤˣ,
      ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))| ≤ c) :
    A.linearDiscrepancy ≤ c := by
  refine Real.iSup_le (fun w ↦ ?_) hc
  obtain ⟨x, hx⟩ := h w
  exact (Finite.ciInf_le _ x).trans (Real.iSup_le hx hc)

/-- If some column of `A` is unbounded in absolute value, then for every `w : V → ℝ` some
colouring `x` has unbounded row errors `|∑ k, A i k * (x k - w k)|`. -/
theorem exists_not_bddAbove_abs_sum_mul_sub [Fintype V] (A : Matrix ι V ℝ) (w : V → ℝ)
    {j : V} (hj : ¬BddAbove (Set.range fun i ↦ |A i j|)) :
    ∃ x : V → ℤˣ, ¬BddAbove (Set.range fun i ↦ |∑ k, A i k * (((x k : ℤ) : ℝ) - w k)|) := by
  classical
  by_contra! h
  obtain ⟨B₁, hB₁⟩ := h 1
  obtain ⟨B₂, hB₂⟩ := h (Function.update (1 : V → ℤˣ) j (-1))
  refine hj ⟨(B₁ + B₂) / 2, Set.forall_mem_range.2 fun i ↦ ?_⟩
  -- two colourings that differ only at `j` have row sums that differ by `2 * A i j`
  have hdiff : ∑ k, A i k * ((((1 : V → ℤˣ) k : ℤ) : ℝ) - w k) -
      ∑ k, A i k * ((((Function.update (1 : V → ℤˣ) j (-1) k : ℤˣ) : ℤ) : ℝ) - w k) =
        2 * A i j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [Function.update_self, Pi.one_apply, Units.val_one, Units.val_neg]
      push_cast
      ring
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  have h₁ := hB₁ ⟨i, rfl⟩
  have h₂ := hB₂ ⟨i, rfl⟩
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-! ### Rounding: linear discrepancy is at most twice hereditary discrepancy -/

/-- For a matrix with finitely many rows and columns and for two colourings `a` and `b`, some
colouring `x` keeps every row of `A (x - (a + b) / 2)` within the hereditary discrepancy. -/
theorem exists_forall_abs_sum_mul_sub_add_div_two_le_hereditaryDiscrepancy [Finite ι]
    [Fintype V] (A : Matrix ι V ℝ) (a b : V → ℤˣ) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (((a j : ℤ) : ℝ) + ((b j : ℤ) : ℝ)) / 2)|
      ≤ A.hereditaryDiscrepancy := by
  classical
  obtain ⟨y, hy⟩ := A.exists_forall_abs_sum_le_hereditaryDiscrepancy {j | a j ≠ b j}
  refine ⟨fun j ↦ if a j = b j then a j else y j, fun i ↦ ?_⟩
  have hterm (j : V) : A i j * ((((if a j = b j then a j else y j : ℤˣ) : ℤ) : ℝ) -
      (((a j : ℤ) : ℝ) + ((b j : ℤ) : ℝ)) / 2) =
      if a j ≠ b j then A i j * ((y j : ℤ) : ℝ) else 0 := by
    by_cases hab : a j = b j
    · simp [hab]
    · -- the opposite signs `a j = -b j` cancel in the midpoint
      have hsum : ((a j : ℤ) : ℝ) + ((b j : ℤ) : ℝ) = 0 := by
        rw [Int.units_ne_iff_eq_neg.1 hab]
        push_cast
        ring
      simp [hab, hsum]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter]
  exact hy i

/-- Rounding of weights in `{-1, 0, 1}`: if `m : V → ℤ` has `|m j| ≤ 1` for every `j`, then
some colouring `x` keeps every row of `A (x - m)` within the hereditary discrepancy. -/
private theorem exists_forall_abs_sum_mul_sub_le_hereditaryDiscrepancy_of_abs_le_one [Finite ι]
    [Fintype V] (A : Matrix ι V ℝ) (m : V → ℤ) (hm : ∀ j, |m j| ≤ 1) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (m j : ℝ))|
      ≤ A.hereditaryDiscrepancy := by
  have hab (j : V) : ∃ ab : ℤˣ × ℤˣ, (ab.1 : ℤ) + ab.2 = 2 * m j := by
    have hmj := hm j
    rw [abs_le] at hmj
    obtain h | h | h : m j = -1 ∨ m j = 0 ∨ m j = 1 := by omega
    exacts [⟨(-1, -1), by norm_num [h]⟩, ⟨(1, -1), by norm_num [h]⟩, ⟨(1, 1), by norm_num [h]⟩]
  choose ab hab using hab
  obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_mul_sub_add_div_two_le_hereditaryDiscrepancy
    (fun j ↦ (ab j).1) fun j ↦ (ab j).2
  have hm' (j : V) : (m j : ℝ) = ((((ab j).1 : ℤ) : ℝ) + (((ab j).2 : ℤ) : ℝ)) / 2 := by
    have := congrArg (Int.cast (R := ℝ)) (hab j)
    push_cast at this
    rw [this]
    ring
  refine ⟨x, fun i ↦ ?_⟩
  simp only [hm']
  exact hx i

/-- Dyadic rounding: if `m : V → ℤ` has `|m j| ≤ 2 ^ q` for every `j`, then some colouring `x`
keeps every row of `A (x - m / 2 ^ q)` within twice the hereditary discrepancy. -/
private theorem exists_forall_abs_sum_mul_sub_div_two_pow_le [Finite ι] [Fintype V]
    (A : Matrix ι V ℝ) (q : ℕ) (m : V → ℤ) (hm : ∀ j, |m j| ≤ 2 ^ q) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (m j : ℝ) / 2 ^ q)|
      ≤ 2 * A.hereditaryDiscrepancy := by
  have h0 := A.hereditaryDiscrepancy_nonneg
  induction q generalizing m with
  | zero =>
    obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_mul_sub_le_hereditaryDiscrepancy_of_abs_le_one m
      fun j ↦ by simpa only [pow_zero] using hm j
    refine ⟨x, fun i ↦ ?_⟩
    simp only [pow_zero, div_one]
    linarith [hx i]
  | succ q ih =>
    let y : V → ℤˣ := fun j ↦ if 0 ≤ m j then 1 else -1
    have hy (j : V) : |m j - (y j : ℤ) * 2 ^ q| ≤ 2 ^ q := by
      have hmj := hm j
      rw [pow_succ, abs_le] at hmj
      rw [abs_le]
      by_cases h : 0 ≤ m j
      · have hyj : (y j : ℤ) = 1 := by simp [y, h]
        rw [hyj]
        constructor <;> linarith
      · have hyj : (y j : ℤ) = -1 := by simp [y, h]
        rw [hyj]
        constructor <;> linarith
    obtain ⟨x', hx'⟩ := ih (fun j ↦ m j - (y j : ℤ) * 2 ^ q) hy
    obtain ⟨x, hx⟩ :=
      A.exists_forall_abs_sum_mul_sub_add_div_two_le_hereditaryDiscrepancy x' y
    refine ⟨x, fun i ↦ ?_⟩
    have hsplit : ∑ j, A i j * (((x j : ℤ) : ℝ) - (m j : ℝ) / 2 ^ (q + 1)) =
        ∑ j, A i j * (((x j : ℤ) : ℝ) - (((x' j : ℤ) : ℝ) + ((y j : ℤ) : ℝ)) / 2) +
          (∑ j, A i j * (((x' j : ℤ) : ℝ) - ((m j - (y j : ℤ) * 2 ^ q : ℤ) : ℝ) / 2 ^ q)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast
      field_simp
      ring
    rw [hsplit]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ A.hereditaryDiscrepancy + 2 * A.hereditaryDiscrepancy / 2 := by
        rw [abs_div, abs_two]
        gcongr
        exacts [hx i, hx' i]
      _ = 2 * A.hereditaryDiscrepancy := by ring

/-- For a matrix with finitely many rows and columns, every weight vector `w ∈ [-1, 1]^V` can be
rounded to a colouring `x` with every row of `A (x - w)` within
`2 * hereditaryDiscrepancy A + ε`, for every `ε > 0`. -/
private theorem exists_forall_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy_add [Finite ι]
    [Fintype V] (A : Matrix ι V ℝ) {w : V → ℝ} (hw : ∀ j, w j ∈ Set.Icc (-1 : ℝ) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - w j)|
      ≤ 2 * A.hereditaryDiscrepancy + ε := by
  cases nonempty_fintype ι
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt ((∑ i, ∑ j, |A i j|) / ε) (one_lt_two (α := ℝ))
  have hP : (0 : ℝ) < 2 ^ q := by positivity
  have hfl (j : V) : |⌊w j * 2 ^ q⌋| ≤ 2 ^ q := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.abs_floor_mul_natCast_le (hw j) (2 ^ q)
  have hfr (j : V) : |(⌊w j * 2 ^ q⌋ : ℝ) / 2 ^ q - w j| ≤ 1 / 2 ^ q := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      Int.abs_floor_mul_natCast_div_natCast_sub_le (w j) (Nat.two_pow_pos q)
  obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_mul_sub_div_two_pow_le q _ hfl
  refine ⟨x, fun i ↦ ?_⟩
  have hterm (j : V) : |A i j * ((⌊w j * 2 ^ q⌋ : ℝ) / 2 ^ q - w j)| ≤ |A i j| / 2 ^ q := by
    rw [abs_mul, div_eq_mul_one_div |A i j|]
    exact mul_le_mul_of_nonneg_left (hfr j) (abs_nonneg _)
  have hrow : ∑ j, |A i j| / 2 ^ q ≤ ε := by
    rw [← Finset.sum_div, div_le_iff₀ hP]
    refine (Finset.single_le_sum (f := fun i ↦ ∑ j, |A i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans ?_
    rw [div_lt_iff₀ hε] at hq
    linarith
  have hsplit : ∑ j, A i j * (((x j : ℤ) : ℝ) - w j) =
      ∑ j, A i j * (((x j : ℤ) : ℝ) - (⌊w j * 2 ^ q⌋ : ℝ) / 2 ^ q) +
        ∑ j, A i j * ((⌊w j * 2 ^ q⌋ : ℝ) / 2 ^ q - w j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 * A.hereditaryDiscrepancy + ε := add_le_add (hx i)
        (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)).trans hrow)

/-- For a matrix with finitely many columns and for every weight vector `w ∈ [-1, 1]^V`, the
least supremum of the row errors `|∑ j, A i j * (x j - w j)|` over colourings `x` is at most
twice the hereditary discrepancy. -/
private theorem iInf_iSup_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy [Fintype V]
    (A : Matrix ι V ℝ) (w : V → Set.Icc (-1 : ℝ) 1) :
    ⨅ x : V → ℤˣ, ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|
      ≤ 2 * A.hereditaryDiscrepancy := by
  have h0 := A.hereditaryDiscrepancy_nonneg
  by_cases hA : ∀ j, BddAbove (Set.range fun i ↦ |A i j|)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_contra! hlt
    -- every colouring has a row with error above `2 * hereditaryDiscrepancy A + ε`
    have hrow (x : V → ℤˣ) : ∃ i, 2 * A.hereditaryDiscrepancy + ε <
        |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))| := by
      have hx := hlt.trans_le (Finite.ciInf_le _ x)
      rcases isEmpty_or_nonempty ι with hι | hι
      · rw [Real.iSup_of_isEmpty] at hx
        linarith
      · exact exists_lt_of_lt_ciSup hx
    choose r hr using hrow
    -- the finitely many rows `r x` already give a contradiction
    obtain ⟨x, hx⟩ := (A.submatrix ((↑) : Set.range r → ι) id)
      |>.exists_forall_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy_add
        (w := fun j ↦ (w j : ℝ)) (fun j ↦ (w j).property) hε
    have hle := A.hereditaryDiscrepancy_submatrix_rows_le ((↑) : Set.range r → ι) hA
    have hxr : |∑ j, A (r x) j * (((x j : ℤ) : ℝ) - (w j : ℝ))| ≤
        2 * (A.submatrix ((↑) : Set.range r → ι) id).hereditaryDiscrepancy + ε := by
      simpa only [submatrix_apply, id_eq] using hx ⟨r x, x, rfl⟩
    exact (hr x).not_ge (hxr.trans (by linarith))
  · push Not at hA
    obtain ⟨j, hj⟩ := hA
    obtain ⟨x, hx⟩ := A.exists_not_bddAbove_abs_sum_mul_sub (fun j ↦ (w j : ℝ)) hj
    refine (Finite.ciInf_le _ x).trans ?_
    rw [ciSup_of_not_bddAbove hx, Real.sSup_empty]
    positivity

/-- For a matrix with finitely many columns, the least row errors over colourings, as a function
of the weight vector `w ∈ [-1, 1]^V`, are bounded above. -/
private theorem bddAbove_range_iInf_iSup_abs_sum_mul_sub [Fintype V] (A : Matrix ι V ℝ) :
    BddAbove (Set.range fun w : V → Set.Icc (-1 : ℝ) 1 ↦
      ⨅ x : V → ℤˣ, ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|) :=
  ⟨2 * A.hereditaryDiscrepancy, Set.forall_mem_range.2
    A.iInf_iSup_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy⟩

/-- **Rounding theorem** (Lovász, Spencer and Vesztergombi): the linear discrepancy of a real
matrix with finitely many columns is at most twice its hereditary discrepancy. -/
theorem linearDiscrepancy_le_two_mul_hereditaryDiscrepancy [Fintype V]
    (A : Matrix ι V ℝ) : A.linearDiscrepancy ≤ 2 * A.hereditaryDiscrepancy :=
  Real.iSup_le A.iInf_iSup_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy
    (mul_nonneg zero_le_two A.hereditaryDiscrepancy_nonneg)

/-- For a matrix with finitely many rows and columns, every weight vector `w ∈ [-1, 1]^V` can be
rounded to a colouring `x` with every row of `A (x - w)` within the linear discrepancy. -/
theorem exists_forall_abs_sum_mul_sub_le_linearDiscrepancy [Finite ι] [Fintype V]
    (A : Matrix ι V ℝ) (w : V → Set.Icc (-1 : ℝ) 1) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))| ≤ A.linearDiscrepancy := by
  obtain ⟨x, hx⟩ := Finite.ciInf_mem fun x : V → ℤˣ ↦
    ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|
  refine ⟨x, fun i ↦ (Finite.le_ciSup
    (fun i ↦ |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|) i).trans (hx.trans_le ?_)⟩
  rw [linearDiscrepancy_def]
  exact le_ciSup A.bddAbove_range_iInf_iSup_abs_sum_mul_sub w

/-- The discrepancy of a matrix with finitely many columns is at most its linear
discrepancy. -/
theorem discrepancy_le_linearDiscrepancy [Fintype V] (A : Matrix ι V ℝ) :
    A.discrepancy ≤ A.linearDiscrepancy := by
  have h := le_ciSup (f := fun w : V → Set.Icc (-1 : ℝ) 1 ↦ ⨅ x : V → ℤˣ,
      ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|)
    A.bddAbove_range_iInf_iSup_abs_sum_mul_sub fun _ ↦ ⟨0, by norm_num⟩
  rw [discrepancy_def, linearDiscrepancy_def]
  simpa only [sub_zero] using h

/-- For a matrix with finitely many rows and columns and for `c ≥ 0`, the linear discrepancy is
at most `c` exactly when every weight vector `w ∈ [-1, 1]^V` can be rounded to a colouring `x`
with every row of `A (x - w)` within `[-c, c]`. -/
theorem linearDiscrepancy_le_iff [Finite ι] [Fintype V] (A : Matrix ι V ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    A.linearDiscrepancy ≤ c ↔ ∀ w : V → Set.Icc (-1 : ℝ) 1, ∃ x : V → ℤˣ,
      ∀ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))| ≤ c :=
  ⟨fun h w ↦ (A.exists_forall_abs_sum_mul_sub_le_linearDiscrepancy w).imp
    fun _ hx i ↦ (hx i).trans h, A.linearDiscrepancy_le_of_forall hc⟩

/-- For a matrix with finitely many rows and columns, every real vector can be rounded to an integer
vector with every row error at most half the linear discrepancy. -/
theorem exists_int_forall_abs_sum_mul_sub_le_linearDiscrepancy_div_two [Finite ι] [Fintype V]
    (A : Matrix ι V ℝ) (w : V → ℝ) :
    ∃ z : V → ℤ, ∀ i, |∑ j, A i j * (w j - z j)| ≤ A.linearDiscrepancy / 2 := by
  let u : V → Set.Icc (-1 : ℝ) 1 := fun j ↦ ⟨2 * Int.fract (w j) - 1, by
    have h₀ := Int.fract_nonneg (w j)
    have h₁ := Int.fract_lt_one (w j)
    constructor <;> linarith⟩
  obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_mul_sub_le_linearDiscrepancy u
  let z : V → ℤ := fun j ↦ ⌊w j⌋ + ((x j : ℤ) + 1) / 2
  have hz (j) : (z j : ℝ) = (⌊w j⌋ : ℝ) + (((x j : ℤ) : ℝ) + 1) / 2 := by
    rcases Int.isUnit_eq_one_or (x j).isUnit with h | h <;> simp [z, h]
  refine ⟨z, fun i ↦ ?_⟩
  have heq : ∑ j, A i j * (w j - z j) =
      -(∑ j, A i j * (((x j : ℤ) : ℝ) - (u j : ℝ))) / 2 := by
    simp only [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hz]
    simp only [u, Int.fract]
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hx i) (by norm_num)

end Matrix
