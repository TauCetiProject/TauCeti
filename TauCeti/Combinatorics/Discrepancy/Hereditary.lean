/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.BigOperators.Finset.Pairing

/-!
# Hereditary and linear discrepancy of a real matrix

Let `A` be a real matrix with rows indexed by `ι` and columns by `V`, and let a colouring be a map
`x : V → ℤˣ`. For finite `ι` and `V`, the hereditary discrepancy of `A` is the largest discrepancy
of a column submatrix `A(·, J)`, over all finite sets `J` of columns, and the linear discrepancy
of `A` is the largest, over weight vectors `w ∈ [-1, 1]^V`, of the least sup-norm `‖A (x - w)‖∞`
over colourings `x`: it measures how well every vector of weights can be rounded to a vector of
signs. Both definitions use real suprema, so these descriptions need bounded families: for
infinite `ι`, an unbounded supremum over the rows has the value `0`, and then the hereditary
discrepancy can be `0` also for a matrix with one column.

The rounding theorem says that linear discrepancy is at most twice hereditary discrepancy. Write
`h` for the hereditary discrepancy. For two colourings `a` and `b`, the vector `(a + b) / 2` has
entries in `{-1, 0, 1}`; colouring its zero entries by a colouring of the corresponding column
submatrix gives a colouring `x` with `‖A (x - (a + b) / 2)‖∞ ≤ h`. An induction on `q` then rounds
every weight vector with entries in `2^(-q) ℤ ∩ [-1, 1]` with error at most `2 h`, and an
approximation of an arbitrary weight vector by such vectors gives the bound `2 h` in general.

## Main definitions

* `Matrix.hereditaryDiscrepancy A`: the hereditary discrepancy of a real matrix `A`.
* `Matrix.linearDiscrepancy A`: the linear discrepancy of a real matrix `A`.

## Main statements

* `Matrix.hereditaryDiscrepancy_le_iff`: for finitely many rows and columns, the hereditary
  discrepancy is at most `c ≥ 0` exactly when, for every finite set `J` of columns, some
  colouring keeps every row sum over `J` within `[-c, c]`.
* `Matrix.discrepancy_le_hereditaryDiscrepancy`: for finitely many columns, the discrepancy is at
  most the hereditary discrepancy.
* `Matrix.hereditaryDiscrepancy_submatrix_le`: for finitely many columns, a choice of columns,
  possibly with repetitions, does not increase the hereditary discrepancy.
* `Matrix.hereditaryDiscrepancy_submatrix_le_of_finite`: for finitely many rows and columns, a
  choice of rows and columns, possibly with repetitions, does not increase the hereditary
  discrepancy.
* `Matrix.linearDiscrepancy_le_two_mul_hereditaryDiscrepancy`: for finitely many columns, the
  linear discrepancy is at most twice the hereditary discrepancy.
* `Matrix.linearDiscrepancy_le_iff`: for finitely many rows and columns, the linear discrepancy
  is at most `c ≥ 0` exactly when every weight vector can be rounded with every row error within
  `[-c, c]`.
* `Matrix.discrepancy_le_linearDiscrepancy`: for finitely many columns, the discrepancy is at
  most the linear discrepancy.

## References

* L. Lovász, J. Spencer and K. Vesztergombi, *Discrepancy of set-systems and matrices*,
  European J. Combin. 7 (1986), 151-160.
* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), Theorem 1.4.
-/

public section

namespace Matrix

open Finset

variable {ι κ V W : Type*}

/-! ### Hereditary discrepancy -/

/-- The hereditary discrepancy of a real matrix `A`: the supremum of the discrepancies of the
column submatrices `A(·, J)`, over all finite sets `J` of columns. For finite `ι` and `V` it is
the largest of these discrepancies. For infinite `V` with unbounded discrepancies of the column
submatrices, the real supremum takes its junk value `0`. For infinite `ι`, a column submatrix with
unbounded row sums has discrepancy `0`, so the hereditary discrepancy can be `0` also when `V`
has one element. -/
noncomputable def hereditaryDiscrepancy (A : Matrix ι V ℝ) : ℝ :=
  ⨆ J : Finset V, (A.submatrix id ((↑) : J → V)).discrepancy

/-- Unfolding the hereditary discrepancy: the supremum of the discrepancies of the column
submatrices. -/
theorem hereditaryDiscrepancy_def (A : Matrix ι V ℝ) :
    A.hereditaryDiscrepancy = ⨆ J : Finset V, (A.submatrix id ((↑) : J → V)).discrepancy :=
  (rfl)

/-- The hereditary discrepancy is nonnegative. -/
theorem hereditaryDiscrepancy_nonneg (A : Matrix ι V ℝ) : 0 ≤ A.hereditaryDiscrepancy :=
  Real.iSup_nonneg fun _ ↦ discrepancy_nonneg _

/-- For a matrix with finitely many columns, the discrepancy of every column submatrix is at most
the hereditary discrepancy. -/
theorem discrepancy_submatrix_le_hereditaryDiscrepancy [Finite V] (A : Matrix ι V ℝ)
    (J : Finset V) :
    (A.submatrix id ((↑) : J → V)).discrepancy ≤ A.hereditaryDiscrepancy := by
  cases nonempty_fintype V
  rw [hereditaryDiscrepancy_def]
  exact le_ciSup (f := fun J : Finset V ↦ (A.submatrix id ((↑) : J → V)).discrepancy)
    (Set.finite_range _).bddAbove J

/-- For a matrix with finitely many rows and columns and for every set `J` of columns, some
colouring keeps every row sum of `A` over `J` within the hereditary discrepancy. -/
theorem exists_forall_abs_sum_le_hereditaryDiscrepancy [Finite ι] [Finite V]
    (A : Matrix ι V ℝ) (J : Finset V) :
    ∃ x : V → ℤˣ, ∀ i, |∑ j ∈ J, A i j * ((x j : ℤ) : ℝ)| ≤ A.hereditaryDiscrepancy := by
  obtain ⟨y, hy⟩ := ((A.submatrix id ((↑) : J → V)).discrepancy_le_iff
    A.hereditaryDiscrepancy_nonneg).1 (A.discrepancy_submatrix_le_hereditaryDiscrepancy J)
  refine ⟨Function.extend ((↑) : J → V) y 1, fun i ↦ ?_⟩
  -- the extension of `y` agrees with `y` on `J`
  rw [← Finset.sum_coe_sort J]
  simpa only [submatrix_apply, id_eq, Subtype.val_injective.extend_apply] using hy i

/-- If, for every finite set `J` of columns, some colouring keeps every row sum of `A` over `J`
within `[-c, c]`, where `c ≥ 0`, then the hereditary discrepancy is at most `c`. -/
theorem hereditaryDiscrepancy_le_of_forall (A : Matrix ι V ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ J : Finset V, ∃ x : V → ℤˣ, ∀ i, |∑ j ∈ J, A i j * ((x j : ℤ) : ℝ)| ≤ c) :
    A.hereditaryDiscrepancy ≤ c := by
  refine Real.iSup_le (fun J ↦ ?_) hc
  obtain ⟨x, hx⟩ := h J
  refine ((A.submatrix id ((↑) : J → V)).discrepancy_le fun j ↦ x j).trans
    (Real.iSup_le (fun i ↦ ?_) hc)
  simpa only [submatrix_apply, id_eq, Finset.sum_coe_sort J fun j ↦ A i j * ((x j : ℤ) : ℝ)]
    using hx i

/-- For a matrix with finitely many rows and columns and for `c ≥ 0`, the hereditary discrepancy
is at most `c` exactly when, for every set `J` of columns, some colouring keeps every row sum of
`A` over `J` within `[-c, c]`. -/
theorem hereditaryDiscrepancy_le_iff [Finite ι] [Finite V] (A : Matrix ι V ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    A.hereditaryDiscrepancy ≤ c ↔
      ∀ J : Finset V, ∃ x : V → ℤˣ, ∀ i, |∑ j ∈ J, A i j * ((x j : ℤ) : ℝ)| ≤ c := by
  refine ⟨fun h J ↦ ?_, A.hereditaryDiscrepancy_le_of_forall hc⟩
  obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_le_hereditaryDiscrepancy J
  exact ⟨x, fun i ↦ (hx i).trans h⟩

/-- The discrepancy of a matrix with finitely many columns is at most its hereditary
discrepancy. -/
theorem discrepancy_le_hereditaryDiscrepancy [Fintype V] (A : Matrix ι V ℝ) :
    A.discrepancy ≤ A.hereditaryDiscrepancy := by
  have h : A.submatrix id ((↑) : ↥(univ : Finset V) → V) =
      A.submatrix (Equiv.refl ι) (Equiv.subtypeUnivEquiv (mem_univ : ∀ v : V, v ∈ univ)) := by
    ext i j
    simp
  calc A.discrepancy = (A.submatrix id ((↑) : ↥(univ : Finset V) → V)).discrepancy := by
        rw [h, discrepancy_submatrix_equiv]
    _ ≤ A.hereditaryDiscrepancy := A.discrepancy_submatrix_le_hereditaryDiscrepancy univ

/-- Pairing the columns of each fibre of `f` with opposite signs: for a finite set `J'` of
columns of `A.submatrix id f`, the discrepancy of these columns is at most the discrepancy of
`A` on the set of the points whose fibre in `J'` has odd size. -/
private theorem discrepancy_submatrix_comp_le [DecidableEq V] (A : Matrix ι V ℝ) (f : W → V)
    (J' : Finset W) :
    ((A.submatrix id f).submatrix id ((↑) : J' → W)).discrepancy ≤
      (A.submatrix id ((↑) : ((J'.image f).filter fun v ↦
        (J'.filter fun w ↦ f w = v).card % 2 = 1) → V)).discrepancy := by
  set J := (J'.image f).filter fun v ↦ (J'.filter fun w ↦ f w = v).card % 2 = 1
  obtain ⟨y, hy⟩ := (A.submatrix id ((↑) : J → V)).exists_eq_discrepancy
  choose ε hε using fun v ↦ Finset.exists_sum_units_eq_card_mod_two (J'.filter fun w ↦ f w = v)
  obtain ⟨z, hz⟩ : ∃ z : V → ℤˣ, ∀ j : J, z j = y j :=
    ⟨Function.extend ((↑) : J → V) y 1, fun j ↦ Subtype.val_injective.extend_apply _ _ _⟩
  refine (((A.submatrix id f).submatrix id ((↑) : J' → W)).discrepancy_le
    fun w ↦ ε (f w) w * z (f w)).trans_eq ?_
  rw [← hy]
  refine iSup_congr fun i ↦ congrArg abs ?_
  simp only [submatrix_apply, id_eq]
  calc _ = ∑ w ∈ J', A i (f w) * (((ε (f w) w * z (f w) : ℤˣ) : ℤ) : ℝ) :=
        Finset.sum_coe_sort J' _
    _ = ∑ v ∈ J'.image f, ∑ w ∈ J' with f w = v, A i v * ((z v : ℤ) : ℝ) * ((ε v w : ℤ) : ℝ) := by
      refine (Finset.sum_fiberwise_of_maps_to (g := f) (t := J'.image f)
        (fun w hw ↦ Finset.mem_image_of_mem f hw) _).symm.trans ?_
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w hw ↦ ?_
      rw [(Finset.mem_filter.1 hw).2]
      push_cast
      ring
    _ = ∑ v ∈ J'.image f, A i v * ((z v : ℤ) : ℝ) *
        (((J'.filter fun w ↦ f w = v).card % 2 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      rw [← Int.cast_natCast, ← hε v, Int.cast_sum]
    _ = ∑ v ∈ J, A i v * ((z v : ℤ) : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with h
      · simp [h]
      · simp [Nat.mod_two_ne_one.1 h]
    _ = _ := by
      rw [← Finset.sum_coe_sort J]
      simp only [hz]

/-- For a matrix with finitely many columns, choosing columns, possibly with repetitions, does not
increase the hereditary discrepancy. -/
theorem hereditaryDiscrepancy_submatrix_le [Finite V] (A : Matrix ι V ℝ) (f : W → V) :
    (A.submatrix id f).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy := by
  classical
  rw [hereditaryDiscrepancy_def]
  exact Real.iSup_le (fun J' ↦ (A.discrepancy_submatrix_comp_le f J').trans
    (A.discrepancy_submatrix_le_hereditaryDiscrepancy _)) A.hereditaryDiscrepancy_nonneg

/-- For a matrix with finitely many columns, each bounded in absolute value, choosing rows,
possibly with repetitions, does not increase the hereditary discrepancy. -/
private theorem hereditaryDiscrepancy_submatrix_rows_le [Finite V] (A : Matrix ι V ℝ)
    (g : κ → ι) (hA : ∀ j, BddAbove (Set.range fun i ↦ |A i j|)) :
    (A.submatrix g id).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy := by
  choose C hC using hA
  refine Real.iSup_le (fun J ↦ ?_) A.hereditaryDiscrepancy_nonneg
  obtain ⟨x, hx⟩ := (A.submatrix id ((↑) : J → V)).exists_eq_discrepancy
  have hbdd : BddAbove (Set.range fun i ↦ |∑ j : J, A i j * ((x j : ℤ) : ℝ)|) :=
    ⟨∑ j : J, C j, Set.forall_mem_range.2 fun i ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by simpa [abs_mul, abs_unit_intCast] using hC j ⟨i, rfl⟩)⟩
  refine (((A.submatrix id ((↑) : J → V)).submatrix g id).discrepancy_le x).trans ?_
  refine Real.iSup_le (fun k ↦ ?_) A.hereditaryDiscrepancy_nonneg
  exact (le_ciSup hbdd (g k)).trans
    (hx.trans_le (A.discrepancy_submatrix_le_hereditaryDiscrepancy J))

/-- For a matrix with finitely many rows and columns, choosing rows and columns, possibly with
repetitions, does not increase the hereditary discrepancy. -/
theorem hereditaryDiscrepancy_submatrix_le_of_finite [Finite ι] [Finite V] (A : Matrix ι V ℝ)
    (g : κ → ι) (f : W → V) :
    (A.submatrix g f).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy :=
  ((A.submatrix g id).hereditaryDiscrepancy_submatrix_le f).trans
    (A.hereditaryDiscrepancy_submatrix_rows_le g fun _ ↦ (Set.finite_range _).bddAbove)

/-- A matrix with no rows has hereditary discrepancy `0`. -/
@[simp]
theorem hereditaryDiscrepancy_of_isEmpty_left [IsEmpty ι] (A : Matrix ι V ℝ) :
    A.hereditaryDiscrepancy = 0 := by
  simp [hereditaryDiscrepancy_def]

/-- A matrix with no columns has hereditary discrepancy `0`. -/
@[simp]
theorem hereditaryDiscrepancy_of_isEmpty_right [IsEmpty V] (A : Matrix ι V ℝ) :
    A.hereditaryDiscrepancy = 0 := by
  refine le_antisymm (Real.iSup_le (fun J ↦ ?_) le_rfl) A.hereditaryDiscrepancy_nonneg
  have : IsEmpty J := ⟨fun j ↦ isEmptyElim j.val⟩
  exact (discrepancy_of_isEmpty_right _).le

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
    exacts [⟨(-1, -1), by rw [h]; rfl⟩, ⟨(1, -1), by rw [h]; rfl⟩, ⟨(1, 1), by rw [h]; rfl⟩]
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

/-- For `w ∈ [-1, 1]`, the integer `⌊w * 2 ^ q⌋` lies in `[-2 ^ q, 2 ^ q]`, and
`⌊w * 2 ^ q⌋ / 2 ^ q` is within `1 / 2 ^ q` of `w`. -/
private theorem abs_floor_mul_two_pow_le {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) (q : ℕ) :
    |⌊w * 2 ^ q⌋| ≤ 2 ^ q ∧ |(⌊w * 2 ^ q⌋ : ℝ) / 2 ^ q - w| ≤ 1 / 2 ^ q := by
  have hb : (0 : ℝ) < 1 / 2 ^ q := by positivity
  have h1 := Int.sub_floor_div_mul_nonneg w hb
  have h2 := Int.sub_floor_div_mul_lt w hb
  rw [div_div_eq_mul_div, div_one, mul_one_div] at h1 h2
  have hP : (0 : ℝ) < 2 ^ q := by positivity
  have hlow := Int.floor_mono (show ((-2 ^ q : ℤ) : ℝ) ≤ w * 2 ^ q by push_cast; nlinarith [hw.1])
  have hup := Int.floor_mono (show w * 2 ^ q ≤ ((2 ^ q : ℤ) : ℝ) by push_cast; nlinarith [hw.2])
  rw [Int.floor_intCast] at hlow hup
  exact ⟨abs_le.2 ⟨hlow, hup⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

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
  have hfl (j : V) := abs_floor_mul_two_pow_le (hw j) q
  obtain ⟨x, hx⟩ := A.exists_forall_abs_sum_mul_sub_div_two_pow_le q _ fun j ↦ (hfl j).1
  refine ⟨x, fun i ↦ ?_⟩
  have hterm (j : V) : |A i j * ((⌊w j * 2 ^ q⌋ : ℝ) / 2 ^ q - w j)| ≤ |A i j| / 2 ^ q := by
    rw [abs_mul, div_eq_mul_one_div |A i j|]
    exact mul_le_mul_of_nonneg_left (hfl j).2 (abs_nonneg _)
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

/-- If some column of `A` is unbounded in absolute value, then for every `w : V → ℝ` some
colouring `x` has unbounded row errors `|∑ k, A i k * (x k - w k)|`. -/
private theorem exists_not_bddAbove_abs_sum_mul_sub [Fintype V] (A : Matrix ι V ℝ) (w : V → ℝ)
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
    exact (hr x).not_ge ((hx ⟨r x, x, rfl⟩).trans (by linarith))
  · push Not at hA
    obtain ⟨j, hj⟩ := hA
    obtain ⟨x, hx⟩ := A.exists_not_bddAbove_abs_sum_mul_sub (fun j ↦ (w j : ℝ)) hj
    refine (Finite.ciInf_le _ x).trans ?_
    rw [ciSup_of_not_bddAbove hx, Real.sSup_empty]
    positivity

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
  exact le_ciSup ⟨2 * A.hereditaryDiscrepancy, Set.forall_mem_range.2
    A.iInf_iSup_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy⟩ w

/-- The discrepancy of a matrix with finitely many columns is at most its linear
discrepancy. -/
theorem discrepancy_le_linearDiscrepancy [Fintype V] (A : Matrix ι V ℝ) :
    A.discrepancy ≤ A.linearDiscrepancy := by
  have h := le_ciSup (f := fun w : V → Set.Icc (-1 : ℝ) 1 ↦ ⨅ x : V → ℤˣ,
      ⨆ i, |∑ j, A i j * (((x j : ℤ) : ℝ) - (w j : ℝ))|)
    ⟨2 * A.hereditaryDiscrepancy, Set.forall_mem_range.2
      A.iInf_iSup_abs_sum_mul_sub_le_two_mul_hereditaryDiscrepancy⟩ fun _ ↦ ⟨0, by norm_num⟩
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

end Matrix
