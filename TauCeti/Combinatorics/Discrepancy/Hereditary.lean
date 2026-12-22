/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Algebra.BigOperators.Ring.Int

/-!
# Hereditary discrepancy of a real matrix

Let `A` be a real matrix with rows indexed by `ι` and columns by `V`, and let a colouring be a map
`x : V → ℤˣ`. For finite `ι` and `V`, the hereditary discrepancy of `A` is the largest discrepancy
of a column submatrix `A(·, J)`, over all finite sets `J` of columns. The definition uses real
suprema, so this description needs bounded families: for
infinite `ι`, an unbounded supremum over the rows has the value `0`, and then the hereditary
discrepancy can be `0` also for a matrix with one column.

## Main definitions

* `Matrix.hereditaryDiscrepancy A`: the hereditary discrepancy of a real matrix `A`.

## Main statements

* `Matrix.hereditaryDiscrepancy_le_iff`: for finitely many rows and columns, the hereditary
  discrepancy is at most `c ≥ 0` exactly when, for every finite set `J` of columns, some
  colouring keeps every row sum over `J` within `[-c, c]`.
* `Matrix.discrepancy_le_hereditaryDiscrepancy`: for finitely many columns, the discrepancy is at
  most the hereditary discrepancy.
* `Matrix.hereditaryDiscrepancy_submatrix_columns_le`: for finitely many columns, a choice of
  columns, possibly with repetitions, does not increase the hereditary discrepancy.
* `Matrix.hereditaryDiscrepancy_submatrix_le`: for finitely many rows and columns, a
  choice of rows and columns, possibly with repetitions, does not increase the hereditary
  discrepancy.

## References

* L. Lovász, J. Spencer and K. Vesztergombi, *Discrepancy of set-systems and matrices*,
  European J. Combin. 7 (1986), 151-160.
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
theorem hereditaryDiscrepancy_submatrix_columns_le [Finite V] (A : Matrix ι V ℝ) (f : W → V) :
    (A.submatrix id f).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy := by
  classical
  rw [hereditaryDiscrepancy_def]
  exact Real.iSup_le (fun J' ↦ (A.discrepancy_submatrix_comp_le f J').trans
    (A.discrepancy_submatrix_le_hereditaryDiscrepancy _)) A.hereditaryDiscrepancy_nonneg

/-- For a matrix with finitely many columns, each bounded in absolute value, choosing rows,
possibly with repetitions, does not increase the hereditary discrepancy. -/
theorem hereditaryDiscrepancy_submatrix_rows_le [Finite V] (A : Matrix ι V ℝ)
    (g : κ → ι) (hA : ∀ j, BddAbove (Set.range fun i ↦ |A i j|)) :
    (A.submatrix g id).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy := by
  choose C hC using hA
  refine Real.iSup_le (fun J ↦ ?_) A.hereditaryDiscrepancy_nonneg
  obtain ⟨x, hx⟩ := (A.submatrix id ((↑) : J → V)).exists_eq_discrepancy
  have hbdd : BddAbove (Set.range fun i ↦ |∑ j : J, A i j * ((x j : ℤ) : ℝ)|) :=
    ⟨∑ j : J, C j, Set.forall_mem_range.2 fun i ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by simpa [abs_mul, abs_unit_intCast] using hC j ⟨i, rfl⟩)⟩
  simp only [submatrix_apply, id_eq] at hx
  refine (((A.submatrix g id).submatrix id ((↑) : J → V)).discrepancy_le x).trans ?_
  refine Real.iSup_le (fun k ↦ ?_) A.hereditaryDiscrepancy_nonneg
  simp only [submatrix_apply, id_eq]
  exact (le_ciSup hbdd (g k)).trans
    (hx.trans_le (A.discrepancy_submatrix_le_hereditaryDiscrepancy J))

/-- For a matrix with finitely many rows and columns, choosing rows and columns, possibly with
repetitions, does not increase the hereditary discrepancy. -/
theorem hereditaryDiscrepancy_submatrix_le [Finite ι] [Finite V] (A : Matrix ι V ℝ)
    (g : κ → ι) (f : W → V) :
    (A.submatrix g f).hereditaryDiscrepancy ≤ A.hereditaryDiscrepancy :=
  ((A.submatrix g id).hereditaryDiscrepancy_submatrix_columns_le f).trans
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

end Matrix
