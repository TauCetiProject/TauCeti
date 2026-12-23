/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A nonsingular principal submatrix of full rank

A symmetric matrix `M` over a field has a nonsingular principal submatrix whose order is the rank
of `M`: choose a set `Y` of indices whose rows form a basis of the row space. A vector `z` in the
kernel of the principal submatrix on `Y`, extended by zero, is orthogonal to the rows indexed by
`Y`, hence to every row; by symmetry, the combination `∑ y ∈ Y, z y • M y` of rows is then zero,
and `z = 0` by the independence of these rows.

For instance, if `θ` is an eigenvalue of a real symmetric matrix `A` of multiplicity `k`, the
principal submatrix of `θ I - A` on some `n - k` indices is nonsingular. For an adjacency matrix
this produces the star sets of `θ`.

## Main results

* `Matrix.IsSymm.exists_card_eq_rank_isUnit_det_submatrix`: a symmetric matrix over a field has a
  principal submatrix of order its rank with unit determinant.
-/

public section

open Finset

namespace Matrix

variable {K n : Type*} [Field K] [Finite n] [DecidableEq n]

/-- A symmetric matrix `M` over a field has a nonsingular principal submatrix whose order is its
rank: for some set `Y` of `rank M` indices, the principal submatrix of `M` on `Y` has unit
determinant. -/
theorem IsSymm.exists_card_eq_rank_isUnit_det_submatrix {M : Matrix n n K} (hM : M.IsSymm) :
    ∃ Y : Finset n, #Y = M.rank ∧ IsUnit (M.submatrix ((↑) : Y → n) (↑)).det := by
  have := Fintype.ofFinite n
  obtain ⟨b, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K M) (Set.empty_subset Set.univ)
  obtain ⟨Y, rfl⟩ := b.toFinite.exists_finset_coe
  -- reindex the independent family from the subtype of `(Y : Set n)` to the subtype of `Y`
  have hli' : LinearIndependent K (fun y : Y ↦ M y) :=
    hli.linearIndependent.comp (fun y : Y ↦ ⟨y, Finset.mem_coe.2 y.property⟩) fun _ _ h ↦
      Subtype.ext (congrArg Subtype.val h)
  have hspan' : Submodule.span K (Set.range M) ≤ Submodule.span K (M '' Y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hspan ⟨i, Set.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · rw [← finrank_span_range_row, ← Fintype.card_coe, ← finrank_span_eq_card hli']
    have hrange : Set.range (fun y : Y ↦ M y) = M '' Y := (Set.image_eq_range M Y).symm
    have : Submodule.span K (Set.range (fun y : Y ↦ M y)) = Submodule.span K (Set.range M.row) :=
      le_antisymm (Submodule.span_mono (by rw [hrange]; exact Set.image_subset_range M Y))
        (by rw [hrange]; exact hspan')
    rw [this]
  · rw [isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨z, hz0, hz⟩
    let g : n → K := fun i ↦ if h : i ∈ Y then z ⟨i, h⟩ else 0
    have hg (r : n → K) : r ⬝ᵥ g = ∑ y : Y, r y * z y := by
      rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ Y), ← Finset.sum_coe_sort Y]
      · simp [g]
      · intro i _ hi; simp [g, hi]
    -- the functional `r ↦ r ⬝ᵥ g` vanishes on the rows indexed by `Y`, hence on every row
    have hrow : ∀ r ∈ Submodule.span K (M '' Y), r ⬝ᵥ g = 0 := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨y, hy, rfl⟩ := hr
        rw [hg]
        simpa [mulVec, dotProduct] using congrFun hz ⟨y, hy⟩
      | zero => simp
      | add r s _ _ hr hs => simp [add_dotProduct, hr, hs]
      | smul a r _ hr => simp [smul_dotProduct, hr]
    -- by symmetry the combination `∑ y, z y • M y` of rows is `M *ᵥ g`, which is therefore zero
    have hsum : ∑ y : Y, z y • M y = 0 := by
      ext j
      have := hrow (M j) (hspan' (Submodule.subset_span ⟨j, rfl⟩))
      rw [hg] at this
      simpa [Finset.sum_apply, ← hM.apply j, mul_comm] using this
    exact hz0 (funext fun y ↦ linearIndependent_iff'.1 hli' univ z hsum y (mem_univ y))

end Matrix
