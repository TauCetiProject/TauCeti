/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

/-!
# Deciding membership in a finite span by row reduction

The reduced rows returned by `TauCeti.rowReduce` form an identity matrix on their pivot
columns. Thus a vector in the row space determines its coefficients in those rows simply by
its values at the pivots. Reconstructing the vector with these coefficients gives a membership
test requiring just one elimination, even over an infinite division ring.

* `List.mem_span_iff_eq_sum_rowReduceMatrix` gives the reconstruction criterion.
* `Set.decidableMemSpan` applies it to a finite set of vectors with arbitrary finite
  coordinate type. Neither the generators nor the coordinates need a chosen order.
-/

public section

variable {F : Type*} [DivisionRing F] [DecidableEq F]

namespace List

open TauCeti

/-- A vector belongs to the span of a list of rows exactly when it is the linear combination
of the reduced rows with coefficients given by its entries in the pivot columns. -/
theorem mem_span_iff_eq_sum_rowReduceMatrix {n : ℕ} (L : List (Fin n → F)) (x : Fin n → F) :
    x ∈ Submodule.span F {v | v ∈ L} ↔
      x = ∑ i, x (pivotColumn L i) • (rowReduceMatrix L).row i := by
  rw [← span_rowReduce, ← range_row_rowReduceMatrix, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finset.sum_apply, Matrix.row_apply, rowReduceMatrix_pivotColumn]
  · exact fun h ↦ ⟨fun i ↦ x (pivotColumn L i), h.symm⟩

end List

namespace Set

/-- Decide membership in the span of a finite set of finite-dimensional coordinate vectors.
Enumerate the generators and coordinates under `Trunc` since the decision is independent of
both enumerations. -/
instance decidableMemSpan {ι : Type*} [Fintype ι] (s : Set (ι → F)) [Fintype s] (x : ι → F) :
    Decidable (x ∈ Submodule.span F s) :=
  (Fintype.truncFinBijection ι).recOnSubsingleton fun e ↦
  (Fintype.truncFinBijection s).recOnSubsingleton fun g ↦
    let f := LinearMap.funLeft F F e.val
    let L := List.ofFn (f ∘ Subtype.val ∘ g.val)
    decidable_of_iff _ <| (L.mem_span_iff_eq_sum_rowReduceMatrix (f x)).symm.trans <| by
      have hL : {v | v ∈ L} = f '' s := by
        simp only [L, List.mem_ofFn', Set.ofPred_mem_eq, Set.range_comp f,
          g.property.2.range_comp, Subtype.range_val]
      rw [hL]
      exact Submodule.apply_mem_span_image_iff_mem_span
        (LinearMap.funLeft_injective_of_surjective F F _ e.property.2)

end Set
