/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Dimension of a subspace from its projections to coordinate subspaces

Let `V` be a vector space with a basis whose indices are graded by a function `w`, and let `P` be a
subspace. This file bounds the dimension of `P` by the dimensions of its projections to the spans of
the basis vectors of a given degree. The subspace `P` need not be graded.

## Main results

* `Module.Basis.rank_le_card_of_rank_map_restrictProj_le`: if each projection has dimension at most
  the number of indices of its degree in a finite set `C`, then `P` has dimension at most `#C`.
-/

public section

namespace Module

/-- Let `w` be a function on the indices of a basis. If, for every `j`, the projection of `P` to the
span of the basis vectors of degree `j` has dimension at most the number of indices of degree `j` in
`C`, then `P` has dimension at most `#C`. -/
theorem Basis.rank_le_card_of_rank_map_restrictProj_le {K V ι κ : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [DecidableEq κ] (b : Basis ι K V) {w : ι → κ}
    {P : Submodule K V} {C : Finset ι}
    (hP : ∀ j, Module.rank K (P.map (b.restrictProj fun i ↦ w i = j)) ≤
      (C.filter fun i ↦ w i = j).card) :
    Module.rank K P ≤ C.card := by
  have hzero (i : ι) (hi : w i ∉ C.image w) {x : V} (hx : x ∈ P) :
      b.restrictProj (fun k ↦ w k = w i) x = 0 := by
    have hC : (C.filter fun k ↦ w k = w i) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun k hk hki ↦ hi (Finset.mem_image.2 ⟨k, hk, hki⟩)
    have h0 := hP (w i)
    rw [hC, Finset.card_empty, Nat.cast_zero] at h0
    have hbot := Submodule.rank_eq_zero.1 (le_antisymm h0 zero_le)
    exact (Submodule.mem_bot K).1 (hbot ▸ Submodule.mem_map_of_mem hx)
  -- `P` is contained in the sum of its components in the degrees that occur in `C`.
  have hsup : P ≤ (C.image w).sup fun j ↦ P.map (b.restrictProj fun i ↦ w i = j) := by
    intro x hx
    have hsum : x = ∑ j ∈ C.image w, b.restrictProj (fun i ↦ w i = j) x := b.ext_elem fun i ↦ by
      simp only [map_sum, sum_apply, Basis.repr_restrictProj, Finset.sum_ite_eq]
      split_ifs with hi
      · rfl
      · have h0 := b.repr_restrictProj (fun k ↦ w k = w i) x i
        rw [hzero i hi hx, map_zero, zero_apply, ite_eq_left rfl] at h0
        exact h0.symm
    rw [hsum]
    exact sum_mem fun j hj ↦ (Finset.le_sup (f := fun j ↦
      P.map (b.restrictProj fun i ↦ w i = j)) hj) (Submodule.mem_map_of_mem hx)
  calc Module.rank K P
      ≤ Module.rank K
          ((C.image w).sup fun j ↦ P.map (b.restrictProj fun i ↦ w i = j) : Submodule K V) :=
        Submodule.rank_mono hsup
    _ ≤ ∑ j ∈ C.image w, Module.rank K (P.map (b.restrictProj fun i ↦ w i = j)) :=
        Finset.apply_sup_le_sum (f := fun Q : Submodule K V ↦ Module.rank K Q) (rank_bot K V)
          (fun {s t} ↦ Submodule.rank_add_le_rank_add_rank s t) _
    _ ≤ ∑ j ∈ C.image w, ((C.filter fun i ↦ w i = j).card : Cardinal) :=
        Finset.sum_le_sum fun j _ ↦ hP j
    _ = C.card := by rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image]

end Module
