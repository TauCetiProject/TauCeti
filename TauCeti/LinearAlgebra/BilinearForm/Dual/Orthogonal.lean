/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Orthogonal complements from dual bases

Let `B` be a nondegenerate bilinear form on a finite-dimensional vector space `V`, let `c` be a
basis of `V` indexed by `ι ⊕ κ`, and let `b = B.flip.dualBasis hB.flip c` be the basis with
`B (c i) (b j) = if i = j then 1 else 0`. Then the `B`-orthogonal complement
`W^⊥ = {y | ∀ w ∈ W, B w y = 0}` (`Submodule.orthogonalBilin`) of the span `W` of the `ι`-vectors
of `c` is the span of the `κ`-vectors of `b`. So a basis of `V` extending a basis of `W` gives,
through its dual basis, a basis of `W^⊥`.

No symmetry of `B` is assumed: `W^⊥` uses the chirality of `Submodule.orthogonalBilin`, with `W`
in the first argument of `B`.

## Main results

* `LinearMap.BilinForm.span_range_flip_dualBasis_inr`: the `κ`-vectors of the `B.flip`-dual basis
  of `c` span the orthogonal complement of the span of the `ι`-vectors of `c`.
-/

public section

open Module

namespace LinearMap.BilinForm

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- For a basis `c` of `V` indexed by `ι ⊕ κ`, the `κ`-vectors of the basis `b` with
`B (c i) (b j) = if i = j then 1 else 0` span the orthogonal complement
`{y | ∀ w ∈ W, B w y = 0}` of the span `W` of the `ι`-vectors of `c`. -/
theorem span_range_flip_dualBasis_inr [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ]
    (hB : B.Nondegenerate) (c : Basis (ι ⊕ κ) K V) :
    Submodule.span K (Set.range (B.flip.dualBasis hB.flip c ∘ Sum.inr)) =
      (Submodule.span K (Set.range (c ∘ Sum.inl))).orthogonalBilin B := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  set b := B.flip.dualBasis hB.flip c
  have hcb (j j' : ι ⊕ κ) : B (c j) (b j') = if j = j' then 1 else 0 := by
    simpa [b] using apply_dualBasis_left (B := B.flip) hB.flip c j' j
  refine le_antisymm (Submodule.span_le.2 ?_) fun y hy ↦ ?_
  · rintro _ ⟨k, rfl⟩
    simp [hcb]
  · rw [← b.sum_repr y, Fintype.sum_sum_type]
    have h0 (i : ι) : b.repr y (.inl i) = 0 := by
      simpa [b, dualBasis_repr_apply] using hy (c (.inl i)) (Submodule.subset_span ⟨i, rfl⟩)
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end LinearMap.BilinForm
