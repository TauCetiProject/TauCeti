/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Diagonal and mixed terms of a finite squared norm

Split the squared norm of a finite sum into the individual energies and the real parts
of the inner products over ordered pairs of distinct indices.
-/

public section

open Finset

namespace TauCeti

/-- The diagonal and mixed contributions to the squared norm of a finite sum. -/
theorem norm_sum_sq_eq_sum_norm_sq_add_sum_offDiag {ι 𝕜 E : Type*}
    [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (∑ i ∈ s, ‖v i‖ ^ 2) +
      ∑ p ∈ s.offDiag, RCLike.re (inner 𝕜 (v p.1) (v p.2)) := by
  classical
  calc
    _ = ∑ p ∈ s ×ˢ s, RCLike.re (inner 𝕜 (v p.1) (v p.2)) := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_product]
      simp only [sum_inner, inner_sum, map_sum]
      exact sum_comm
    _ = _ := by
      rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag s)]
      simp [Finset.diag]

end TauCeti
