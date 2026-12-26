/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Membership in horns

Criteria for a simplex of `Δ[n]`, given by an operator `⦋m⦌ ⟶ ⦋n⦌`, to lie in a horn `Λ[n, i]`.

* `SSet.horn.objEquiv_symm_mem_of_ne_last`: for `i ≠ n`, the horn `Λ[n, i]` contains the simplices
  of `Δ[n]` whose last vertex is not `n`, that is the simplices of the face opposite to `n`.
-/

public section

open CategoryTheory Opposite Simplicial

universe u

namespace SSet

/-- For `i ≠ n`, a simplex of `Δ[n]` whose last vertex is not `n` lies in the horn `Λ[n, i]`. -/
lemma horn.objEquiv_symm_mem_of_ne_last {m n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n)
    (f : ⦋m⦌ ⟶ ⦋n⦌) (hf : f.toOrderHom (Fin.last m) ≠ Fin.last n) :
    stdSimplex.objEquiv.symm f ∈ (horn.{u} n i).obj (op ⦋m⦌) := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨Fin.last n, hi.symm, fun ⟨k, hk⟩ ↦ hf (le_antisymm (Fin.le_last _) ?_)⟩
  exact hk.symm.le.trans (f.toOrderHom.monotone (Fin.le_last k))

end SSet
