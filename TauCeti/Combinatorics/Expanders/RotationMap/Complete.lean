/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.SimpleGraph

/-!
# Rotation maps of complete graphs

The complete graph on the vertices `Fin (n + 1)` is `n`-regular. `TauCeti.completeRotation n`
labels its edges by the ports `Fin n`: the `i`-th edge at `v` leads to `v + i + 1`, where it is
the `(n - 1 - i)`-th edge (vertices taken modulo `n + 1`). This rotation map is involutive
(`TauCeti.completeRotation_involutive`), its adjacency counts are the adjacency matrix of the
complete graph (`TauCeti.adjCount_completeRotation`), and so its spectral parameter is `1/n`
(`TauCeti.secondEigenvalue_completeRotation`).

The complete graph with a half-loop at each vertex of a finite type `V` has degree `card V`: the
rotation map `Prod.swap` on `V × V` sends the `i`-th edge at `v` to `i`, where it is the `v`-th
edge, and the edge `v` at `v` is a half-loop. It is involutive (`Prod.swap_swap`), there is exactly
one port from any vertex to any vertex (`TauCeti.adjCount_prod_swap`), so its normalized adjacency
matrix is the averaging matrix (`TauCeti.normAdj_prod_swap`), which kills every vector of coordinate
sum zero, and its spectral parameter is `0` (`TauCeti.secondEigenvalue_prod_swap`).

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.1.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

/-- The rotation map of the complete graph on `Fin (n + 1)`, with ports `Fin n`: the `i`-th edge
at `v` leads to `v + (i + 1)`, and arrives there as the edge `Fin.rev i = n - 1 - i`. -/
def completeRotation (n : ℕ) : Fin (n + 1) × Fin n → Fin (n + 1) × Fin n :=
  fun x ↦ (x.1 + x.2.succ, x.2.rev)

/-- The `i`-th edge at `v` of the complete graph leads to `v + (i + 1)`, where it is the edge
`Fin.rev i`. -/
@[simp] theorem completeRotation_apply (n : ℕ) (v : Fin (n + 1)) (i : Fin n) :
    completeRotation n (v, i) = (v + i.succ, i.rev) := (rfl)

/-- The labelling of the complete graph is a rotation map: following the edge `Fin.rev i` back
from `v + (i + 1)` returns to `v` along the edge `i`. -/
theorem completeRotation_involutive (n : ℕ) : Function.Involutive (completeRotation n) := by
  rintro ⟨v, i⟩
  have h : i.succ + i.rev.succ = 0 := by
    ext
    rw [Fin.val_add, Fin.val_succ, Fin.val_succ, Fin.val_rev, Fin.val_zero,
      show i + 1 + (n - (i + 1) + 1) = n + 1 by omega, Nat.mod_self]
  rw [completeRotation_apply, completeRotation_apply, add_assoc, h, add_zero, Fin.rev_rev]

/-- The adjacency counts of `completeRotation n` are the adjacency matrix of the complete graph:
there is exactly one port from `v` to each `w ≠ v`, and none from `v` to itself. -/
@[simp] theorem adjCount_completeRotation (n : ℕ) :
    adjCount (completeRotation n) = (⊤ : SimpleGraph (Fin (n + 1))).adjMatrix ℕ := by
  ext v w
  simp only [adjCount_apply, completeRotation_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.top_adj]
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨(w - v).pred (sub_ne_zero.2 (Ne.symm h)), ?_⟩
    ext i
    rw [mem_filter, mem_singleton, and_iff_right (mem_univ i), ← Fin.succ_inj (a := i),
      Fin.succ_pred, eq_sub_iff_add_eq']
  · rw [not_ne_iff] at h
    subst h
    simp

/-- The spectral parameter of the complete graph on `n + 1` vertices is `1/n`. For `n = 0` both
sides are `0`. -/
@[simp] theorem secondEigenvalue_completeRotation (n : ℕ) :
    secondEigenvalue (completeRotation n) = (n : ℝ)⁻¹ := by
  rcases n with _ | n
  · simp
  · rw [secondEigenvalue_eq_inv_of_adjCount_eq_adjMatrix_top (adjCount_completeRotation _)]
    simp

section Swap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In the complete graph with a half-loop at each vertex, given by the rotation map `Prod.swap`,
exactly one port leads from any vertex to any vertex: the `w`-th port. -/
@[simp] theorem adjCount_prod_swap :
    adjCount (Prod.swap : V × V → V × V) = Matrix.of fun _ _ ↦ 1 := by
  ext v w
  simp [filter_eq']

/-- The normalized adjacency matrix of the complete graph with a half-loop at each vertex is the
averaging matrix, every entry of which is `1 / Fintype.card V`. -/
@[simp] theorem normAdj_prod_swap :
    normAdj (Prod.swap : V × V → V × V) = Matrix.of fun _ _ ↦ (Fintype.card V : ℝ)⁻¹ := by
  ext v w
  rw [normAdj_apply, adjCount_prod_swap]
  simp

/-- The spectral parameter of the complete graph with a half-loop at each vertex is `0`: its
normalized adjacency matrix sends every vector of coordinate sum zero to zero. -/
@[simp] theorem secondEigenvalue_prod_swap : secondEigenvalue (Prod.swap : V × V → V × V) = 0 := by
  refine le_antisymm ((secondEigenvalue_le_iff _).2 fun x hx _ ↦ ?_) (secondEigenvalue_nonneg _)
  have h : normAdj (Prod.swap : V × V → V × V) *ᵥ x = 0 := by
    funext v
    rw [normAdj_prod_swap]
    simp [Matrix.mulVec, dotProduct, ← mul_sum, hx]
  rw [h, dotProduct_zero, abs_zero]

end Swap

end TauCeti
