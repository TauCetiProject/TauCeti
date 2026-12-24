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

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.1.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open Finset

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

end TauCeti
