/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.RotationMap.Basic

/-!
# Adding a half-loop at every vertex

For a rotation map `R : V × P → V × P`, the rotation map `TauCeti.addHalfLoops R` has one more port
`none` at every vertex, which it fixes: the port `none` is a half-loop, and the ports `some i`
follow `R`. It is involutive exactly when `R` is, and its adjacency counts are those of `R` plus the
identity matrix (`TauCeti.adjCount_addHalfLoops`). If `R` has degree `d`, the normalized adjacency
matrix of `addHalfLoops R` is the average of `d` copies of `normAdj R` and one copy of the identity
(`TauCeti.normAdj_addHalfLoops`). So at every step the walk on `addHalfLoops R` stays put with
probability at least `1/(d + 1)`, and for an involutive `R` the normalized adjacency matrix no
longer has the eigenvalue `-1` of a bipartite graph.

## References

* O. Reingold, S. Vadhan and A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*, Annals of Mathematics 155 (2002), §2.1.
  [arXiv:math/0406038](https://arxiv.org/abs/math/0406038)
-/

public section

open Finset

namespace TauCeti

variable {V P : Type*}

/-- The rotation map `R` with a half-loop added at each vertex: the new port `none` is fixed, and
the ports `some i` follow `R`. -/
def addHalfLoops (R : V × P → V × P) : V × Option P → V × Option P
  | (v, none) => (v, none)
  | (v, some i) => ((R (v, i)).1, some (R (v, i)).2)

/-- The new port `none` of `addHalfLoops R` is a half-loop. -/
@[simp] theorem addHalfLoops_apply_none (R : V × P → V × P) (v : V) :
    addHalfLoops R (v, none) = (v, none) := (rfl)

/-- The old ports of `addHalfLoops R` follow `R`. -/
@[simp] theorem addHalfLoops_apply_some (R : V × P → V × P) (v : V) (i : P) :
    addHalfLoops R (v, some i) = ((R (v, i)).1, some (R (v, i)).2) := (rfl)

/-- Adding half-loops preserves and reflects involutivity. -/
@[simp] theorem addHalfLoops_involutive_iff {R : V × P → V × P} :
    Function.Involutive (addHalfLoops R) ↔ Function.Involutive R := by
  refine ⟨fun h ⟨v, i⟩ ↦ ?_, fun h ↦ ?_⟩
  · simpa [Prod.ext_iff] using h (v, some i)
  · rintro ⟨v, _ | i⟩
    · simp
    · simp [h (v, i)]

/-- Adding a half-loop at each vertex adds the identity matrix to the adjacency counts. -/
@[simp] theorem adjCount_addHalfLoops [DecidableEq V] [Fintype P] (R : V × P → V × P) :
    adjCount (addHalfLoops R) = adjCount R + 1 := by
  ext v w
  simp only [adjCount_apply, Matrix.add_apply, Matrix.one_apply, card_filter,
    Fintype.sum_option, addHalfLoops_apply_none, addHalfLoops_apply_some]
  exact add_comm _ _

/-- With a half-loop at each vertex, the normalized adjacency matrix is the average of `d` copies
of `normAdj R` and one copy of the identity, where `d` is the number of ports of `R`. This also
holds without ports, when `normAdj R` is zero. -/
theorem normAdj_addHalfLoops [DecidableEq V] [Fintype P] (R : V × P → V × P) :
    normAdj (addHalfLoops R) =
      ((Fintype.card P : ℝ) + 1)⁻¹ • ((Fintype.card P : ℝ) • normAdj R + 1) := by
  ext v w
  simp only [normAdj_apply, adjCount_addHalfLoops, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Fintype.card_option, Nat.cast_add, Nat.cast_one, Nat.cast_ite, Nat.cast_zero,
    smul_eq_mul]
  rcases isEmpty_or_nonempty P with hP | hP
  · simp
  · have : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp

end TauCeti
