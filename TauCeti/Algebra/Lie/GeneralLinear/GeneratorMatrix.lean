/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CornerEnveloping
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

/-!
# The matrix of generators of the enveloping algebra of `gl n`

The matrix units `Eᵢⱼ` of `gl n` give a square matrix `𝔼` over the universal enveloping algebra
`U(gl n)`, whose `(i, j)` entry is the canonical generator `ι(Eᵢⱼ)`. Central elements of `U(gl n)`
are built from `𝔼` by noncommutative matrix constructions, such as traces of its powers and column
determinants of its shifts. This file defines `𝔼` and records the facts shared by these
constructions: the entries of `𝔼` detect centrality, and a corner embedding `gl m → gl n` carries
the matrix of `gl m` to a submatrix of the matrix of `gl n`.

## Main definitions

* `TauCeti.glGeneratorMatrix`: the matrix `𝔼` of matrix-unit generators of `U(gl n)`.

## Main results

* `TauCeti.mem_center_iff_forall_commute_glGeneratorMatrix`: an element of `U(gl n)` is central
  exactly when it commutes with the matrix-unit generators.
* `Function.Embedding.map_glEmbedding_glGeneratorMatrix`: the enveloping-algebra map of a corner
  embedding sends the generator matrix to a submatrix of the generator matrix.
-/

public section

open Finset Matrix UniversalEnvelopingAlgebra

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K : Type*) [CommRing K]

section Center

variable (n : Type*) [Fintype n] [DecidableEq n]

local notation "Ugl" => UniversalEnvelopingAlgebra K (Matrix n n K)

/-- The matrix `𝔼` of matrix-unit generators of `U(gl n)`: its `(i, j)` entry is the canonical
generator `ι(Eᵢⱼ)` of the matrix unit `Eᵢⱼ`. -/
noncomputable def glGeneratorMatrix : Matrix n n Ugl :=
  Matrix.of fun i j => ι K (single i j (1 : K))

@[simp]
theorem glGeneratorMatrix_apply (i j : n) :
    glGeneratorMatrix K n i j = ι K (single i j (1 : K)) :=
  (rfl)

/-- An element of `U(gl n)` is central exactly when it commutes with every matrix-unit generator. -/
theorem mem_center_iff_forall_commute_glGeneratorMatrix {u : Ugl} :
    u ∈ Subalgebra.center K Ugl ↔ ∀ a b, Commute (glGeneratorMatrix K n a b) u := by
  refine ⟨fun hu a b ↦ Subalgebra.mem_center_iff.mp hu _, fun h ↦ ?_⟩
  refine (UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι K (Matrix n n K)).mpr fun X ↦ ?_
  rw [← lie_skew, neg_eq_zero, matrix_eq_sum_single X]
  simp only [map_sum, sum_lie]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
  rw [← mul_one (X a b), ← smul_eq_mul, ← smul_single, map_smul, smul_lie,
    ← glGeneratorMatrix_apply, (h a b).lie_eq, smul_zero]

end Center

section Embedding

variable {K}
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The enveloping-algebra map of a corner embedding sends the generator matrix of `gl m` to the
submatrix of the generator matrix of `gl n` on the range of the embedding. -/
theorem _root_.Function.Embedding.map_glEmbedding_glGeneratorMatrix (f : m ↪ n) :
    (glGeneratorMatrix K m).map (UniversalEnvelopingAlgebra.map K (glEmbedding K f)) =
      (glGeneratorMatrix K n).submatrix f f := by
  ext a b
  simp only [map_apply, glGeneratorMatrix_apply, submatrix_apply,
    UniversalEnvelopingAlgebra.map_ι, glEmbedding_single]

end Embedding

end TauCeti
