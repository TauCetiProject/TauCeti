/-
Copyright (c) 2026 Fedor K. Popov and jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Words
public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic

/-! # Complete fields of ordered Heisenberg creation words

A letter `(i, h)` denotes the negative oscillator mode `h(-i-1)`. The Fock-layer
module supplies `stateWord` and its spanning theorem. Here `wordField` is the
right-nested normal product of the corresponding Hasse derivatives of boson fields.
The identity and recursive formulas require only a commutative ring and an
`R`-module `H`. The complete state-field equality uses a symmetric bilinear form
and the existing formal vertex algebra's unique-divisibility interface. It is an
equality of vertex operators, so it applies to every integer mode on every state.

## Attribution

Adapted from Fedor K. Popov's [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
in the [version maintained by jcguu95](https://github.com/jcguu95/Lean_VOA/tree/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1).
In `VOA/Maintained/Examples/Examples/HeisenbergNVertex.lean`, `genFieldN`,
`YwordN_nil`, `YwordN_cons` and `YN_monomial` give the complex finite-rank
normal-product construction. This module uses the existing canonical Fock carrier
and reconstruction APIs instead of importing that concrete polynomial model.

## References

* E. Frenkel, *Vertex algebras and algebraic curves*, Bourbaki seminar 875 (2000),
  [arXiv:math/0007054](https://arxiv.org/abs/math/0007054), §2.3, p. 875-06,
  equation (4): the complete field of a product of negative Heisenberg modes.
* Ibid., §2.4, pp. 875-07–875-08, Theorem 2.5 and equation (5): reconstruction
  and normal ordering recursively from right to left. The complex formulas use
  ordinary derivatives divided by factorials; this module uses Hasse derivatives
  and the hypotheses of the existing arbitrary-module formal vertex algebra.
-/

public section

noncomputable section

open scoped VertexOperator

namespace TauCeti.HeisenbergFockSpace

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Hasse derivative fields are normally ordered in the same order as the creation word. -/
def wordField (B : LinearMap.BilinForm R H) (xs : List (ℕ × H)) :
    VertexOperator R (HeisenbergFockSpace R H) :=
  VertexOperator.nthProductWord (bosonField B)
    (xs.map fun x ↦ (x.2, -(x.1 : ℤ) - 1))

/-- The empty normal-ordered word is the identity field. -/
@[simp] theorem wordField_nil (B : LinearMap.BilinForm R H) :
    wordField B [] = VertexOperator.idField := by
  simp only [wordField, List.map_nil, VertexOperator.nthProductWord_nil]

/-- The recursive complete normal-ordered field of a creation word. -/
@[simp] theorem wordField_cons (B : LinearMap.BilinForm R H) (x : ℕ × H) (xs : List (ℕ × H)) :
    wordField B (x :: xs) = VertexOperator.normalOrder
      (VertexOperator.hasseDeriv x.1 (bosonField B x.2)) (wordField B xs) := by
  simp only [wordField, List.map_cons, VertexOperator.nthProductWord_cons,
    VertexOperator.nthProduct_neg_natCast_sub_one]

/-- Every ordered creation word has its complete normal-ordered state field. -/
@[simp] theorem formalVertexAxioms_field_stateWord [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (xs : List (ℕ × H)) :
    (formalVertexAxioms B hB).field (stateWord xs) = wordField B xs := by
  induction xs with
  | nil =>
    rw [stateWord_nil, wordField_nil, ← formalVertexAxioms_vacuum B hB,
      FormalVertexAxioms.field_vacuum]
  | cons x xs ih =>
    rw [← modeOperator_neg_natCast_sub_one_stateWord B x xs, wordField_cons,
      formalVertexAxioms_field_modeOperator_apply,
      VertexOperator.nthProduct_neg_natCast_sub_one, ih]

end TauCeti.HeisenbergFockSpace
