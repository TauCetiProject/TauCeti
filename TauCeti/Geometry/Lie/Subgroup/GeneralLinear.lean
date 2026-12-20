/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Geometry.Lie.Exponential.Matrix.Basic
import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Matrix

/-!
# The linear Lie algebra of a matrix subgroup

For a subgroup `G` of `GL(n, ℝ)`, `Subgroup.linearLieAlgebra G` is the set of matrices whose
whole exponential line stays in `G`. For closed `G` the coordinate equivalence
`TauCeti.Lie.unitsLieAlgebraLieEquiv` identifies this set with the abstract subgroup Lie algebra.
The identification shows that the set is closed under addition and matrix commutators.

Inverse-transpose stability of `G` implies transpose stability of its linear Lie algebra, without
a closedness hypothesis. For closed `G` the same holds for the bundled Lie subalgebra
`Subgroup.linearLieSubalgebra G`, and then `X ↦ -Xᵀ` is a reductive Cartan involution of it
(`LieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose`): the Lie algebra of a closed
subgroup of `GL(n, ℝ)` stable under transposition is reductive
(`Subgroup.hasCentralRadical_linearLieSubalgebra`).
-/

public section

open scoped Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Subgroup

variable {G : Subgroup (Matrix.GeneralLinearGroup n ℝ)} {X : Matrix n n ℝ}

/-- Inverse-transpose stability of a matrix subgroup implies transpose stability of its linear
Lie algebra. This implication needs no closedness assumption. -/
theorem transpose_mem_linearLieAlgebra
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G)
    (hX : X ∈ G.linearLieAlgebra) : Xᵀ ∈ G.linearLieAlgebra := by
  rw [mem_linearLieAlgebra_iff] at hX ⊢
  intro t
  have h := hG _ (hX (-t))
  rw [Matrix.inverseTranspose_expUnit, Matrix.transpose_smul] at h
  simpa only [neg_smul, neg_neg] using h

/-- The Lie algebra of a closed subgroup of `GL(n, ℝ)` stable under inverse transpose is stable
under transpose. -/
theorem transpose_mem_linearLieSubalgebra
    (hGc : IsClosed (G : Set (Matrix.GeneralLinearGroup n ℝ)))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G)
    (hX : X ∈ G.linearLieSubalgebra) : Xᵀ ∈ G.linearLieSubalgebra :=
  (mem_linearLieSubalgebra_iff hGc).2 <|
    transpose_mem_linearLieAlgebra hG ((mem_linearLieSubalgebra_iff hGc).1 hX)

/-- **The Lie algebra of a closed subgroup of `GL(n, ℝ)` stable under transposition is
reductive**: its radical is its centre. -/
theorem hasCentralRadical_linearLieSubalgebra
    (hGc : IsClosed (G : Set (Matrix.GeneralLinearGroup n ℝ)))
    (hG : ∀ g ∈ G, Matrix.GeneralLinearGroup.inverseTranspose g ∈ G) :
    LieAlgebra.HasCentralRadical ℝ G.linearLieSubalgebra :=
  (G.linearLieSubalgebra.isReductiveCartanInvolution_restrictNegConjTranspose fun _ hX ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      transpose_mem_linearLieSubalgebra hGc hG hX).hasCentralRadical

end Subgroup
