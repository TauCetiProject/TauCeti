/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Unitary.GroupOf
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Geometry.Lie.Subgroup.Units.Inclusion
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Lie algebra of the unitary group of a form

Let `J` be a complex `n × n` matrix and `U(J) = Matrix.unitaryGroupOf J` the group of the
`g ∈ GL n ℂ` with `gᴴ * J * g = J`. Its Lie algebra in matrix coordinates,
`Subgroup.linearLieSubalgebra`, is the set of the matrices `X` with `exp (t • X) ∈ U(J)` for all
real `t`. This file shows that it is the unitary Lie algebra `𝔲(J) = Matrix.unitaryLieAlgebraOf J`
of the matrices with `Xᴴ * J = -(J * X)`: this equation says that `J` intertwines `exp (t • Xᴴ)` and
`exp (-t • X)` for all `t`. The membership criterion `Matrix.mem_linearLieAlgebra_unitaryGroupOf_iff`
holds for real `J` too, where `U(J)` is the orthogonal group of the form.

For every Lie group structure on `U(J)` with its subspace topology, for instance the closed-subgroup
structure `TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed` of `Matrix.isClosed_unitaryGroupOf`,
`Subgroup.linearLieEquiv` then identifies `𝔲(J)` with the Lie algebra of left-invariant derivations
of `U(J)`, compatibly with the exponentials.

Matrices carry the `ℓ²` operator norm (the scope `Matrix.Norms.L2Operator`, with
`Matrix.l2OpNormedAlgebraReal`), whose topology is the topology of the entries.

## Main definitions

* `TauCeti.Lie.unitaryLieAlgebraOfEquiv I J`: the Lie equivalence from `𝔲(J)` to the Lie algebra
  of `U(J)`.

## Main results

* `Matrix.mem_linearLieAlgebra_unitaryGroupOf_iff`: for a real or complex `J`, the exponential line
  through `X` lies in `U(J)` exactly when `Xᴴ * J = -(J * X)`.
* `Matrix.linearLieSubalgebra_unitaryGroupOf`: the Lie algebra of `U(J)` in matrix coordinates is
  `𝔲(J)`.
* `TauCeti.Lie.lieExp_unitaryLieAlgebraOfEquiv`: the exponential of `U(J)` at the derivation of
  `Y ∈ 𝔲(J)` is `TauCeti.expU Y`.

## References

* The Lie algebra of a subgroup of the units of a normed algebra in algebra coordinates, and its
  identification with the left-invariant derivations, are those of
  `TauCeti.Geometry.Lie.Subgroup.Units.Inclusion`.
-/

public section

open Matrix TauCeti
open scoped ContDiff Manifold Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
  ContMDiffMul.boundarylessManifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix

/-- **The Lie algebra of the unitary group of a form**, real or complex: the exponential line
`t ↦ exp (t • X)` lies in `U(J)` exactly when `Xᴴ * J = -(J * X)`. -/
theorem mem_linearLieAlgebra_unitaryGroupOf_iff {𝕜 : Type*} [RCLike 𝕜] {J X : Matrix n n 𝕜} :
    X ∈ (unitaryGroupOf J).linearLieAlgebra ↔ Xᴴ * J = -(J * X) := by
  rw [Subgroup.mem_linearLieAlgebra_iff, ← Matrix.mul_neg,
    mul_eq_mul_iff_forall_exp_smul_mul_eq_mul_exp_smul (𝕜 := ℝ)]
  refine forall_congr' fun t ↦ ?_
  -- `(exp (t X))ᴴ * J * exp (t X) = J` says that `exp (t Xᴴ) * J = J * exp (-t X)`.
  have hX : NormedSpace.exp (t • Xᴴ) = (NormedSpace.exp (t • X))ᴴ := by
    rw [← exp_conjTranspose, conjTranspose_smul, star_trivial]
  rw [mem_unitaryGroupOf_iff, expUnit_coe, star_eq_conjTranspose, hX, smul_neg]
  constructor
  · intro h
    nth_rw 2 [← h]
    rw [Matrix.mul_assoc, exp_mul_exp_neg, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]

/-- **The Lie algebra of the unitary group of a form is `𝔲(J)`.** In matrix coordinates, the
exponential line `t ↦ exp (t • X)` lies in `U(J)` exactly when `Xᴴ * J = -(J * X)`. -/
@[simp]
theorem linearLieSubalgebra_unitaryGroupOf (J : Matrix n n ℂ) :
    (unitaryGroupOf J).linearLieSubalgebra = unitaryLieAlgebraOf J := by
  ext X
  rw [Subgroup.mem_linearLieSubalgebra_iff, mem_linearLieAlgebra_unitaryGroupOf_iff,
    mem_unitaryLieAlgebraOf_iff]

end Matrix

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {J : Matrix n n ℂ}
  [ChartedSpace H (unitaryGroupOf J)] [LieGroup I ∞ (unitaryGroupOf J)]

variable (J) in
/-- **The Lie algebra of `U(J)` is `𝔲(J)`**, for every Lie group structure on `U(J)` with its
subspace topology: `Y ∈ 𝔲(J)` corresponds to the left-invariant derivation of `U(J)` whose
exponential is `TauCeti.expU Y` (`TauCeti.Lie.lieExp_unitaryLieAlgebraOfEquiv`). It is
`Subgroup.linearLieEquiv` read through `Matrix.linearLieSubalgebra_unitaryGroupOf`. -/
noncomputable def unitaryLieAlgebraOfEquiv :
    unitaryLieAlgebraOf J ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I (unitaryGroupOf J) :=
  (LieEquiv.ofEq _ _ (congrArg _ (linearLieSubalgebra_unitaryGroupOf J).symm)).trans
    ((unitaryGroupOf J).linearLieEquiv I).symm

/-- The differential of the inclusion `U(J) → GL n ℂ`, read in matrix coordinates, sends the
derivation of `Y ∈ 𝔲(J)` to `Y`. -/
@[simp]
theorem lieInclusion_unitaryLieAlgebraOfEquiv (Y : unitaryLieAlgebraOf J) :
    (unitaryGroupOf J).lieInclusion I (unitaryLieAlgebraOfEquiv I J Y) = Y := by
  rw [unitaryLieAlgebraOfEquiv, LieEquiv.trans_apply, Subgroup.lieInclusion_linearLieEquiv_symm,
    LieEquiv.ofEq_apply]

/-- The inverse of `TauCeti.Lie.unitaryLieAlgebraOfEquiv` is the differential of the inclusion
`U(J) → GL n ℂ`, read in matrix coordinates. -/
@[simp]
theorem coe_unitaryLieAlgebraOfEquiv_symm_apply
    (X : LeftInvariantDerivation I (unitaryGroupOf J)) :
    ((unitaryLieAlgebraOfEquiv I J).symm X : Matrix n n ℂ) =
      (unitaryGroupOf J).lieInclusion I X := by
  rw [← lieInclusion_unitaryLieAlgebraOfEquiv I, LieEquiv.apply_symm_apply]

/-- The exponential of `U(J)` at the derivation of `Y ∈ 𝔲(J)` is the exponential `TauCeti.expU Y`
of the matrix `Y`. -/
@[simp]
theorem lieExp_unitaryLieAlgebraOfEquiv (Y : unitaryLieAlgebraOf J) :
    lieExp (unitaryLieAlgebraOfEquiv I J Y) = expU Y :=
  Subtype.ext <| Units.ext <| by
    rw [Subgroup.coe_lieExp, lieInclusion_unitaryLieAlgebraOfEquiv, coe_expU]

end TauCeti.Lie
