/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Unitary
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Topology.Algebra.Star.Unitary
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Topology.Algebra.Star.RealModule
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The unitary group as an embedded Lie subgroup, and its Lie algebra

For a finite-dimensional real normed star algebra `R`, the unitary elements of `Rˣ` form a closed
subgroup `unitarySubgroup Rˣ` of the Lie group `Rˣ`.  This file computes the Lie algebra that
`TauCeti.Lie.lieSubalgebraOfSubgroup` assigns to it: in the canonical algebra coordinates of
`TauCeti.Lie.unitsLieAlgebraLieEquiv` it is `skewAdjoint R`, the elements with `star x = -x`.  The
same closedness makes the unitary group an embedded Lie subgroup of `Rˣ` by the closed-subgroup
theorem, so it is a Lie group in its own right; that is recorded here too.

Two inputs meet here: the characterization of the exponential lines that stay unitary,
`TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint`, and the algebra-coordinate form of the
Lie algebra of a subgroup of units,
`TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff`.

Specialized to `R = Matrix n n 𝕜` with `𝕜 = ℝ` or `ℂ` this is the classical statement that the
Lie algebra of the unitary matrix group is the skew-Hermitian matrices, `Aᴴ = -A`: over `ℂ` the
unitary Lie algebra `𝔲 n`, and over `ℝ`, where the conjugate transpose is the transpose, the
orthogonal Lie algebra `LieAlgebra.Orthogonal.so n ℝ`.  The subgroup appearing there,
`unitarySubgroup (Matrix n n 𝕜)ˣ`, is the preimage of Mathlib's `Matrix.unitaryGroup n 𝕜`, which
is `unitary (Matrix n n 𝕜)`, under the coercion `Units.val`; that is Mathlib's
`Units.unitary_eq`.  Unlike the symplectic and special orthogonal computations, which are
matrix-level from the start, nothing here is special to matrices, so the general algebra is the
natural altitude and the matrix groups are read off from it.

Over `ℝ` this meets `TauCeti/Geometry/Lie/Subgroup/SpecialOrthogonal.lean` without overlapping
it: that file computes the Lie algebra of the *special* orthogonal carrier cut out by a quadratic
form, this one the Lie algebra of the full orthogonal group `unitarySubgroup (Matrix n n ℝ)ˣ`.
The two subgroups differ, and their Lie algebras agree because the special orthogonal group is
open in the orthogonal one, so the two have the same exponential lines through `1`.

The *special* unitary group needs `det (exp A) = exp (Matrix.trace A)` to cut it out of the
unitary group, and is not treated here.

## Main results

* `TauCeti.Lie.matrixUnitaryEmbeddedLieSubgroupData`: the native matrix unitary subgroup data.
* `TauCeti.Lie.matrixUnitaryChartedSpace`, `TauCeti.Lie.matrixUnitaryLieGroup`: its native
  closed-subgroup charts and real Lie-group structure for arbitrary finite matrix indices.
* `TauCeti.Lie.matrixUnitaryCompactSpace`: the unitary matrix group is compact, for the topology of
  its Lie-group structure.

* `TauCeti.Lie.forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint`: in algebra coordinates, the
  abstract exponential line of `x` stays unitary exactly when `x` is skew-adjoint.
* `Subgroup.mem_linearLieAlgebra_inf_unitarySubgroup_iff`: for any subgroup `G` of the units of a
  complete normed real star algebra, the Lie algebra of the unitary elements of `G` consists of the
  skew-adjoint elements of the Lie algebra of `G`.
* `Subgroup.sub_star_mem_linearLieAlgebra_inf_unitarySubgroup`: if `x` and `star x` lie in the Lie
  algebra of `G`, then `x - star x` lies in the Lie algebra of the unitary elements of `G`.
* `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint`:
  **the Lie algebra of the unitary group is the skew-adjoint elements.**
* `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg`:
  the matrix form, with the skew-adjointness spelled out as `Aᴴ = -A`.
* `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so`: over `ℝ` the
  unitary matrix group is the orthogonal group, and its Lie algebra is Mathlib's `so`.
* `TauCeti.Lie.isEmbeddedLieSubgroup_unitarySubgroup`: the unitary group is an embedded Lie
  subgroup of the units, so a Lie group in its own right.
-/

public section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

/-- The Lie algebra of the group of unitary elements of a subgroup `G` of `Rˣ` consists of the
elements `x` of the Lie algebra of `G` with `star x = -x`. The subgroup need not be closed. -/
theorem Subgroup.mem_linearLieAlgebra_inf_unitarySubgroup_iff {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [ContinuousStar R] {G : Subgroup Rˣ}
    {x : R} :
    x ∈ (G ⊓ unitarySubgroup Rˣ).linearLieAlgebra ↔ x ∈ G.linearLieAlgebra ∧ star x = -x := by
  simp only [mem_linearLieAlgebra_iff, mem_inf, forall_and]
  rw [← skewAdjoint.mem_iff, ← TauCeti.forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  simp only [mem_unitarySubgroup_iff, Units.unitary_eq, Submonoid.mem_comap, Units.coeHom_apply,
    TauCeti.expUnit_coe]

/-- If `x` and `star x` lie in the Lie algebra of a subgroup `G` of `Rˣ`, then `x - star x` lies in
the Lie algebra of the group of unitary elements of `G`. -/
theorem Subgroup.sub_star_mem_linearLieAlgebra_inf_unitarySubgroup {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [StarRing R] [ContinuousStar R] {G : Subgroup Rˣ}
    {x : R} (hx : x ∈ G.linearLieAlgebra) (hx' : star x ∈ G.linearLieAlgebra) :
    x - star x ∈ (G ⊓ unitarySubgroup Rˣ).linearLieAlgebra := by
  have : CompleteSpace R := FiniteDimensional.completeSpace ℝ R
  refine mem_linearLieAlgebra_inf_unitarySubgroup_iff.2 ⟨?_, by rw [star_sub, star_star, neg_sub]⟩
  rw [sub_eq_add_neg]
  exact add_mem_linearLieAlgebra hx (neg_mem_linearLieAlgebra hx')

namespace TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R] [StarRing R]
  [ContinuousStar R]

/-- In the canonical algebra coordinates of the Lie algebra of `Rˣ`, an element generates a
one-parameter subgroup of unitaries exactly when it is skew-adjoint. -/
-- Normalize the whole exponential-line predicate before subgroup membership expands.
@[simp↓]
theorem forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint (x : R) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv (R := R)).symm (t • x)) ∈
        unitarySubgroup Rˣ) ↔ x ∈ skewAdjoint R := by
  -- A continuous additive involution is real-linear, so `star` is automatically `ℝ`-semilinear.
  have : StarModule ℝ R := ContinuousStar.starModule_real
  rw [forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff,
    ← forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  simp only [mem_unitarySubgroup_iff, Units.unitary_eq, Submonoid.mem_comap,
    Units.coeHom_apply, TauCeti.expUnit_coe]

/-- **The Lie algebra of the unitary group is the skew-adjoint elements.**  An element of a
finite-dimensional real normed star algebra belongs to the Lie algebra of the closed subgroup of
unitary units exactly when `star x = -x`. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint (x : R) :
    (unitsLieAlgebraLieEquiv (R := R)).symm x ∈
        lieSubalgebraOfSubgroup (unitarySubgroup Rˣ) ↔ x ∈ skewAdjoint R :=
  -- Membership in the Lie algebra is the exponential line of `x` staying unitary, which is the
  -- previous theorem once the line is read in algebra coordinates.
  (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff x).trans
    ((forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff _ x).symm.trans
      (forall_lieExp_mem_unitarySubgroup_iff_mem_skewAdjoint x))

/-- **The unitary group is an embedded Lie subgroup of the units.**  Being a closed subgroup of
the Lie group `Rˣ`, it is a Lie group for its subspace topology.  Specialized to
`R = Matrix n n 𝕜` this is the unitary matrix group, and over `ℝ` the orthogonal matrix group. -/
theorem isEmbeddedLieSubgroup_unitarySubgroup :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, R)) (unitarySubgroup Rˣ) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_unitarySubgroup_units R)

end Algebra

section Matrix

-- Select the matrix topology underlying the operator norm used for the general linear Lie group,
-- together with continuity of the conjugate transpose for it.
-- Use the normed scalar instance's seminormed parent consistently in native matrix models.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The Lie algebra of the unitary matrix group is the skew-Hermitian matrices.**  Over `ℂ`
this is `𝔲 n`; over `ℝ`, where the conjugate transpose is the transpose, it is the orthogonal Lie
algebra. -/
-- Normalize membership before the Lie equivalence simplifies to its linear equivalence.
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg
    (A : Matrix n n 𝕜) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm A ∈
        lieSubalgebraOfSubgroup (unitarySubgroup (Matrix n n 𝕜)ˣ) ↔ Aᴴ = -A := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint,
    skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]

/-- The real unitary matrix Lie algebra is Mathlib's orthogonal Lie algebra: over `ℝ` the
conjugate transpose is the transpose, so skew-Hermitian is skew-symmetric. -/
theorem unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_so (A : Matrix n n ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix n n ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (unitarySubgroup (Matrix n n ℝ)ˣ) ↔
      A ∈ LieAlgebra.Orthogonal.so n ℝ :=
  (unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_skewAdjoint A).trans
    (Matrix.mem_so_iff_mem_skewAdjoint A).symm

/-- The native closed-subgroup data of the unitary matrix group. -/
def matrixUnitaryEmbeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) (unitarySubgroup (GL n 𝕜))
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜))
      (unitarySubgroup (GL n 𝕜))).toSubmodule :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix n n 𝕜))
    (TauCeti.isClosed_unitarySubgroup_units (Matrix n n 𝕜))

variable (n 𝕜) in
/-- The closed-subgroup charts on the unitary subgroup of `GL n 𝕜`, over `ℝ`. -/
instance matrixUnitaryChartedSpace :
    ChartedSpace (lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n 𝕜)) (unitarySubgroup (GL n 𝕜))).toSubmodule
      (unitarySubgroup (GL n 𝕜)) :=
  (matrixUnitaryEmbeddedLieSubgroupData (n := n) (𝕜 := 𝕜)).chartedSpace

variable (n 𝕜) in
/-- The real Lie-group structure on the unitary subgroup of `GL n 𝕜`. -/
instance matrixUnitaryLieGroup :
    LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup
      (I := 𝓘(ℝ, Matrix n n 𝕜)) (unitarySubgroup (GL n 𝕜))).toSubmodule) ∞
      (unitarySubgroup (GL n 𝕜)) :=
  (matrixUnitaryEmbeddedLieSubgroupData (n := n) (𝕜 := 𝕜)).lieGroup

variable (n 𝕜) in
/-- The unitary subgroup of `GL n 𝕜` is compact, for the topology of its Lie-group structure, that
of the operator norm. This is the entrywise topology by definition
(`Matrix.linftyOpTopologicalSpace_eq`), but not up to instance reducibility. -/
instance matrixUnitaryCompactSpace : CompactSpace (unitarySubgroup (GL n 𝕜)) :=
  isCompact_iff_compactSpace.1 Matrix.GeneralLinearGroup.isCompact_unitarySubgroup

end Matrix

end TauCeti.Lie
