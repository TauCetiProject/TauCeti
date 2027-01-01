/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Subsingleton
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.Topology.Algebra.Group.ClosedSubgroup.Commutative
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.Matrix.Exponential.Block
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential
import TauCeti.Geometry.Lie.Exponential.OneParameter
import TauCeti.Geometry.Lie.Subgroup.Countable.Basic
import TauCeti.Geometry.Lie.Subgroup.LimitCriterion
import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Hermitian

/-!
# The matrix Lie algebra of a closed subgroup of the unitary group

For a closed subgroup `G` of the unitary group `U(n) = Matrix.unitaryGroup n 𝕜` (over `ℝ` or `ℂ`),
this file defines its Lie algebra as a real Lie subalgebra of the matrices,
`𝔤 = {X : exp (t • X) ∈ G for all real t}`, with the commutator bracket, and the adjoint action
`Ad(g) X = g X g⁻¹` of `G` on it. This is the concrete form in which compact matrix groups enter
gauge theory: connections and curvatures are `𝔤`-valued forms, and gauge transformations act on
curvatures by `Ad` (while on connections the transformation also includes an inhomogeneous
derivative term).

That `𝔤` is closed under addition and the commutator is the closed-subgroup theorem: `G` embeds
as a closed subgroup `G.toGL` of `(Matrix n n 𝕜)ˣ` (packaged with the topological group isomorphism
`ClosedSubgroup.equivToGL` and `ClosedSubgroup.embeddedLieSubgroupData`, whose charts pull back
to give `ClosedSubgroup.instChartedSpace`, `ClosedSubgroup.instIsManifold`, and
`ClosedSubgroup.instLieGroup` on `G` itself), whose Lie algebra in matrix coordinates coincides
with `𝔤` through `TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff`.

We also characterize the Lie algebras of `ClosedSubgroup.unitaryGroup` (`Xᴴ = -X`),
`ClosedSubgroup.specialUnitary` (`Xᴴ = -X ∧ X.trace = 0`), countable closed subgroups (trivial Lie
algebra `⊥`), reindexed subgroups
`(Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G` (with isomorphism
`ClosedSubgroup.matrixLieAlgebraReindexEquiv`), and block-diagonal products
`ClosedSubgroup.fromBlocksProd` (with isomorphism
`ClosedSubgroup.matrixLieAlgebraFromBlocksProdEquiv`). Differentiating the invariance of a
bilinear form under `Ad(exp (t • X))` at `t = 0` shows that an `Ad(G)`-invariant form on `𝔤` is
also invariant under `ad X = ⁅X, ·⁆`. The trace form `⟨X, Y⟩ = -Re tr (X Y)` is an
`Ad(G)`-invariant inner product on `𝔤` for every closed `G`.

## Main definitions

* `ClosedSubgroup.toGL`, `ClosedSubgroup.equivToGL`, `ClosedSubgroup.embeddedLieSubgroupData`:
  embedding of `G ≤ U(n)` into `(Matrix n n 𝕜)ˣ` as a topological group isomorphism and its embedded
  Lie subgroup data.
* `ClosedSubgroup.instChartedSpace`, `ClosedSubgroup.instIsManifold`,
  `ClosedSubgroup.instLieGroup`: the canonical smooth real Lie-group structure on `G` pulled back
  along `ClosedSubgroup.equivToGL` under `Matrix.linftyOpTopologicalSpace`.
* `ClosedSubgroup.matrixLieAlgebra`: the Lie algebra of a closed subgroup of `U(n)`.
* `ClosedSubgroup.exp`: the group-valued matrix exponential `G.matrixLieAlgebra → G`, with
  `ClosedSubgroup.exp_zero`, `ClosedSubgroup.exp_neg`, `ClosedSubgroup.exp_add_of_commute`,
  `ClosedSubgroup.exp_add_of_lie_eq_zero`, and `ClosedSubgroup.exp_add_smul`.
* `ClosedSubgroup.matrixAdjointRepresentation`: its adjoint representation `X ↦ g X g⁻¹`.
* `ClosedSubgroup.matrixTraceForm`: the trace form `⟨X, Y⟩ = -Re tr (X Y)`.
* `ClosedSubgroup.matrixLieAlgebraFromBlocksProdEquiv`: the Lie algebra of the block-diagonal
  product `ClosedSubgroup.fromBlocksProd` is the product of the Lie algebras.
* `ClosedSubgroup.matrixLieAlgebraReindexEquiv`: reindexing induces an isomorphism of Lie algebras.

## Main results

* `ClosedSubgroup.isCompact_image_coe_matrix`: a closed subgroup of `U(n)` is compact as a set of
  matrices.
* `ClosedSubgroup.inv_mem_image_coe_matrix`, `ClosedSubgroup.mul_mem_image_coe_matrix`,
  `ClosedSubgroup.isUnit_det_of_mem_image_coe_matrix`: as a set of matrices, a closed subgroup of
  `U(n)` is closed under matrix inverse and product and consists of invertible matrices.
* `ClosedSubgroup.mem_unitary_of_mem_image`, `ClosedSubgroup.ringInverse_eq_star_of_mem_image`,
  `ClosedSubgroup.mul_mul_ringInverse_mem_matrixLieAlgebra`: unitarity, ring-inverse formula, and
  adjoint invariance for matrices in the image of `G`.
* `ClosedSubgroup.liftOfMemOn`, `ClosedSubgroup.coe_liftOfMemOn`,
  `ClosedSubgroup.coe_comp_liftOfMemOn`: set-theoretic lift of a matrix-valued map landing in `G`
  on an open set.
* `ClosedSubgroup.exists_continuousMap_coe_eq`: a continuous matrix-valued map with values in `G`
  is a continuous map into `G`.
* `ClosedSubgroup.mem_matrixLieAlgebra_iff`: exponential-line membership criterion.
* `ClosedSubgroup.mem_matrixLieAlgebra_of_tendsto`: the limit criterion, a limit `X` of matrices
  `Xₖ` with `exp (tₖ • Xₖ) ∈ G` for positive scales `tₖ → 0` lies in the Lie algebra.
* `ClosedSubgroup.conjTranspose_eq_neg_of_mem_matrixLieAlgebra`: the Lie algebra consists of
  skew-Hermitian matrices.
* `ClosedSubgroup.mem_matrixLieAlgebra_iff_conjTranspose_eq_neg_of_forall_mem`: the Lie algebra of
  all of `U(n)` is the skew-Hermitian matrices.
* `ClosedSubgroup.eq_zero_of_mem_matrixLieAlgebra_of_countable`: a countable closed subgroup has
  Lie algebra `0`.
* `ClosedSubgroup.matrixAdjointRepresentation_lie`: each `Ad(g)` preserves the bracket.
* `ClosedSubgroup.lieInvariant_of_isInvariantForm`: an `Ad(G)`-invariant bilinear form is
  `ad`-invariant, `B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆`.
* `ClosedSubgroup.neg_trace_mul_eq_matrixTraceForm`: `-tr (X Y)` is real and equals
  `G.matrixTraceForm X Y`.
* `ClosedSubgroup.matrixTraceForm_eq_frobenius_real_inner`: the trace form is the restriction of
  the real Frobenius inner product.
* `ClosedSubgroup.posDef_matrixTraceForm`, `ClosedSubgroup.isInvariantForm_matrixTraceForm`: the
  trace form is positive definite and `Ad(G)`-invariant.
* `ClosedSubgroup.mem_matrixLieAlgebra_fromBlocksProd_iff`: the Lie algebra of a block-diagonal
  product.
* `ClosedSubgroup.mem_matrixLieAlgebra_unitaryGroup_iff`,
  `ClosedSubgroup.mem_matrixLieAlgebra_specialUnitary_iff`: Lie algebras of `U(n)` and `SU(n)`.
* `ClosedSubgroup.mem_matrixLieAlgebra_unitaryGroup_iff_of_unique`: `𝔲(1) = iℝ`.
* `ClosedSubgroup.matrixAdjointRepresentation_eq_id_of_isMulCommutative`,
  `ClosedSubgroup.isLieAbelian_matrixLieAlgebra`: a commutative closed subgroup of `U(n)`, such as
  `U(1)` (`Matrix.UnitaryGroup.isMulCommutative_of_subsingleton`), has trivial adjoint
  representation and abelian Lie algebra.
* `ClosedSubgroup.matrixLieAlgebra_eq_bot_of_countable`: every countable closed subgroup of `U(n)`
  has trivial Lie algebra `⊥`.
* `ClosedSubgroup.mem_matrixLieAlgebra_reindex_iff`: the Lie algebra of a reindexed subgroup.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, Graduate Texts in
  Mathematics 222, Springer (2015), Section 3.3.
-/

public section

open Filter NormedSpace
open scoped ContDiff Manifold Matrix Topology

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClosedSubgroup

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- A closed subgroup of `U(n)` is compact. Stated for the entrywise topology, so that it applies
where the topology of the operator norm is selected instead. -/
private theorem isCompact_coe (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsCompact (G : Set (Matrix.unitaryGroup n 𝕜)) :=
  G.isClosed'.isCompact

/-- A closed subgroup of `U(n)` is compact as a set of matrices. -/
theorem isCompact_image_coe_matrix (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsCompact (((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :=
  (isCompact_coe G).image continuous_subtypeVal

/-- The matrix inverse of a matrix in a closed subgroup `G` of `U(n)` is in `G`. -/
theorem inv_mem_image_coe_matrix {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {A : Matrix n n 𝕜} (hA : A ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    A⁻¹ ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
  obtain ⟨g, hg, rfl⟩ := hA
  refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
  rw [Matrix.UnitaryGroup.inv_val, Matrix.UnitaryGroup.coe_nonsing_inv]

/-- The product of two matrices in a closed subgroup `G` of `U(n)` is in `G`. -/
theorem mul_mem_image_coe_matrix {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {A B : Matrix n n 𝕜} (hA : A ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hB : B ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    A * B ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G := by
  obtain ⟨g₁, hg₁, rfl⟩ := hA
  obtain ⟨g₂, hg₂, rfl⟩ := hB
  exact ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, Matrix.UnitaryGroup.mul_val g₁ g₂⟩

/-- A matrix in a closed subgroup `G` of `U(n)` has invertible determinant. -/
theorem isUnit_det_of_mem_image_coe_matrix {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {A : Matrix n n 𝕜} (hA : A ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    IsUnit A.det := by
  obtain ⟨g, -, rfl⟩ := hA
  exact Matrix.UnitaryGroup.det_isUnit g

/-- A matrix lying in the image of a closed subgroup `G ≤ U(n)` is unitary. -/
theorem mem_unitary_of_mem_image {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {M : Matrix n n 𝕜} (hM : M ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    M ∈ unitary (Matrix n n 𝕜) := by
  obtain ⟨g, _, rfl⟩ := hM
  exact g.property

/-- For a matrix in the image of a closed subgroup `G ≤ U(n)`, its ring inverse is its adjoint. -/
theorem ringInverse_eq_star_of_mem_image {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {M : Matrix n n 𝕜} (hM : M ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    Ring.inverse M = star M :=
  Unitary.ringInverse_coe ⟨M, mem_unitary_of_mem_image hM⟩

/-- Lifts a matrix-valued map `O : E → Matrix n n 𝕜` taking values in `G` on an open set `X ⊆ E`
to a `G`-valued map `X → G`. -/
def liftOfMemOn (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {E : Type*} [TopologicalSpace E]
    {X : TopologicalSpace.Opens E} {O : E → Matrix n n 𝕜}
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) : G :=
  ⟨(hOmem x x.property).choose, (hOmem x x.property).choose_spec.1⟩

/-- The matrix underlying `G.liftOfMemOn hOmem x` is `O x`. -/
@[simp]
theorem coe_liftOfMemOn (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {E : Type*}
    [TopologicalSpace E] {X : TopologicalSpace.Opens E} {O : E → Matrix n n 𝕜}
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) (x : X) :
    ((G.liftOfMemOn hOmem x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = O x :=
  (hOmem x x.property).choose_spec.2

/-- Composing `G.liftOfMemOn hOmem` with the matrix inclusion recovers `O ∘ Subtype.val`. -/
theorem coe_comp_liftOfMemOn (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {E : Type*}
    [TopologicalSpace E] {X : TopologicalSpace.Opens E} {O : E → Matrix n n 𝕜}
    (hOmem : ∀ x ∈ X, O x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    (fun x : X ↦ ((G.liftOfMemOn hOmem x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =
      O ∘ Subtype.val :=
  funext (G.coe_liftOfMemOn hOmem)

/-- A continuous matrix-valued map with values in `G` is a continuous map into `G`. -/
theorem exists_continuousMap_coe_eq {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {X : Type*}
    [TopologicalSpace X] {f : X → Matrix n n 𝕜} (hf : Continuous f)
    (hG : ∀ x, f x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) :
    ∃ g : C(X, G), ∀ x, ((g x : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) = f x := by
  choose g hgG hg using hG
  exact ⟨⟨fun x ↦ ⟨g x, hgG x⟩, continuous_induced_rng.2 (continuous_induced_rng.2
    (hf.congr fun x ↦ (hg x).symm))⟩, hg⟩

/-- The subgroup of the general linear group carried by a closed subgroup of `U(n)`, its image
under `Unitary.toUnits`. -/
def toGL (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) : Subgroup (Matrix n n 𝕜)ˣ :=
  (G : Subgroup (Matrix.unitaryGroup n 𝕜)).map Unitary.toUnits

/-- The units of `G.toGL` are the images of the elements of `G`. -/
@[simp]
theorem mem_toGL {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} {u : (Matrix n n 𝕜)ˣ} :
    u ∈ G.toGL ↔ ∃ g ∈ G, Unitary.toUnits g = u :=
  Subgroup.mem_map

/-- The image of an element of `G` lies in `G.toGL`. -/
theorem toUnits_mem_toGL {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
    {g : Matrix.unitaryGroup n 𝕜} (hg : g ∈ G) : Unitary.toUnits g ∈ G.toGL :=
  mem_toGL.mpr ⟨g, hg, rfl⟩

/-- As a set, `G.toGL` is the image of `G` under `Unitary.toUnits`. -/
theorem coe_toGL (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    (G.toGL : Set (Matrix n n 𝕜)ˣ) = Unitary.toUnits '' (G : Set (Matrix.unitaryGroup n 𝕜)) :=
  Subgroup.coe_map _ _

/-- The image of `ClosedSubgroup.unitaryGroup n 𝕜` in `(Matrix n n 𝕜)ˣ` is `unitarySubgroup`. -/
@[simp]
theorem toGL_unitaryGroup :
    (unitaryGroup n 𝕜).toGL = unitarySubgroup (Matrix n n 𝕜)ˣ := by
  ext g
  simp only [mem_toGL, mem_unitaryGroup, true_and, mem_unitarySubgroup_iff,
    TauCeti.mem_unitary_units_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.property, fun hg ↦ ⟨⟨g, hg⟩, Units.ext rfl⟩⟩

/-- The image of `ClosedSubgroup.specialUnitary n 𝕜` in `GL n 𝕜` is `TauCeti.GLSpecialUnitary`. -/
@[simp]
theorem toGL_specialUnitary :
    (specialUnitary n 𝕜).toGL = TauCeti.GLSpecialUnitary n 𝕜 := by
  ext g
  simp only [mem_toGL, mem_specialUnitary_iff,
    TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup, Matrix.mem_specialUnitaryGroup_iff]
  exact ⟨fun ⟨u, hu, hgu⟩ ↦ hgu ▸ ⟨u.property, hu⟩,
    fun ⟨hU, hdet⟩ ↦ ⟨⟨(g : Matrix n n 𝕜), hU⟩, hdet, Units.ext rfl⟩⟩

section Transport

open TauCeti TauCeti.Lie

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The subgroup of units determined by `G` is closed, being the compact image of `G`. -/
theorem isClosed_toGL (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsClosed (toGL G : Set (Matrix n n 𝕜)ˣ) :=
  G.coe_toGL ▸ ((isCompact_coe G).image (Unitary.continuous_toUnits (M := Matrix n n 𝕜))).isClosed

/-- Canonical embedded Lie subgroup data for `G.toGL ≤ (Matrix n n 𝕜)ˣ`. -/
def embeddedLieSubgroupData (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix n n 𝕜) (toGL G)
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix n n 𝕜)) (isClosed_toGL G)

/-- The topological group isomorphism `G ≃ₜ* G.toGL` induced by `Unitary.toUnits`. -/
def equivToGL (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) : G ≃ₜ* toGL G where
  __ := Subgroup.equivMapOfInjective (G : Subgroup (Matrix.unitaryGroup n 𝕜)) Unitary.toUnits
    Unitary.toUnits_injective
  continuous_toFun :=
    continuous_induced_rng.mpr (Unitary.continuous_toUnits.comp continuous_subtypeVal)
  continuous_invFun := by
    let e := Subgroup.equivMapOfInjective (G : Subgroup (Matrix.unitaryGroup n 𝕜)) Unitary.toUnits
      Unitary.toUnits_injective
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
    refine ((Units.continuous_val (M := Matrix n n 𝕜)).comp continuous_subtypeVal).congr fun u ↦ ?_
    have h1 : Unitary.toUnits ((e.symm u : G) : Matrix.unitaryGroup n 𝕜) =
        (u : (Matrix n n 𝕜)ˣ) := by
      have h := congrArg Subtype.val (e.apply_symm_apply u)
      rwa [Subgroup.coe_equivMapOfInjective_apply] at h
    exact (congrArg Units.val h1).symm

/-- The underlying matrix of `G.equivToGL g` is that of `g`. -/
@[simp]
theorem coe_equivToGL (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) (g : G) :
    ((G.equivToGL g : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = (g : Matrix n n 𝕜) :=
  congrArg Units.val
    (Subgroup.coe_equivMapOfInjective_apply (G : Subgroup (Matrix.unitaryGroup n 𝕜))
      Unitary.toUnits Unitary.toUnits_injective g)

/-- The underlying matrix of `(G.equivToGL).symm u` is that of `u`. -/
@[simp]
theorem coe_equivToGL_symm (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) (u : toGL G) :
    (((G.equivToGL.symm u : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) =
      ((u : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) := by
  rw [← coe_equivToGL G (G.equivToGL.symm u), ContinuousMulEquiv.apply_symm_apply]

/-- Canonical `ChartedSpace` structure on `G`, pulled back from `G.embeddedLieSubgroupData` along
`G.equivToGL`. Available where `Matrix.linftyOpTopologicalSpace` is selected as a local instance.
-/
instance instChartedSpace (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    ChartedSpace (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule G :=
  let _ := (embeddedLieSubgroupData G).chartedSpace
  G.equivToGL.toHomeomorph.pullbackChartedSpace

/-- `G` is a smooth real manifold for its pulled-back closed-subgroup atlas. -/
instance instIsManifold (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    IsManifold 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) ∞
      G :=
  let _ := (embeddedLieSubgroupData G).chartedSpace
  let _ := (embeddedLieSubgroupData G).lieGroup
  G.equivToGL.toHomeomorph.pullback_isManifold _ ∞

/-- `G` is a smooth real Lie group for its pulled-back closed-subgroup atlas. -/
instance instLieGroup (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    LieGroup 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G)).toSubmodule) ∞
      G :=
  let _ := (embeddedLieSubgroupData G).chartedSpace
  let _ := (embeddedLieSubgroupData G).lieGroup
  G.equivToGL.lieGroup_pullbackChartedSpace

/-- Membership of the exponential line in `G` is membership in the Lie algebra of the units. -/
private theorem forall_exp_mem_iff (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    (X : Matrix n n 𝕜) :
    (∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X)) ↔
      (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm X ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix n n 𝕜)) (toGL G) := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff]
  refine forall_congr' fun t ↦ Iff.trans ?_ mem_toGL.symm
  simp only [Units.ext_iff, Unitary.val_toUnits_apply, expUnit_coe]
  -- Membership in `G` is elaborated for the entrywise and for the operator-norm topology on
  -- `U(n)`, which agree by definition.
  exact Iff.rfl

private theorem conjTranspose_eq_neg_of_forall_exp_mem
    (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) {X : Matrix n n 𝕜}
    (hX : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X)) : Xᴴ = -X := by
  rw [← unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_conjTranspose_eq_neg]
  refine lieSubalgebraOfSubgroup_mono ?_ ((forall_exp_mem_iff G X).mp hX)
  intro u hu
  obtain ⟨g, -, rfl⟩ := mem_toGL.mp hu
  exact mem_unitary_units_iff.mpr g.property

private theorem forall_exp_mem_add (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    {X Y : Matrix n n 𝕜} (hX : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X))
    (hY : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • Y)) :
    ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • (X + Y)) := by
  rw [forall_exp_mem_iff] at hX hY ⊢
  simpa only [map_add] using add_mem hX hY

private theorem forall_exp_mem_lie (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    {X Y : Matrix n n 𝕜} (hX : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X))
    (hY : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • Y)) :
    ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • ⁅X, Y⁆) := by
  rw [forall_exp_mem_iff] at hX hY ⊢
  simpa only [LieEquiv.map_lie] using LieSubalgebra.lie_mem _ hX hY

/-- The limit criterion for the Lie algebra of the closed subgroup of units determined by `G`,
read in matrix coordinates. -/
private theorem forall_exp_mem_of_tendsto (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    {X : Matrix n n 𝕜} {t : ℕ → ℝ} {Xn : ℕ → Matrix n n 𝕜} (ht_pos : ∀ᶠ k in atTop, 0 < t k)
    (ht : Tendsto t atTop (𝓝 0)) (hXn : Tendsto Xn atTop (𝓝 X))
    (hmem : ∀ᶠ k in atTop, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t k • Xn k)) :
    ∀ s : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (s • X) := by
  rw [forall_exp_mem_iff]
  refine mem_lieSubalgebraOfSubgroup_of_seq (isClosed_toGL G) ht_pos ht
    (Xn := fun k ↦ (unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm (Xn k)) ?_ ?_
  · exact ((unitsLieAlgebraLieEquiv (R := Matrix n n 𝕜)).symm.toLinearMap
      |>.continuous_of_finiteDimensional.tendsto X).comp hXn
  · filter_upwards [hmem] with k ⟨g, hg, hgk⟩
    rw [← map_smul, lieExp_eq_expUnit]
    refine ⟨g, hg, Units.ext ?_⟩
    simp [hgk]

/-- A real linear functional on matrices, along conjugation by the exponential line of `X`, has
derivative at `0` its value on the commutator. -/
private theorem hasDerivAt_linearMap_exp_mul_mul_exp_neg (ℓ : Matrix n n 𝕜 →ₗ[ℝ] ℝ)
    (X Y : Matrix n n 𝕜) :
    HasDerivAt (fun t : ℝ ↦ ℓ (NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • (-X))))
      (ℓ (X * Y - Y * X)) 0 :=
  (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_mul_const_mul_exp_neg X Y)

end Transport

/-- A matrix that commutes with the exponential line of `X` commutes with `X`. This is
`TauCeti.forall_commute_exp_smul_iff` for the operator norm on matrices, whose topology agrees by
definition with the entrywise topology used in this statement. -/
private theorem commute_of_forall_commute_exp_smul {A X : Matrix n n 𝕜}
    (h : ∀ t : ℝ, Commute A (NormedSpace.exp (t • X))) : Commute A X := by
  open scoped Matrix.Norms.Operator in exact TauCeti.forall_commute_exp_smul_iff.1 h

/-- The Lie algebra of a closed subgroup `G` of the unitary group `U(n)`, as a real Lie subalgebra
of the `n × n` matrices: the matrices `X` whose exponential line `t ↦ exp (t • X)` stays in `G`.
That it is closed under addition and the commutator is the closed-subgroup theorem. -/
def matrixLieAlgebra (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    LieSubalgebra ℝ (Matrix n n 𝕜) where
  carrier := {X | ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X)}
  zero_mem' t := ⟨1, G.one_mem, by simp⟩
  add_mem' := forall_exp_mem_add G
  smul_mem' c X hX t := by simpa only [smul_smul] using hX (t * c)
  lie_mem' := forall_exp_mem_lie G

variable {G H : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}

/-- A matrix lies in the Lie algebra exactly when its exponential line stays in `G`. -/
theorem mem_matrixLieAlgebra_iff {X : Matrix n n 𝕜} :
    X ∈ G.matrixLieAlgebra ↔ ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t • X) :=
  Iff.rfl

/-- **The limit criterion for the Lie algebra.** If positive scales `tₖ → 0` and matrices
`Xₖ → X` have `exp (tₖ • Xₖ) ∈ G` for all large `k`, then `X` lies in the Lie algebra of `G`. -/
theorem mem_matrixLieAlgebra_of_tendsto {X : Matrix n n 𝕜} {t : ℕ → ℝ} {Xn : ℕ → Matrix n n 𝕜}
    (ht_pos : ∀ᶠ k in atTop, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hXn : Tendsto Xn atTop (𝓝 X))
    (hmem : ∀ᶠ k in atTop, ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (t k • Xn k)) :
    X ∈ G.matrixLieAlgebra :=
  forall_exp_mem_of_tendsto G ht_pos ht hXn hmem

variable (G) in
/-- The group-valued matrix exponential `G.matrixLieAlgebra → G`. -/
def exp (X : G.matrixLieAlgebra) : G :=
  have h : ∃ g ∈ G, (g : Matrix n n 𝕜) = NormedSpace.exp (X : Matrix n n 𝕜) := by
    simpa only [one_smul] using mem_matrixLieAlgebra_iff.mp X.property 1
  have hU : NormedSpace.exp (X : Matrix n n 𝕜) ∈ unitary (Matrix n n 𝕜) := by
    obtain ⟨g, _, hg⟩ := h
    exact hg ▸ g.property
  ⟨⟨NormedSpace.exp (X : Matrix n n 𝕜), hU⟩, by
    obtain ⟨g, hg, hg'⟩ := h
    have hsub : (⟨NormedSpace.exp (X : Matrix n n 𝕜), hU⟩ : Matrix.unitaryGroup n 𝕜) = g :=
      Subtype.ext hg'.symm
    exact hsub ▸ hg⟩

/-- The underlying matrix of `G.exp X` is `NormedSpace.exp (X : Matrix n n 𝕜)`. -/
@[simp]
theorem coe_exp (X : G.matrixLieAlgebra) :
    ((G.exp X : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) =
      NormedSpace.exp (X : Matrix n n 𝕜) :=
  (rfl)

/-- The exponential of `0` is the identity element of `G`. -/
@[simp]
theorem exp_zero : G.exp 0 = 1 :=
  Subtype.ext (Subtype.ext (by simp))

/-- The exponential of `-X` is the inverse of `G.exp X`. -/
@[simp]
theorem exp_neg (X : G.matrixLieAlgebra) : G.exp (-X) = (G.exp X)⁻¹ := by
  refine eq_inv_iff_mul_eq_one.mpr (Subtype.ext (Subtype.ext ?_))
  simpa only [MulMemClass.coe_mul, coe_exp, NegMemClass.coe_neg, OneMemClass.coe_one] using
    Matrix.exp_neg_mul_exp (X : Matrix n n 𝕜)

/-- If two elements of the Lie algebra commute as matrices, the exponential of their sum is the
product of their exponentials. -/
theorem exp_add_of_commute {X Y : G.matrixLieAlgebra}
    (h : Commute (X : Matrix n n 𝕜) (Y : Matrix n n 𝕜)) :
    G.exp (X + Y) = G.exp X * G.exp Y := by
  refine Subtype.ext (Subtype.ext ?_)
  simpa only [MulMemClass.coe_mul, coe_exp, AddMemClass.coe_add] using
    Matrix.exp_add_of_commute (X : Matrix n n 𝕜) (Y : Matrix n n 𝕜) h

/-- If two elements of the Lie algebra commute in the Lie bracket, the exponential of their sum
is the product of their exponentials. -/
theorem exp_add_of_lie_eq_zero {X Y : G.matrixLieAlgebra} (h : ⁅X, Y⁆ = 0) :
    G.exp (X + Y) = G.exp X * G.exp Y :=
  exp_add_of_commute (sub_eq_zero.mp (congrArg Subtype.val h))

/-- The one-parameter subgroup law: `t ↦ G.exp (t • X)` satisfies
`G.exp ((s + t) • X) = G.exp (s • X) * G.exp (t • X)`. -/
theorem exp_add_smul (s t : ℝ) (X : G.matrixLieAlgebra) :
    G.exp ((s + t) • X) = G.exp (s • X) * G.exp (t • X) := by
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

/-- The group-valued exponential `G.exp : G.matrixLieAlgebra → G` is continuous. -/
theorem continuous_exp : Continuous (G.exp) := by
  rw [continuous_induced_rng, continuous_induced_rng]
  have hcont : @Continuous (Matrix n n 𝕜) (Matrix n n 𝕜)
      (Matrix.linftyOpTopologicalSpace n n 𝕜) (Matrix.linftyOpTopologicalSpace n n 𝕜)
      NormedSpace.exp := by
    let _ := Matrix.linftyOpTopologicalSpace n n 𝕜
    open scoped Matrix.Norms.Operator in exact NormedSpace.exp_continuous
  exact hcont.comp continuous_subtypeVal

/-- The Lie algebra of a closed subgroup of `U(n)` consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg_of_mem_matrixLieAlgebra {X : Matrix n n 𝕜}
    (hX : X ∈ G.matrixLieAlgebra) : Xᴴ = -X :=
  conjTranspose_eq_neg_of_forall_exp_mem G hX

section OperatorNorm

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- **The Lie algebra of `U(n)`.** If `G` is all of `U(n)`, its Lie algebra is the
skew-Hermitian matrices. -/
theorem mem_matrixLieAlgebra_iff_conjTranspose_eq_neg_of_forall_mem (hG : ∀ g, g ∈ G)
    {X : Matrix n n 𝕜} :
    X ∈ G.matrixLieAlgebra ↔ Xᴴ = -X :=
  ⟨conjTranspose_eq_neg_of_mem_matrixLieAlgebra, fun hX t ↦
    ⟨⟨_, exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t (skewAdjoint.mem_iff.mpr hX))⟩,
      hG _, rfl⟩⟩

/-- The Lie algebra of the full unitary group `ClosedSubgroup.unitaryGroup n 𝕜` consists of the
skew-Hermitian matrices `Xᴴ = -X`. -/
@[simp]
theorem mem_matrixLieAlgebra_unitaryGroup_iff {X : Matrix n n 𝕜} :
    X ∈ (unitaryGroup n 𝕜).matrixLieAlgebra ↔ Xᴴ = -X :=
  mem_matrixLieAlgebra_iff_conjTranspose_eq_neg_of_forall_mem (mem_unitaryGroup n 𝕜)

/-- The Lie algebra of the special unitary group `SU(n)` consists of the trace-free skew-Hermitian
matrices `Xᴴ = -X` and `tr X = 0`. -/
@[simp]
theorem mem_matrixLieAlgebra_specialUnitary_iff {X : Matrix n n 𝕜} :
    X ∈ (specialUnitary n 𝕜).matrixLieAlgebra ↔ Xᴴ = -X ∧ X.trace = 0 := by
  have h := forall_exp_mem_iff (specialUnitary n 𝕜) X
  rw [toGL_specialUnitary] at h
  exact h.trans (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff X)

/-- **A countable closed subgroup has Lie algebra `0`.** This is the matrix form of
`TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_countable`. -/
theorem eq_zero_of_mem_matrixLieAlgebra_of_countable
    (hG : (G : Set (Matrix.unitaryGroup n 𝕜)).Countable) {X : Matrix n n 𝕜}
    (hX : X ∈ G.matrixLieAlgebra) : X = 0 := by
  have h := (forall_exp_mem_iff G X).mp hX
  rw [TauCeti.Lie.lieSubalgebraOfSubgroup_eq_bot_of_countable (G.coe_toGL ▸ hG.image _),
    LieSubalgebra.mem_bot] at h
  have h0 := congrArg TauCeti.Lie.unitsLieAlgebraLieEquiv h
  rw [LieEquiv.apply_symm_apply] at h0
  -- The two sides carry the zero of the operator-norm and of the entrywise structure on the
  -- matrices, which agree by definition. `LinearEquiv.map_zero` takes the zero of the Lie algebra
  -- of `(Matrix n n 𝕜)ˣ` from the equivalence, instead of searching for it as `map_zero` would.
  exact h0.trans TauCeti.Lie.unitsLieAlgebraLieEquiv.toLinearEquiv.map_zero

/-- Every countable closed subgroup of `Matrix.unitaryGroup n 𝕜` has trivial Lie algebra `⊥`. -/
theorem matrixLieAlgebra_eq_bot_of_countable
    (hG : (G : Set (Matrix.unitaryGroup n 𝕜)).Countable) :
    G.matrixLieAlgebra = ⊥ := by
  ext X
  simp only [LieSubalgebra.mem_bot]
  exact ⟨eq_zero_of_mem_matrixLieAlgebra_of_countable hG, fun h ↦ h ▸ zero_mem _⟩

/-- Under the `L∞` operator norm, `G.matrixLieAlgebra` equals `(toGL G).linearLieSubalgebra`. -/
theorem matrixLieAlgebra_eq_linearLieSubalgebra (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)) :
    G.matrixLieAlgebra = (toGL G).linearLieSubalgebra := by
  ext X
  exact (forall_exp_mem_iff G X).trans Subgroup.mem_linearLieSubalgebra.symm

end OperatorNorm

/-- A larger closed subgroup has a larger Lie algebra. -/
theorem matrixLieAlgebra_mono (h : G ≤ H) : G.matrixLieAlgebra ≤ H.matrixLieAlgebra :=
  fun _ hX t ↦ (hX t).imp fun _ hg ↦ ⟨h hg.1, hg.2⟩

/-- Conjugation by an element of `G` preserves the Lie algebra of `G`. -/
theorem mul_mul_star_mem_matrixLieAlgebra {g : Matrix.unitaryGroup n 𝕜} (hg : g ∈ G)
    {X : Matrix n n 𝕜} (hX : X ∈ G.matrixLieAlgebra) :
    (g : Matrix n n 𝕜) * X * star (g : Matrix n n 𝕜) ∈ G.matrixLieAlgebra := by
  intro t
  obtain ⟨h, hh, hht⟩ := hX t
  refine ⟨g * h * g⁻¹, mul_mem (mul_mem hg hh) (inv_mem hg), ?_⟩
  have hconj := Matrix.exp_units_conj (Unitary.toUnits g) (t • X)
  simp only [Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
    Matrix.UnitaryGroup.inv_val] at hconj
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hconj, ← hht]
  simp

/-- Conjugation by a matrix in the image of `G` preserves `G.matrixLieAlgebra`. -/
theorem mul_mul_ringInverse_mem_matrixLieAlgebra (G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜))
    {M X : Matrix n n 𝕜} (hM : M ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G)
    (hX : X ∈ G.matrixLieAlgebra) :
    M * X * Ring.inverse M ∈ G.matrixLieAlgebra := by
  obtain ⟨g, hg, rfl⟩ := hM
  rw [Unitary.ringInverse_coe]
  exact mul_mul_star_mem_matrixLieAlgebra hg hX

variable (G) in
/-- The adjoint representation `Ad(g) X = g X g⁻¹` of a closed subgroup `G` of `U(n)` on its Lie
algebra. For a unitary `g` the inverse `g⁻¹` is the conjugate transpose `star g`. -/
def matrixAdjointRepresentation : Representation ℝ G G.matrixLieAlgebra where
  toFun g :=
    { toFun X := ⟨(g : Matrix n n 𝕜) * X * star (g : Matrix n n 𝕜),
        mul_mul_star_mem_matrixLieAlgebra g.property X.property⟩
      map_add' X Y := by ext1; simp [mul_add, add_mul]
      map_smul' c X := by ext1; simp }
  map_one' := by ext1 X; ext1; simp
  map_mul' g h := by ext1 X; ext1; simp [mul_assoc]

/-- `Ad(g)` acts on matrices by `X ↦ g X g⁻¹`, with `g⁻¹ = star g`. -/
@[simp]
theorem coe_matrixAdjointRepresentation_apply (g : G) (X : G.matrixLieAlgebra) :
    (G.matrixAdjointRepresentation g X : Matrix n n 𝕜) =
      (g : Matrix n n 𝕜) * X * star (g : Matrix n n 𝕜) :=
  (rfl)

/-- Each `Ad(g)` is an automorphism of the Lie algebra: it preserves the commutator. -/
@[simp]
theorem matrixAdjointRepresentation_lie (g : G) (X Y : G.matrixLieAlgebra) :
    G.matrixAdjointRepresentation g ⁅X, Y⁆ =
      ⁅G.matrixAdjointRepresentation g X, G.matrixAdjointRepresentation g Y⁆ := by
  ext1
  simp only [coe_matrixAdjointRepresentation_apply, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket]
  -- Conjugation by `g` is the star-algebra automorphism `Unitary.conjStarAlgAut`.
  simp only [← Unitary.conjStarAlgAut_apply (S := ℝ), map_sub, map_mul]

/-- For an `Ad(G)`-invariant form `B`, `B (Ad(exp (t X)) Y) Z = B Y (Ad(exp (-t X)) Z)`, written
in the ambient matrices through a linear retraction `P` of the matrices onto the Lie algebra. -/
private theorem form_exp_mul_mul_exp_neg_eq {B : LinearMap.BilinForm ℝ G.matrixLieAlgebra}
    (hB : TauCeti.Representation.IsInvariantForm G.matrixAdjointRepresentation B)
    {P : Matrix n n 𝕜 →ₗ[ℝ] G.matrixLieAlgebra} (hP : ∀ W : G.matrixLieAlgebra, P W = W)
    (X Y Z : G.matrixLieAlgebra) (t : ℝ) :
    B (P (NormedSpace.exp (t • (X : Matrix n n 𝕜)) * Y *
        NormedSpace.exp (t • (-(X : Matrix n n 𝕜))))) Z =
      B Y (P (NormedSpace.exp (t • (-(X : Matrix n n 𝕜))) * Z *
        NormedSpace.exp (t • (-(-(X : Matrix n n 𝕜)))))) := by
  obtain ⟨g, hg, hgt⟩ := mem_matrixLieAlgebra_iff.mp X.property t
  have hstar : star (g : Matrix n n 𝕜) = NormedSpace.exp (t • (-(X : Matrix n n 𝕜))) := by
    rw [hgt, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      Matrix.conjTranspose_smul, conjTranspose_eq_neg_of_mem_matrixLieAlgebra X.property,
          star_trivial]
  rw [neg_neg, ← hstar, ← hgt]
  have hY : (g : Matrix n n 𝕜) * Y * star (g : Matrix n n 𝕜) =
      (G.matrixAdjointRepresentation ⟨g, hg⟩ Y : Matrix n n 𝕜) := by simp
  have hZ : star (g : Matrix n n 𝕜) * Z * g =
      (G.matrixAdjointRepresentation ⟨g, hg⟩⁻¹ Z : Matrix n n 𝕜) := by simp
  have h := (TauCeti.Representation.isInvariantForm_iff.mp hB) ⟨g, hg⟩⁻¹
    (G.matrixAdjointRepresentation ⟨g, hg⟩ Y) Z
  rw [Representation.inv_self_apply] at h
  rw [hY, hZ, hP, hP, h]

/-- **An `Ad`-invariant form is `ad`-invariant.** If a bilinear form on the Lie algebra of a closed
subgroup `G` of `U(n)` is invariant under every `Ad(g)`, `g ∈ G`, then every `ad(X)` is skew for it:
`B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆`. -/
theorem lieInvariant_of_isInvariantForm {B : LinearMap.BilinForm ℝ G.matrixLieAlgebra}
    (hB : TauCeti.Representation.IsInvariantForm G.matrixAdjointRepresentation B) :
    B.lieInvariant G.matrixLieAlgebra := by
  intro X Y Z
  -- Extend `B` to the ambient matrices through a linear retraction `P` onto the Lie algebra, and
  -- differentiate `B (Ad(exp (t X)) Y) Z = B Y (Ad(exp (-t X)) Z)` at `t = 0`.
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
    (G.matrixLieAlgebra.incl : G.matrixLieAlgebra →ₗ[ℝ] Matrix n n 𝕜)
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hPincl (W : G.matrixLieAlgebra) : P W = W := LinearMap.congr_fun hP W
  have hX : HasDerivAt (fun t : ℝ ↦ (B.flip Z ∘ₗ P) (NormedSpace.exp (t • (X : Matrix n n 𝕜)) *
        Y * NormedSpace.exp (t • (-(X : Matrix n n 𝕜)))))
      ((B.flip Z ∘ₗ P) ((X : Matrix n n 𝕜) * Y - Y * X)) 0 :=
    hasDerivAt_linearMap_exp_mul_mul_exp_neg _ _ _
  have hnegX : HasDerivAt (fun t : ℝ ↦ (B Y ∘ₗ P) (NormedSpace.exp (t • (-(X : Matrix n n 𝕜))) *
        Z * NormedSpace.exp (t • (-(-(X : Matrix n n 𝕜))))))
      ((B Y ∘ₗ P) (-(X : Matrix n n 𝕜) * Z - Z * -X)) 0 :=
    hasDerivAt_linearMap_exp_mul_mul_exp_neg _ _ _
  simp only [LinearMap.comp_apply, LinearMap.BilinForm.flip_apply,
    form_exp_mul_mul_exp_neg_eq hB hPincl] at hX hnegX
  have h := hX.unique hnegX
  have e₁ : (X : Matrix n n 𝕜) * Y - Y * X = ((⁅X, Y⁆ : G.matrixLieAlgebra) : Matrix n n 𝕜) := by
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
  have e₂ : -(X : Matrix n n 𝕜) * Z - Z * -X = ((-⁅X, Z⁆ : G.matrixLieAlgebra) : Matrix n n 𝕜) := by
    simp only [NegMemClass.coe_neg, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    noncomm_ring
  rw [e₁, e₂, hPincl, hPincl, map_neg] at h
  exact h

variable (G) in
/-- The trace form `⟨X, Y⟩ = -Re tr (X Y)` on the Lie algebra of a closed subgroup of `U(n)`. On
skew-Hermitian matrices it is the real part of the Frobenius inner product `tr (Xᴴ Y)`. -/
def matrixTraceForm : LinearMap.BilinForm ℝ G.matrixLieAlgebra :=
  LinearMap.mk₂ ℝ (fun X Y ↦ -RCLike.re ((X : Matrix n n 𝕜) * Y).trace)
    (fun X X' Y ↦ by simp [add_mul]; ring)
    (fun c X Y ↦ by simp [RCLike.smul_re])
    (fun X Y Y' ↦ by simp [mul_add]; ring)
    (fun c X Y ↦ by simp [RCLike.smul_re])

/-- The trace form is `-Re tr (X Y)`. -/
@[simp]
theorem matrixTraceForm_apply (X Y : G.matrixLieAlgebra) :
    G.matrixTraceForm X Y = -RCLike.re ((X : Matrix n n 𝕜) * Y).trace :=
  (rfl)

/-- For the trace form, `-tr (X * Y)` is real and coincides with the trace form embedded in `𝕜`. -/
theorem neg_trace_mul_eq_matrixTraceForm (X Y : G.matrixLieAlgebra) :
    -((X : Matrix n n 𝕜) * (Y : Matrix n n 𝕜)).trace = algebraMap ℝ 𝕜 (G.matrixTraceForm X Y) := by
  apply RCLike.ext
  · simp only [map_neg, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
    exact (matrixTraceForm_apply (G := G) X Y).symm
  · have him := Matrix.im_trace_mul_eq_zero_of_conjTranspose_eq_neg
      (conjTranspose_eq_neg_of_mem_matrixLieAlgebra X.property)
      (conjTranspose_eq_neg_of_mem_matrixLieAlgebra Y.property)
    simpa using him

section

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- The trace form on the Lie algebra is the restriction of the real Frobenius inner product. -/
theorem matrixTraceForm_eq_frobenius_real_inner (X Y : G.matrixLieAlgebra) :
    G.matrixTraceForm X Y = ⟪(X : Matrix n n 𝕜), (Y : Matrix n n 𝕜)⟫_ℝ := by
  rw [matrixTraceForm_apply, Matrix.frobenius_real_inner_eq_neg_re_trace_mul_of_conjTranspose_eq_neg
    (conjTranspose_eq_neg_of_mem_matrixLieAlgebra X.property)]

/-- The trace form is symmetric. -/
theorem isSymm_matrixTraceForm : G.matrixTraceForm.IsSymm :=
  ⟨fun X Y ↦ by simpa only [matrixTraceForm_eq_frobenius_real_inner] using real_inner_comm _ _⟩

/-- The trace form of an element with itself is the sum of the squared norms of its entries. -/
theorem matrixTraceForm_self (X : G.matrixLieAlgebra) :
    G.matrixTraceForm X X = ∑ i, ∑ j, ‖(X : Matrix n n 𝕜) i j‖ ^ 2 := by
  rw [matrixTraceForm_eq_frobenius_real_inner, real_inner_self_eq_norm_sq,
    Matrix.frobenius_norm_sq_eq_sum_norm_sq]

/-- The trace form is positive definite. -/
theorem posDef_matrixTraceForm : G.matrixTraceForm.toQuadraticMap.PosDef := by
  intro X hX
  rw [LinearMap.BilinMap.toQuadraticMap_apply, matrixTraceForm_eq_frobenius_real_inner,
    real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h ↦ hX (Subtype.ext h)))

/-- The trace form is invariant under the adjoint action of `G`. -/
theorem isInvariantForm_matrixTraceForm :
    TauCeti.Representation.IsInvariantForm G.matrixAdjointRepresentation G.matrixTraceForm := by
  refine TauCeti.Representation.isInvariantForm_iff.mpr fun g X Y ↦ ?_
  simpa only [matrixTraceForm_eq_frobenius_real_inner, coe_matrixAdjointRepresentation_apply,
    Matrix.star_eq_conjTranspose] using
    Matrix.UnitaryGroup.frobenius_real_inner_conj (g : Matrix.unitaryGroup n 𝕜)
      (X : Matrix n n 𝕜) (Y : Matrix n n 𝕜)

end

section FromBlocks

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The exponential line of a block-diagonal matrix is block diagonal. -/
private theorem exp_smul_fromBlocks_zero (t : ℝ) (A : Matrix n n 𝕜) (D : Matrix m m 𝕜) :
    NormedSpace.exp (t • Matrix.fromBlocks A 0 0 D) =
      Matrix.fromBlocks (NormedSpace.exp (t • A)) 0 0 (NormedSpace.exp (t • D)) := by
  rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]
  exact Matrix.exp_fromBlocks_diagonal _ _

variable {G₁ : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {G₂ : ClosedSubgroup (Matrix.unitaryGroup m 𝕜)}

/-- **The Lie algebra of a block-diagonal product** consists of the block-diagonal matrices
`diag(X₁, X₂)` with `X₁` in the Lie algebra of `G₁` and `X₂` in that of `G₂`. -/
theorem mem_matrixLieAlgebra_fromBlocksProd_iff {X : Matrix (n ⊕ m) (n ⊕ m) 𝕜} :
    X ∈ (G₁.fromBlocksProd G₂).matrixLieAlgebra ↔
      X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 ∧ X.toBlocks₁₁ ∈ G₁.matrixLieAlgebra ∧
        X.toBlocks₂₂ ∈ G₂.matrixLieAlgebra := by
  constructor
  · intro hX
    have hexp (t : ℝ) : ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂,
        NormedSpace.exp (t • X) =
          Matrix.fromBlocks (g₁ : Matrix n n 𝕜) 0 0 (g₂ : Matrix m m 𝕜) := by
      obtain ⟨g, hg, hgt⟩ := mem_matrixLieAlgebra_iff.mp hX t
      obtain ⟨g₁, h₁, g₂, h₂, hg'⟩ := mem_fromBlocksProd_iff.mp hg
      exact ⟨g₁, h₁, g₂, h₂, hgt.symm.trans hg'⟩
    -- The off-diagonal entries of `exp (t • X)` vanish for every `t`, hence so do those of `X`.
    have hoff : X.toBlocks₁₂ = 0 ∧ X.toBlocks₂₁ = 0 := by
      refine ⟨?_, ?_⟩ <;>
      · refine Matrix.ext fun i j ↦
          Matrix.apply_eq_zero_of_forall_exp_smul_apply_eq_zero (𝕂 := ℝ) fun t ↦ ?_
        obtain ⟨g₁, -, g₂, -, he⟩ := hexp t
        simp [he]
    have hdiag (t : ℝ) : ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂,
        (g₁ : Matrix n n 𝕜) = NormedSpace.exp (t • X.toBlocks₁₁) ∧
        (g₂ : Matrix m m 𝕜) = NormedSpace.exp (t • X.toBlocks₂₂) := by
      obtain ⟨g₁, h₁, g₂, h₂, he⟩ := hexp t
      rw [Matrix.eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero hoff.1 hoff.2,
        exp_smul_fromBlocks_zero, Matrix.fromBlocks_inj] at he
      exact ⟨g₁, h₁, g₂, h₂, he.1.symm, he.2.2.2.symm⟩
    rw [mem_matrixLieAlgebra_iff, mem_matrixLieAlgebra_iff]
    refine ⟨hoff.1, hoff.2, fun t ↦ ?_, fun t ↦ ?_⟩
    · obtain ⟨g₁, h₁, -, -, he, -⟩ := hdiag t
      exact ⟨g₁, h₁, he⟩
    · obtain ⟨-, -, g₂, h₂, -, he⟩ := hdiag t
      exact ⟨g₂, h₂, he⟩
  · rintro ⟨h₁₂, h₂₁, h₁, h₂⟩
    rw [mem_matrixLieAlgebra_iff] at h₁ h₂ ⊢
    intro t
    obtain ⟨g₁, hg₁, hg₁t⟩ := h₁ t
    obtain ⟨g₂, hg₂, hg₂t⟩ := h₂ t
    refine ⟨_, sum_mem_fromBlocksProd hg₁ hg₂, ?_⟩
    rw [Matrix.UnitaryGroup.coe_sum, ← Matrix.fromBlocks_toBlocks X, h₁₂, h₂₁,
      exp_smul_fromBlocks_zero, hg₁t, hg₂t]

/-- The block-diagonal matrix `diag(X₁, X₂)` lies in the Lie algebra of the product. -/
theorem fromBlocks_mem_matrixLieAlgebra_fromBlocksProd {X₁ X₂}
    (h₁ : X₁ ∈ G₁.matrixLieAlgebra) (h₂ : X₂ ∈ G₂.matrixLieAlgebra) :
    Matrix.fromBlocks X₁ 0 0 X₂ ∈ (G₁.fromBlocksProd G₂).matrixLieAlgebra :=
  mem_matrixLieAlgebra_fromBlocksProd_iff.mpr ⟨rfl, rfl, h₁, h₂⟩

/-- An element of the Lie algebra of the product is the block-diagonal matrix of its diagonal
blocks. -/
theorem eq_fromBlocks_of_mem_matrixLieAlgebra_fromBlocksProd {X : Matrix (n ⊕ m) (n ⊕ m) 𝕜}
    (hX : X ∈ (G₁.fromBlocksProd G₂).matrixLieAlgebra) :
    X = Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂ := by
  obtain ⟨h₁₂, h₂₁, -, -⟩ := mem_matrixLieAlgebra_fromBlocksProd_iff.mp hX
  exact Matrix.eq_fromBlocks_of_toBlocks₁₂_eq_zero_of_toBlocks₂₁_eq_zero h₁₂ h₂₁

variable (G₁ G₂) in
/-- The Lie algebra of the block-diagonal product `G₁ × G₂` is the product of the Lie algebras,
through `diag(X₁, X₂) ↦ (X₁, X₂)`. -/
def matrixLieAlgebraFromBlocksProdEquiv :
    (G₁.fromBlocksProd G₂).matrixLieAlgebra ≃ₗ⁅ℝ⁆ G₁.matrixLieAlgebra × G₂.matrixLieAlgebra where
  toFun X := (⟨(X : Matrix (n ⊕ m) (n ⊕ m) 𝕜).toBlocks₁₁,
      (mem_matrixLieAlgebra_fromBlocksProd_iff.mp X.property).2.2.1⟩,
    ⟨(X : Matrix (n ⊕ m) (n ⊕ m) 𝕜).toBlocks₂₂,
      (mem_matrixLieAlgebra_fromBlocksProd_iff.mp X.property).2.2.2⟩)
  invFun X := ⟨Matrix.fromBlocks X.1 0 0 X.2,
    fromBlocks_mem_matrixLieAlgebra_fromBlocksProd X.1.property X.2.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {X Y} := by
    have hX := eq_fromBlocks_of_mem_matrixLieAlgebra_fromBlocksProd X.property
    have hY := eq_fromBlocks_of_mem_matrixLieAlgebra_fromBlocksProd Y.property
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
    · simp only [LieAlgebra.Prod.bracket_apply, LieSubalgebra.coe_bracket,
        LieRing.of_associative_ring_bracket]
      rw [hX, hY, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext i j
      simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂]
  left_inv X := Subtype.ext (eq_fromBlocks_of_mem_matrixLieAlgebra_fromBlocksProd X.property).symm
  right_inv _ := rfl

/-- The first component of the equivalence is the upper-left block. -/
@[simp]
theorem coe_matrixLieAlgebraFromBlocksProdEquiv_fst_apply
    (X : (G₁.fromBlocksProd G₂).matrixLieAlgebra) :
    ((G₁.matrixLieAlgebraFromBlocksProdEquiv G₂ X).1 : Matrix n n 𝕜) =
      (X : Matrix (n ⊕ m) (n ⊕ m) 𝕜).toBlocks₁₁ :=
  (rfl)

/-- The second component of the equivalence is the lower-right block. -/
@[simp]
theorem coe_matrixLieAlgebraFromBlocksProdEquiv_snd_apply
    (X : (G₁.fromBlocksProd G₂).matrixLieAlgebra) :
    ((G₁.matrixLieAlgebraFromBlocksProdEquiv G₂ X).2 : Matrix m m 𝕜) =
      (X : Matrix (n ⊕ m) (n ⊕ m) 𝕜).toBlocks₂₂ :=
  (rfl)

/-- The inverse equivalence is the block-diagonal matrix `diag(X₁, X₂)`. -/
@[simp]
theorem coe_matrixLieAlgebraFromBlocksProdEquiv_symm_apply
    (X : G₁.matrixLieAlgebra × G₂.matrixLieAlgebra) :
    ((G₁.matrixLieAlgebraFromBlocksProdEquiv G₂).symm X : Matrix (n ⊕ m) (n ⊕ m) 𝕜) =
      Matrix.fromBlocks (X.1 : Matrix n n 𝕜) 0 0 (X.2 : Matrix m m 𝕜) :=
  (rfl)

/-- The adjoint action of `diag(g₁, g₂)` acts on the blocks of the Lie algebra of the product by
the adjoint actions of `g₁` and `g₂`. -/
theorem matrixLieAlgebraFromBlocksProdEquiv_matrixAdjointRepresentation {g₁ g₂}
    (h₁ : g₁ ∈ G₁) (h₂ : g₂ ∈ G₂) (X : (G₁.fromBlocksProd G₂).matrixLieAlgebra) :
    G₁.matrixLieAlgebraFromBlocksProdEquiv G₂
        ((G₁.fromBlocksProd G₂).matrixAdjointRepresentation
          ⟨_, sum_mem_fromBlocksProd h₁ h₂⟩ X) =
      (G₁.matrixAdjointRepresentation ⟨g₁, h₁⟩ (G₁.matrixLieAlgebraFromBlocksProdEquiv G₂ X).1,
        G₂.matrixAdjointRepresentation ⟨g₂, h₂⟩
          (G₁.matrixLieAlgebraFromBlocksProdEquiv G₂ X).2) := by
  have hX := eq_fromBlocks_of_mem_matrixLieAlgebra_fromBlocksProd X.property
  ext1 <;> ext1 <;>
  simp only [coe_matrixLieAlgebraFromBlocksProdEquiv_fst_apply,
    coe_matrixLieAlgebraFromBlocksProdEquiv_snd_apply, coe_matrixAdjointRepresentation_apply,
    Matrix.UnitaryGroup.coe_sum] <;>
  rw [hX, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] <;>
  simp [Matrix.star_eq_conjTranspose]

end FromBlocks

section Unique

/-- A matrix over a singleton index type `[Unique n]` lies in the Lie algebra of `U(n)` iff its
diagonal entry has real part `0`. -/
theorem mem_matrixLieAlgebra_unitaryGroup_iff_of_unique [Unique n] (X : Matrix n n 𝕜) :
    X ∈ (unitaryGroup n 𝕜).matrixLieAlgebra ↔ RCLike.re (X default default) = 0 := by
  rw [mem_matrixLieAlgebra_unitaryGroup_iff]
  refine ⟨fun h ↦ Matrix.re_apply_self_eq_zero_of_conjTranspose_eq_neg h default, fun hre ↦ ?_⟩
  ext i j
  rw [Subsingleton.elim i default, Subsingleton.elim j default]
  apply RCLike.ext <;> simp [hre]

end Unique

section Commutative

variable [IsMulCommutative G]

/-- In a commutative closed subgroup of `U(n)`, every element commutes with the Lie algebra, since
it commutes with the exponential lines. -/
private theorem commute_coe_of_isMulCommutative (g : G) (X : G.matrixLieAlgebra) :
    Commute (g : Matrix n n 𝕜) X :=
  commute_of_forall_commute_exp_smul fun t ↦ by
    simpa only [Commute, SemiconjBy, MulMemClass.coe_mul, coe_exp, SetLike.val_smul] using
      congrArg (fun a : G ↦ ((a : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜))
        (mul_comm' g (G.exp (t • X)))

/-- The adjoint representation of a commutative closed subgroup of `U(n)` is trivial. -/
@[simp]
theorem matrixAdjointRepresentation_eq_id_of_isMulCommutative (g : G) :
    G.matrixAdjointRepresentation g = LinearMap.id := by
  ext1 X; ext1
  rw [coe_matrixAdjointRepresentation_apply, (commute_coe_of_isMulCommutative g X).eq, mul_assoc,
    Unitary.mul_star_self_of_mem g.val.property, mul_one, LinearMap.id_apply]

/-- The Lie algebra of a commutative closed subgroup of `U(n)` is abelian. -/
instance isLieAbelian_matrixLieAlgebra : IsLieAbelian G.matrixLieAlgebra where
  trivial X Y := by
    have h : Commute (Y : Matrix n n 𝕜) X := commute_of_forall_commute_exp_smul fun t ↦ by
      simpa only [coe_exp, SetLike.val_smul] using
        (commute_coe_of_isMulCommutative (G.exp (t • X)) Y).symm
    exact Subtype.ext (by simp [LieRing.of_associative_ring_bracket, h.eq])

end Commutative

section Reindex

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A matrix lies in the Lie algebra of
`(Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G` iff its inverse
reindexing lies in the Lie algebra of `G`. -/
@[simp]
theorem mem_matrixLieAlgebra_reindex_iff (e : n ≃ m) {Y : Matrix m m 𝕜} :
    Y ∈ ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G).matrixLieAlgebra ↔
      Matrix.reindex e.symm e.symm Y ∈ G.matrixLieAlgebra := by
  rw [mem_matrixLieAlgebra_iff, mem_matrixLieAlgebra_iff]
  refine forall_congr' fun t ↦ ?_
  have hsmul : Matrix.reindex e.symm e.symm (t • Y) = t • Matrix.reindex e.symm e.symm Y :=
    (Matrix.reindexLinearEquiv ℝ 𝕜 e.symm e.symm).map_smul t Y
  constructor
  · rintro ⟨V, hV, hEq⟩
    refine ⟨Matrix.unitaryReindexContinuousMulEquiv 𝕜 e.symm V, ?_, ?_⟩
    · simpa [Matrix.symm_unitaryReindexContinuousMulEquiv] using
        (ContinuousMulEquiv.mem_closedSubgroupOrderIso
          (Matrix.unitaryReindexContinuousMulEquiv 𝕜 e) G).mp hV
    · rw [Matrix.coe_unitaryReindexContinuousMulEquiv_apply, hEq, ← Matrix.exp_reindex, hsmul]
  · rintro ⟨U, hU, hEq⟩
    refine ⟨Matrix.unitaryReindexContinuousMulEquiv 𝕜 e U,
      (ContinuousMulEquiv.apply_mem_closedSubgroupOrderIso
        (Matrix.unitaryReindexContinuousMulEquiv 𝕜 e) G).mpr hU, ?_⟩
    rw [Matrix.coe_unitaryReindexContinuousMulEquiv_apply, hEq, ← Matrix.exp_reindex]
    congr 1
    exact ((Matrix.reindexLinearEquiv ℝ 𝕜 e e).map_smul t
      (Matrix.reindex e.symm e.symm Y)).trans (by simp [Matrix.reindexLinearEquiv])

variable (G) in
/-- Reindexing along a bijection `e : n ≃ m` induces a Lie-algebra isomorphism
from `G.matrixLieAlgebra` to the Lie algebra of
`(Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G`. -/
def matrixLieAlgebraReindexEquiv (e : n ≃ m) :
    G.matrixLieAlgebra ≃ₗ⁅ℝ⁆
      ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G).matrixLieAlgebra :=
  (Matrix.reindexAlgEquiv ℝ 𝕜 e).toLieEquiv.ofSubalgebras G.matrixLieAlgebra
    ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G).matrixLieAlgebra (by
      ext Y; simp only [LieSubalgebra.mem_map, mem_matrixLieAlgebra_reindex_iff]
      exact ⟨fun ⟨X, hX, h⟩ ↦ by simpa [Matrix.reindex_apply, ← h] using hX,
        fun hY ↦ ⟨Matrix.reindex e.symm e.symm Y, hY, by simp [Matrix.reindex_apply]⟩⟩)

/-- The forward map of `matrixLieAlgebraReindexEquiv` reindexes the underlying matrix by `e`. -/
@[simp]
theorem coe_matrixLieAlgebraReindexEquiv_apply (e : n ≃ m) (X : G.matrixLieAlgebra) :
    ((G.matrixLieAlgebraReindexEquiv e X :
      ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso G).matrixLieAlgebra) :
        Matrix m m 𝕜) = Matrix.reindex e e (X : Matrix n n 𝕜) := by
  simp [matrixLieAlgebraReindexEquiv]

/-- The inverse map of `matrixLieAlgebraReindexEquiv` reindexes the underlying matrix by
`e.symm`. -/
@[simp]
theorem coe_matrixLieAlgebraReindexEquiv_symm_apply (e : n ≃ m)
    (Y : ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso
      G).matrixLieAlgebra) :
    (((G.matrixLieAlgebraReindexEquiv e).symm Y : G.matrixLieAlgebra) : Matrix n n 𝕜) =
      Matrix.reindex e.symm e.symm (Y : Matrix m m 𝕜) := by
  simp [matrixLieAlgebraReindexEquiv]

/-- Inverse reindexing intertwines the adjoint action of the reindexed subgroup with that of
`G`. -/
theorem matrixLieAlgebraReindexEquiv_symm_matrixAdjointRepresentation (e : n ≃ m)
    {g : Matrix.unitaryGroup n 𝕜} (hg : g ∈ G)
    (Y : ((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso
      G).matrixLieAlgebra) :
    (G.matrixLieAlgebraReindexEquiv e).symm
        (((Matrix.unitaryReindexContinuousMulEquiv 𝕜 e).closedSubgroupOrderIso
            G).matrixAdjointRepresentation
          ⟨Matrix.unitaryReindexContinuousMulEquiv 𝕜 e g,
            (ContinuousMulEquiv.apply_mem_closedSubgroupOrderIso
              (Matrix.unitaryReindexContinuousMulEquiv 𝕜 e) G).mpr hg⟩ Y) =
      G.matrixAdjointRepresentation ⟨g, hg⟩ ((G.matrixLieAlgebraReindexEquiv e).symm Y) := by
  ext1
  simp only [coe_matrixLieAlgebraReindexEquiv_symm_apply, coe_matrixAdjointRepresentation_apply,
    Matrix.coe_unitaryReindexContinuousMulEquiv_apply,
    ← Matrix.coe_reindexStarAlgEquiv (R := ℕ) (A := 𝕜) e.symm, map_mul, map_mul, map_star]
  simp [Matrix.coe_reindexStarAlgEquiv]

end Reindex

end ClosedSubgroup
