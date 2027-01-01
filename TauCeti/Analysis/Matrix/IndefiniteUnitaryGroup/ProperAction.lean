/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic
import TauCeti.Topology.Algebra.ProperAction.Slice
import TauCeti.Topology.MetricSpace.ProperlyDiscontinuous

/-!
# Discrete subgroups of `PU(1, q)` act properly discontinuously on the ball

Over `𝕜 = ℝ` or `ℂ`, the group `G = PU(1, q)` acts transitively on the open unit ball `B` of
`EuclideanSpace 𝕜 q`, and the stabilizer `K` of the centre is compact. The orbit map `γ ↦ γ • 0`
is the projection `G → G ⧸ K` followed by a homeomorphism `G ⧸ K ≃ₜ B`, so it is proper, and
`G` acts properly on `B`.

It follows that a subgroup `Γ` of `G` acts properly discontinuously on `B` exactly when it is
discrete. The stabilizers of the points in a discrete subgroup are finite, and trivial if `Γ` is
torsion-free. Every point `x` has arbitrarily small open neighbourhoods which are invariant under
the stabilizer `Γ_x` and disjoint from their translates by the other elements of `Γ`. The coset
space `G ⧸ Γ` is compact exactly when the orbit space `Γ \ B` is.

For the invariant metric of `B` (`TauCeti.HyperbolicBall`), only finitely many elements of a
discrete subgroup move a given point a bounded distance. Conversely, a subgroup is discrete if only
finitely many of its elements move some point a distance less than some `r > 0`.

For `q = Fin n` and `𝕜 = ℂ` these are the discrete subgroups of the holomorphic isometry group of
complex hyperbolic space, and for `𝕜 = ℝ` those of the isometry group of real hyperbolic space in
the Klein model.

## Main results

All declarations are in the namespace `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup`.

* `isProperMap_smul_origin`: the orbit map of the centre is proper.
* `instProperSMulBall`: `PU(1, q)` acts properly on the ball.
* `instNoncompactSpace`: `PU(1, q)` is not compact, for nonempty `q`.
* `properlyDiscontinuousSMul_ball_iff_discreteTopology`: a subgroup acts properly discontinuously
  on the ball exactly when it is discrete.
* `instProperlyDiscontinuousSMulBall`: a discrete subgroup acts properly discontinuously, so the
  stabilizers of the points in it are finite, by the instance
  `TauCeti.finite_stabilizer_of_properlyDiscontinuousSMul`.
* `finite_setOf_dist_smul_le`: finitely many elements of a discrete subgroup move a point of the
  ball a bounded distance for the invariant metric.
* `discreteTopology_of_finite_setOf_dist_smul_lt`: a criterion for discreteness.
* `isCancelSMul_ball_of_isMulTorsionFree`: a torsion-free discrete subgroup acts freely.
* `exists_isOpen_image_smul_eq_and_disjoint_ball`: precisely invariant neighbourhoods.
* `compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball`: `G ⧸ Γ` is compact exactly when
  `Γ \ B` is.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, §4.1 and
  Appendix B.
-/

public section

open MulAction Metric Set Topology

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

/-! ### The proper action of `PU(1, q)` -/

/-- **The orbit map of the centre of the ball is proper**: it is the projection of `PU(1, q)` to
its quotient by a compact subgroup, followed by a homeomorphism. -/
theorem isProperMap_smul_origin :
    IsProperMap fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
      γ • (origin : ball (0 : EuclideanSpace 𝕜 q) 1) := by
  have h := (quotientHomeomorphBall 𝕜 q).isProperMap.comp
    (QuotientGroup.isProperMap_mk_of_isCompact isCompact_originStabilizer)
  rwa [show quotientHomeomorphBall 𝕜 q ∘ QuotientGroup.mk = fun γ ↦ γ • origin from
    funext quotientHomeomorphBall_mk] at h

/-- The orbit map of the centre of the ball is surjective. -/
theorem surjective_smul_origin :
    Function.Surjective fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
      γ • (origin : ball (0 : EuclideanSpace 𝕜 q) 1) :=
  MulAction.surjective_smul _ origin

/-- **`PU(1, q)` acts properly on the open unit ball.** -/
instance instProperSMulBall :
    ProperSMul (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  MulAction.properSMul_of_proper_orbitMap isProperMap_smul_origin

/-- For a nonempty index type `q`, the group `PU(1, q)` is not compact: the unit ball, its image
under the orbit map of the centre, is homeomorphic to the whole space. -/
instance instNoncompactSpace [Nonempty q] :
    NoncompactSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) := by
  rw [← not_compactSpace_iff]
  intro
  have : CompactSpace (ball (0 : EuclideanSpace 𝕜 q) 1) :=
    surjective_smul_origin.compactSpace isProperMap_smul_origin.continuous
  let _ := NormedSpace.restrictScalars ℝ 𝕜 (EuclideanSpace 𝕜 q)
  have := Homeomorph.unitBall (E := EuclideanSpace 𝕜 q).symm.compactSpace
  exact not_compactSpace_iff.2 (NormedSpace.noncompactSpace 𝕜 (EuclideanSpace 𝕜 q)) this

/-! ### Discrete subgroups -/

variable (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))

/-- **Discreteness and proper discontinuity**: a subgroup of `PU(1, q)` acts properly
discontinuously on the open unit ball exactly when it is discrete. -/
theorem properlyDiscontinuousSMul_ball_iff_discreteTopology :
    ProperlyDiscontinuousSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) ↔ DiscreteTopology Γ :=
  have : Nonempty (ball (0 : EuclideanSpace 𝕜 q) 1) := ⟨origin⟩
  Γ.properlyDiscontinuousSMul_iff_discreteTopology

/-- A discrete subgroup of `PU(1, q)` acts properly discontinuously on the open unit ball. -/
instance instProperlyDiscontinuousSMulBall [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  (properlyDiscontinuousSMul_ball_iff_discreteTopology Γ).2 ‹_›

/-- A discrete subgroup of `PU(1, q)` acts properly discontinuously on the ball with its invariant
metric. -/
instance instProperlyDiscontinuousSMulHyperbolicBall [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ (HyperbolicBall 𝕜 q) :=
  HyperbolicBall.homeomorphBall.continuous.properlyDiscontinuousSMul fun γ x ↦ by
    simp [Subgroup.smul_def]

/-- Only finitely many elements of a discrete subgroup of `PU(1, q)` move a point of the ball a
bounded distance. -/
theorem finite_setOf_dist_smul_le [DiscreteTopology Γ] (x : HyperbolicBall 𝕜 q) (r : ℝ) :
    {γ | γ ∈ Γ ∧ dist (γ • x) x ≤ r}.Finite :=
  ((ProperlyDiscontinuousSMul.finite_setOf_dist_smul_le (Γ := Γ) x r).image Subtype.val).subset
    fun γ hγ ↦ ⟨⟨γ, hγ.1⟩, hγ.2, rfl⟩

variable {Γ} in
/-- **A criterion for discreteness**: a subgroup of `PU(1, q)` is discrete if only finitely many of
its elements move some point of the ball a distance less than some `r > 0`. The converse is
`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.finite_setOf_dist_smul_le`. -/
theorem discreteTopology_of_finite_setOf_dist_smul_lt (x : HyperbolicBall 𝕜 q) {r : ℝ}
    (hr : 0 < r) (h : {γ | γ ∈ Γ ∧ dist (γ • x) x < r}.Finite) : DiscreteTopology Γ := by
  have hcont : Continuous fun γ : Γ ↦ γ • x := by
    have : Continuous fun γ : Γ ↦ HyperbolicBall.homeomorphBall.symm (γ • x.toBall) := by fun_prop
    exact this.congr fun γ ↦ HyperbolicBall.homeomorphBall.injective (by simp [Subgroup.smul_def])
  exact TauCeti.discreteTopology_of_finite_setOf_dist_smul_lt hcont.continuousAt hr
    ((h.preimage Subtype.val_injective.injOn).subset fun γ hγ ↦ ⟨γ.property, hγ⟩)

/-- **A torsion-free discrete subgroup of `PU(1, q)` acts freely on the open unit ball.** -/
instance isCancelSMul_ball_of_isMulTorsionFree [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCancelSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree

/-- **Precisely invariant neighbourhoods.** Let `Γ` be a discrete subgroup of `PU(1, q)`. Every
neighbourhood `V` of a point `w` of the ball contains an open neighbourhood `U` of `w` which the
elements of the stabilizer `Γ_w` map onto itself and the other elements of `Γ` map to a set
disjoint from it. -/
theorem exists_isOpen_image_smul_eq_and_disjoint_ball [DiscreteTopology Γ]
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) {V : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}
    (hV : V ∈ 𝓝 w) :
    ∃ U ⊆ V, IsOpen U ∧ w ∈ U ∧ (∀ γ ∈ stabilizer Γ w, (γ • ·) '' U = U) ∧
      ∀ γ ∉ stabilizer Γ w, Disjoint ((γ • ·) '' U) U := by
  have : ProperSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :=
    properlyDiscontinuousSMul_iff_properSMul.1 inferInstance
  exact ProperSMul.exists_isOpen_image_smul_eq_and_disjoint Γ w hV

/-- **Cocompactness on the ball**: for a subgroup `Γ` of `G = PU(1, q)`, the coset space `G ⧸ Γ` is
compact exactly when the orbit space `Γ \ B` of the open unit ball `B` is compact. -/
theorem compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball :
    CompactSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ Γ) ↔
      CompactSpace (orbitRel.Quotient Γ (ball (0 : EuclideanSpace 𝕜 q) 1)) :=
  compactSpace_quotient_iff_compactSpace_orbitRelQuotient isProperMap_smul_origin
    surjective_smul_origin Γ

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
