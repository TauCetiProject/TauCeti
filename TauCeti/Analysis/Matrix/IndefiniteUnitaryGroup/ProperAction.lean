/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HomogeneousSpace
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Algebra.GroupAction.Cocompact.Basic
import TauCeti.Topology.Algebra.ProperAction.Slice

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
* `finite_stabilizer_ball`: the stabilizers of the points in a discrete subgroup are finite.
* `isCancelSMul_ball_of_isMulTorsionFree`: a torsion-free discrete subgroup acts freely.
* `exists_isOpen_stabilizer_invariant_ball`: precisely invariant neighbourhoods.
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

/-- The unit ball is locally compact, being open in a finite-dimensional space. -/
instance instLocallyCompactSpaceBall : LocallyCompactSpace (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  isOpen_ball.locallyCompactSpace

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

/-- **The stabilizer of a point of the ball in a discrete subgroup is finite.** -/
instance finite_stabilizer_ball [DiscreteTopology Γ] (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    Finite (stabilizer Γ w) :=
  ProperlyDiscontinuousSMul.finite_stabilizer w

/-- **A torsion-free discrete subgroup of `PU(1, q)` acts freely on the open unit ball.** -/
instance isCancelSMul_ball_of_isMulTorsionFree [DiscreteTopology Γ] [IsMulTorsionFree Γ] :
    IsCancelSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :=
  ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree

/-- The stabilizers of the points of the ball in a torsion-free discrete subgroup are trivial. -/
theorem stabilizer_ball_eq_bot [DiscreteTopology Γ] [IsMulTorsionFree Γ]
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) : stabilizer Γ w = ⊥ :=
  isCancelSMul_iff_stabilizer_eq_bot.1 inferInstance w

/-- **Precisely invariant neighbourhoods.** Let `Γ` be a discrete subgroup of `PU(1, q)`. Every
neighbourhood `V` of a point `w` of the ball contains an open neighbourhood `U` of `w` which the
elements of the stabilizer `Γ_w` map onto itself and the other elements of `Γ` map to a set
disjoint from it. -/
theorem exists_isOpen_stabilizer_invariant_ball [DiscreteTopology Γ]
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) {V : Set (ball (0 : EuclideanSpace 𝕜 q) 1)}
    (hV : V ∈ 𝓝 w) :
    ∃ U ⊆ V, IsOpen U ∧ w ∈ U ∧ (∀ γ ∈ stabilizer Γ w, (γ • ·) '' U = U) ∧
      ∀ γ ∉ stabilizer Γ w, Disjoint ((γ • ·) '' U) U := by
  have : ProperSMul Γ (ball (0 : EuclideanSpace 𝕜 q) 1) :=
    properlyDiscontinuousSMul_iff_properSMul.1 inferInstance
  obtain ⟨U, hUo, hwU, hUV, hU⟩ := ProperSMul.exists_slice Γ w hV
  refine ⟨U, hUV, hUo, hwU, fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
  · refine Subset.antisymm ?_ fun x hx ↦
      ⟨γ⁻¹ • x, U.smul_mem ⟨γ⁻¹, inv_mem hγ⟩ hx, smul_inv_smul γ x⟩
    rintro _ ⟨x, hx, rfl⟩
    exact U.smul_mem ⟨γ, hγ⟩ hx
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hx'
    exact hγ (hU γ x hx hx')

/-- **Cocompactness on the ball**: for a subgroup `Γ` of `G = PU(1, q)`, the coset space `G ⧸ Γ` is
compact exactly when the orbit space `Γ \ B` of the open unit ball `B` is compact. -/
theorem compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball :
    CompactSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ Γ) ↔
      CompactSpace (orbitRel.Quotient Γ (ball (0 : EuclideanSpace 𝕜 q) 1)) :=
  compactSpace_quotient_iff_compactSpace_orbitRelQuotient isProperMap_smul_origin
    surjective_smul_origin Γ

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
