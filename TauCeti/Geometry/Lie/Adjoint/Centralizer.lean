/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula

/-!
# The centralizer in a Lie group of a set of the Lie algebra

For a set `S` of elements of the Lie algebra `𝔤` of a Lie group `G`, the subgroup
`Z_G(S) = {g ∈ G | Ad_g X = X for all X ∈ S}` is closed, and its Lie algebra is the centralizer
`{Z ∈ 𝔤 | [Z, X] = 0 for all X ∈ S}` of `S`. It is the intersection of the stabilizers of the
elements of `S` under the adjoint representation (`TauCeti.Lie.adjointCentralizer_eq_iInf`).

## Main definitions

* `TauCeti.Lie.adjointCentralizer`: the subgroup `Z_G(S)`.

## Main results

* `TauCeti.Lie.isClosed_adjointCentralizer`: `Z_G(S)` is closed.
* `TauCeti.Lie.mem_lieSubalgebraOfSubgroup_adjointCentralizer`: the Lie algebra of `Z_G(S)` is the
  centralizer of `S`.
* `TauCeti.Lie.mem_lieSubalgebraOfSubgroup_inf_adjointCentralizer`: the Lie algebra of
  `K ∩ Z_G(S)`, for a closed subgroup `K`.
* `TauCeti.Lie.Ad_mem_restrictedRootSpace`: the centralizer of a subspace `𝔞` preserves the
  restricted root spaces of `𝔞`.
* `TauCeti.Lie.toSubmodule_lieSubalgebraOfSubgroup_adjointCentralizer`: the Lie algebra of `Z_G(𝔞)`
  is the restricted root space of `0`.
-/

public noncomputable section

open scoped ContDiff Manifold

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The centralizer in `G` of a set `S` of the Lie algebra**: the subgroup
`Z_G(S) = {g ∈ G | Ad_g X = X for all X ∈ S}`, the preimage under `Ad` of the subgroup of the linear
automorphisms of `𝔤` which fix every element of `S`. -/
def adjointCentralizer (S : Set (LeftInvariantDerivation I G)) : Subgroup G :=
  (fixingSubgroup (LeftInvariantDerivation I G ≃ₗ[ℝ] LeftInvariantDerivation I G) S).comap
    (LieEquiv.toLinearEquivMonoidHom.comp (Ad (I := I)))

variable {S T : Set (LeftInvariantDerivation I G)} {g : G}

@[simp]
theorem mem_adjointCentralizer : g ∈ adjointCentralizer S ↔ ∀ X ∈ S, Ad (I := I) g X = X := by
  simp only [adjointCentralizer, Subgroup.mem_comap, mem_fixingSubgroup_iff, MonoidHom.comp_apply,
    LieEquiv.toLinearEquivMonoidHom_apply, LinearEquiv.smul_def, LieEquiv.coe_toLinearEquiv]

/-- A larger set has a smaller centralizer. -/
theorem adjointCentralizer_anti (h : S ⊆ T) : adjointCentralizer T ≤ adjointCentralizer S :=
  Subgroup.comap_mono (fixingSubgroup_antitone _ _ h)

variable [T2Space G]

/-- The centralizer of `S` is the intersection of the stabilizers of the elements of `S` under the
adjoint representation. -/
theorem adjointCentralizer_eq_iInf (S : Set (LeftInvariantDerivation I G)) :
    adjointCentralizer S = ⨅ X ∈ S,
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer X := by
  ext g
  simp only [mem_adjointCentralizer, Subgroup.mem_iInf,
    mem_stabilizer_continuousAdjointRepresentation_iff]

/-- The centralizer of one element is its stabilizer under the adjoint representation. -/
theorem adjointCentralizer_singleton (Y : LeftInvariantDerivation I G) :
    adjointCentralizer {Y} =
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation.stabilizer Y := by
  rw [adjointCentralizer_eq_iInf, iInf_singleton]

/-- **The centralizer of a set of the Lie algebra is a closed subgroup.** -/
theorem isClosed_adjointCentralizer (S : Set (LeftInvariantDerivation I G)) :
    IsClosed (adjointCentralizer S : Set G) := by
  simp only [adjointCentralizer_eq_iInf, Subgroup.coe_iInf]
  exact isClosed_biInter fun X _ ↦ isClosed_stabilizer_continuousAdjointRepresentation X

/-- **The Lie algebra of `Z_G(S)`** is the centralizer of `S` in the Lie algebra of `G`. -/
@[simp]
theorem mem_lieSubalgebraOfSubgroup_adjointCentralizer {Z : LeftInvariantDerivation I G} :
    Z ∈ lieSubalgebraOfSubgroup (I := I) (adjointCentralizer S) ↔ ∀ X ∈ S, ⁅Z, X⁆ = 0 := by
  simp only [mem_lieSubalgebraOfSubgroup (isClosed_adjointCentralizer S), mem_adjointCentralizer,
    ← Ad_lieExp_smul_apply_eq_self_iff]
  exact ⟨fun h X hX s ↦ h s X hX, fun h s X hX ↦ h X hX s⟩

/-- **The Lie algebra of `Z_K(S) = K ∩ Z_G(S)`**, for a closed subgroup `K`, consists of the
elements of the Lie algebra of `K` which commute with `S`. -/
theorem mem_lieSubalgebraOfSubgroup_inf_adjointCentralizer {K : Subgroup G}
    (hK : IsClosed (K : Set G)) {Z : LeftInvariantDerivation I G} :
    Z ∈ lieSubalgebraOfSubgroup (I := I) (K ⊓ adjointCentralizer S) ↔
      Z ∈ lieSubalgebraOfSubgroup (I := I) K ∧ ∀ X ∈ S, ⁅Z, X⁆ = 0 := by
  rw [lieSubalgebraOfSubgroup_inf hK (isClosed_adjointCentralizer S), LieSubalgebra.mem_inf,
    mem_lieSubalgebraOfSubgroup_adjointCentralizer]

/-! ### The centralizer of a subspace and its restricted root spaces -/

omit [T2Space G] in
/-- **The centralizer of a subspace `𝔞` preserves each restricted root space of `𝔞`** under `Ad`. -/
theorem Ad_mem_restrictedRootSpace {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)} {g : G}
    (hg : g ∈ adjointCentralizer (𝔞 : Set (LeftInvariantDerivation I G))) {μ : Module.Dual ℝ 𝔞}
    {x : LeftInvariantDerivation I G} (hx : x ∈ 𝔞.restrictedRootSpace μ) :
    Ad (I := I) g x ∈ 𝔞.restrictedRootSpace μ := by
  refine Submodule.mem_restrictedRootSpace.2 fun Y ↦ ?_
  have h := LieEquiv.map_lie (Ad (I := I) g) (Y : LeftInvariantDerivation I G) x
  rw [mem_adjointCentralizer.1 hg Y Y.property, Submodule.mem_restrictedRootSpace.1 hx Y,
    map_smul] at h
  exact h.symm

/-- The Lie algebra of the centralizer of a subspace `𝔞` in `G` is the centralizer `𝔤₀` of `𝔞` in
`𝔤`, the restricted root space of `0`. -/
theorem toSubmodule_lieSubalgebraOfSubgroup_adjointCentralizer
    (𝔞 : Submodule ℝ (LeftInvariantDerivation I G)) :
    (lieSubalgebraOfSubgroup (I := I)
      (adjointCentralizer (𝔞 : Set (LeftInvariantDerivation I G)))).toSubmodule =
        𝔞.restrictedRootSpace 0 := by
  ext X
  rw [LieSubalgebra.mem_toSubmodule, mem_lieSubalgebraOfSubgroup_adjointCentralizer,
    Submodule.mem_restrictedRootSpace_zero]
  refine ⟨fun h Y ↦ ?_, fun h Y hY ↦ ?_⟩
  · rw [← lie_skew, h Y Y.property, neg_zero]
  · rw [← lie_skew, h ⟨Y, hY⟩, neg_zero]

end TauCeti.Lie
