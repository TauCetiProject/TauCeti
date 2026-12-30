/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.CenterProjection
public import TauCeti.GroupTheory.GroupAction.ConjAct
public import TauCeti.Topology.Algebra.PointwiseTopology.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import TauCeti.Analysis.Normed.Module.FiniteDimension.Kernel
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.Topology
import TauCeti.GroupTheory.GroupAction.ConjAct.HomStabilizer
import TauCeti.RepresentationTheory.Invariants

/-!
# The regular locus of a space of representations in a Lie group

Let `G` be a finite-dimensional real Lie group with Lie algebra `𝔤`, whose centre is `𝔷`, and let
`Γ` be a group. A homomorphism `ρ : Γ →* G` makes `𝔤` a representation `Ad ∘ ρ` of `Γ`. Its fixed
vectors `𝔤^ρ` form the Lie algebra of the centralizer of `ρ(Γ)` in `G`. The **regular locus**
(`TauCeti.Lie.homRegularLocus`) is the set of the `ρ` for which every vector fixed by `Ad ∘ ρ` is
central, that is, `𝔤^ρ ≤ 𝔷`.

If `G` is connected then `𝔷 ≤ 𝔤^ρ` for every `ρ`, so the locus is given by the equation `𝔤^ρ = 𝔷`
(`TauCeti.Lie.mem_homRegularLocus_iff_invariants_eq`), or `dim 𝔤^ρ ≤ dim 𝔷`
(`TauCeti.Lie.mem_homRegularLocus_iff_finrank_le`).

For every `G`, connected or not, the locus is open in the topology of pointwise convergence
(`TauCeti.Lie.isOpen_homRegularLocus`): `𝔤^ρ` is cut out by finitely many of the equations
`Ad_{ρ γ} X = X`, the space these cut out at `σ` can only shrink in dimension near `ρ`, and it
contains `𝔤^ρ` when each `σ γ` lies in the component of `ρ γ`, because the identity component acts
trivially on `𝔷`.

If `G` is compact, possibly disconnected, then `𝔤 = 𝔷 ⊕ [𝔤, 𝔤]`, and the locus is given by
`𝔤^ρ ∩ [𝔤, 𝔤] = 0`
(`TauCeti.Lie.mem_homRegularLocus_iff_inf_derivedSeries_eq_bot`). For the holonomy representation of
a flat connection `A` this is the condition `H⁰_A([𝔤, 𝔤]) = 0`. If `𝔤` is abelian every
homomorphism is in the locus (`TauCeti.Lie.homRegularLocus_eq_top`).

The locus is invariant under conjugation by `G`, so it is defined as a `SubMulAction` and `G` acts
on it. It depends only on the image of `ρ` (`TauCeti.Lie.comp_mem_homRegularLocus_iff`).

## Main definitions

* `TauCeti.Lie.homRegularLocus`: the homomorphisms `ρ : Γ →* G` such that every vector fixed by
  `Ad ∘ ρ` is central, as a conjugation-invariant subset of `Γ →* G`.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.3 (the representations with centralizer of minimal dimension).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
-/

public section

noncomputable section

open LieAlgebra Module
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ Γ' : Type*} [Group Γ] [Group Γ'] {ρ : Γ →* G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (I G Γ) in
/-- The **regular locus** of the representations of `Γ` in a Lie group `G`: the homomorphisms
`ρ : Γ →* G` such that every vector of the Lie algebra fixed by `Ad ∘ ρ` is central. It is invariant
under conjugation. -/
def homRegularLocus : SubMulAction (ConjAct G) (Γ →* G) where
  carrier := {ρ | Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ≤
    (center ℝ (GroupLieAlgebra I G)).toSubmodule}
  smul_mem' k ρ hρ X hX := by
    -- With `c` the element of `G` given by `k`, `Ad(c⁻¹) X` is fixed by `Ad ∘ ρ`, so it is central,
    -- and so is `X`.
    have hY : adjointContinuousLinearMap (I := I) (ConjAct.ofConjAct k)⁻¹ X ∈
        center ℝ (GroupLieAlgebra I G) := by
      refine hρ fun γ ↦ ?_
      have h := hX γ
      rw [MonoidHom.comp_apply, adjointRepresentation_apply, MonoidHom.conjAct_smul_apply,
        adjointContinuousLinearMap_mul, adjointContinuousLinearMap_mul] at h
      rw [MonoidHom.comp_apply, adjointRepresentation_apply]
      simpa only [ContinuousLinearMap.comp_apply,
        adjointContinuousLinearMap_inv_adjointContinuousLinearMap] using
        congrArg (adjointContinuousLinearMap (I := I) (ConjAct.ofConjAct k)⁻¹) h
    rw [← tangentAd_apply] at hY
    exact (LieEquiv.apply_mem_center_iff _).1 hY

theorem mem_homRegularLocus_iff :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ≤
        (center ℝ (GroupLieAlgebra I G)).toSubmodule :=
  Iff.rfl

/-- **The regular locus depends only on the image**: precomposition with a surjective homomorphism
preserves and reflects membership. -/
@[simp]
theorem comp_mem_homRegularLocus_iff {α : Γ' →* Γ} (hα : Function.Surjective α) :
    ρ.comp α ∈ homRegularLocus I G Γ' ↔ ρ ∈ homRegularLocus I G Γ := by
  rw [mem_homRegularLocus_iff, mem_homRegularLocus_iff, ← MonoidHom.comp_assoc,
    Representation.invariants_comp_of_surjective _ _ hα]

/-- **If the Lie algebra is abelian, every homomorphism is in the regular locus.** -/
theorem homRegularLocus_eq_top [IsLieAbelian (GroupLieAlgebra I G)] :
    homRegularLocus I G Γ = ⊤ :=
  SetLike.ext fun _ ↦ iff_of_true (mem_homRegularLocus_iff.2 fun X _ ↦
    (LieModule.mem_maxTrivSubmodule _ _ _ X).2 fun Y ↦ trivial_lie_zero _ _ Y X) trivial

section Connected

variable [PreconnectedSpace G]

/-- **For a connected group the regular locus is given by `𝔤^ρ = 𝔷`**, since `𝔷 ≤ 𝔤^ρ` always. -/
theorem mem_homRegularLocus_iff_invariants_eq :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) =
        (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  exact ⟨fun h ↦ h.antisymm (center_le_invariants_adjointRepresentation_comp ρ), fun h ↦ h.le⟩

/-- **For a connected group the regular locus is given by `dim 𝔤^ρ ≤ dim 𝔷`.** -/
theorem mem_homRegularLocus_iff_finrank_le :
    ρ ∈ homRegularLocus I G Γ ↔
      finrank ℝ (Representation.invariants ((adjointRepresentation ℝ I G).comp ρ)) ≤
        finrank ℝ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [mem_homRegularLocus_iff_invariants_eq]
  exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ (Submodule.eq_of_le_of_finrank_le
    (center_le_invariants_adjointRepresentation_comp ρ) h).symm⟩

end Connected

variable (I G Γ) in
/-- **The regular locus is open** in `Hom(Γ, G)` with the topology of pointwise convergence, for
every group `Γ` and every finite-dimensional real Lie group `G`, connected or not. -/
theorem isOpen_homRegularLocus : IsOpen (homRegularLocus I G Γ : Set (Γ →* G)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- For a finite set `s ⊆ Γ`, the vectors fixed by `Ad ∘ σ` lie in the kernel of
  -- `A s σ : X ↦ (Ad_{σ γ} X - X)_{γ ∈ s}`, which depends continuously on `σ`. The Lie algebra
  -- `GroupLieAlgebra I G` is definitionally the model space `E`; `A s σ` is a map on `E`, so that
  -- the normed-space API (`continuous_clm_apply`,
  -- `ContinuousLinearMap.isOpen_setOf_finrank_ker_le`) applies to it.
  let A (s : Finset Γ) (σ : Γ →* G) : E →L[ℝ] (s → E) :=
    .pi fun γ ↦ (show E →L[ℝ] E from adjointContinuousLinearMap (I := I) (σ γ)) - .id ℝ E
  have hA (s : Finset Γ) : Continuous (A s) := by
    refine continuous_clm_apply.2 fun X ↦ continuous_pi fun γ ↦ ?_
    exact (((contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous.comp
      (PointwiseTopology.continuous_eval (γ : Γ))).clm_apply continuous_const).sub continuous_const
  have hK (s : Finset Γ) (σ : Γ →* G) (X : E) :
      X ∈ LinearMap.ker (A s σ).toLinearMap ↔
        ∀ γ ∈ s, adjointContinuousLinearMap (I := I) (σ γ) X = X := by
    simp only [LinearMap.mem_ker, funext_iff, Subtype.forall, Pi.zero_apply]
    exact forall₂_congr fun γ _ ↦ sub_eq_zero
  classical
  refine isOpen_iff_mem_nhds.2 fun ρ hρ ↦ ?_
  -- A finite set `s` cuts out the fixed vectors of `Ad ∘ ρ`, by the descending chain condition.
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    (Set.range fun s : Finset Γ ↦ LinearMap.ker (A s ρ).toLinearMap) ⟨_, ∅, rfl⟩
  have hs : ∀ X ∈ LinearMap.ker (A s ρ).toLinearMap,
      X ∈ (center ℝ (GroupLieAlgebra I G)).toSubmodule := by
    refine fun X hX ↦ hρ fun γ ↦ ?_
    have hle : LinearMap.ker (A (insert γ s) ρ).toLinearMap ≤ LinearMap.ker (A s ρ).toLinearMap :=
      fun Y hY ↦ (hK s ρ Y).2 fun δ hδ ↦ (hK _ ρ Y).1 hY δ (Finset.mem_insert_of_mem hδ)
    exact (adjointRepresentation_apply (ρ γ) X).trans ((hK _ ρ X).1
      ((eq_of_le_of_not_lt hle (hmin _ ⟨_, rfl⟩)).ge hX) γ (Finset.mem_insert_self _ _))
  -- The same kernel of `A s σ`, read back as a subspace of the Lie algebra, to compare it with `𝔷`
  -- and with the vectors fixed by `Ad ∘ σ`.
  let K (σ : Γ →* G) : Submodule ℝ (GroupLieAlgebra I G) :=
    LinearMap.ker (show GroupLieAlgebra I G →ₗ[ℝ] s → E from (A s σ).toLinearMap)
  -- Near `ρ`, each `σ γ` with `γ ∈ s` lies in the component of `ρ γ`, and the kernel at `σ` has
  -- dimension at most that at `ρ`.
  have hU : IsOpen (⋂ γ ∈ s, {σ : Γ →* G | (ρ γ)⁻¹ * σ γ ∈ connectedComponent (1 : G)}) :=
    isOpen_biInter_finset fun γ _ ↦ isOpen_connectedComponent.preimage
      (continuous_const.mul (PointwiseTopology.continuous_eval γ))
  filter_upwards [hU.mem_nhds (Set.mem_iInter₂.2 fun γ _ ↦ by simpa using mem_connectedComponent),
    ((ContinuousLinearMap.isOpen_setOf_finrank_ker_le (finrank ℝ (K ρ))).preimage
      (hA s)).mem_nhds (le_refl (finrank ℝ (K ρ)))] with σ hσU hσ
  -- The kernel at `ρ` is central, so it is fixed by `Ad_{σ γ} = Ad_{ρ γ} Ad_{(ρ γ)⁻¹ σ γ}`.
  have hle : K ρ ≤ K σ := fun X hX ↦ (hK s σ X).2 fun γ hγ ↦ by
    rw [← mul_inv_cancel_left (ρ γ) (σ γ), adjointContinuousLinearMap_mul,
      ContinuousLinearMap.comp_apply,
      adjointContinuousLinearMap_apply_eq_self_of_mem_connectedComponentOfOne
        (Set.mem_iInter₂.1 hσU γ hγ) (hs X hX)]
    exact (hK s ρ X).1 hX γ hγ
  exact fun X hX ↦ hs X <| (Submodule.eq_of_le_of_finrank_le hle hσ).ge <| (hK s σ X).2
    fun γ _ ↦ (adjointRepresentation_apply (σ γ) X).symm.trans (hX γ)

/-- **For a compact group the regular locus is given by `𝔤^ρ ∩ [𝔤, 𝔤] = 0`**: the projection of a
fixed vector onto the centre along the derived algebra is fixed. The group may be disconnected. -/
theorem mem_homRegularLocus_iff_inf_derivedSeries_eq_bot [CompactSpace G] :
    ρ ∈ homRegularLocus I G Γ ↔
      Representation.invariants ((adjointRepresentation ℝ I G).comp ρ) ⊓
        (derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule = ⊥ := by
  have hdisj := (isCompl_center_derivedSeries_one_groupLieAlgebra I G).disjoint
  rw [← LieSubmodule.disjoint_toSubmodule] at hdisj
  refine ⟨fun h ↦ (hdisj.mono_left h).eq_bot, fun h ↦ ?_⟩
  rw [mem_homRegularLocus_iff, invariants_adjointRepresentation_comp_eq_sup, h, sup_bot_eq]
  exact inf_le_right

end TauCeti.Lie
