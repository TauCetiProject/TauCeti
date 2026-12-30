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
import TauCeti.RepresentationTheory.BaseChange.Noetherian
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
(`TauCeti.Lie.isOpen_homRegularLocus`). Let `ρ` be in the locus, so that `𝔤^ρ ≤ 𝔷`. Finitely many
`γ` suffice to cut out `𝔤^ρ` by the equations `Ad_{ρ γ} X = X`. For `σ` near `ρ`, let `W` be the
space cut out by the equations `Ad_{σ γ} X = X` for the same `γ`. It has dimension at most
`dim 𝔤^ρ`. It contains `𝔤^ρ`, because each `σ γ` lies in the component of `ρ γ` and the identity
component acts trivially on `𝔷`. So `𝔤^σ ≤ W = 𝔤^ρ ≤ 𝔷`, and `σ` is in the locus.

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
open scoped ContDiff Manifold TauCeti.PointwiseTopology Topology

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

/-! ### Openness -/

variable (I) in
/-- The map `Ad_g` on the model space `E`, which is definitionally the Lie algebra
`GroupLieAlgebra I G`. In this form the normed-space API applies to it. -/
private def adjointModel (g : G) : E →L[ℝ] E := adjointContinuousLinearMap (I := I) g

variable (I) in
/-- The map `X ↦ (Ad_{σ γ} X - X)_{γ ∈ s}` for a finite set `s ⊆ Γ`, whose kernel is the space of
the vectors fixed by `Ad_{σ γ}` for `γ ∈ s`. -/
private def adjointSubId (s : Finset Γ) (σ : Γ →* G) : E →L[ℝ] (s → E) :=
  .pi fun γ ↦ adjointModel I (σ γ) - .id ℝ E

omit [FiniteDimensional ℝ E] in
private theorem adjointSubId_apply (s : Finset Γ) (σ : Γ →* G) (X : E) (γ : s) :
    adjointSubId I s σ X γ = adjointModel I (σ γ) X - X := by
  rw [adjointSubId, ContinuousLinearMap.pi_apply, sub_apply, ContinuousLinearMap.id_apply]

omit [FiniteDimensional ℝ E] in
private theorem mem_ker_adjointSubId_iff (s : Finset Γ) (σ : Γ →* G) (X : E) :
    X ∈ LinearMap.ker (adjointSubId I s σ).toLinearMap ↔ ∀ γ ∈ s, adjointModel I (σ γ) X = X := by
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, funext_iff, Subtype.forall,
    Pi.zero_apply, adjointSubId_apply, sub_eq_zero]

private theorem continuous_adjointSubId (s : Finset Γ) :
    Continuous (adjointSubId (G := G) I s) := by
  refine continuous_clm_apply.2 fun X ↦ continuous_pi fun γ ↦ ?_
  have h : Continuous fun σ : Γ →* G ↦ adjointModel I (σ γ) :=
    (contMDiff_adjointContinuousLinearMap (I := I) (G := G)).continuous.comp
      (PointwiseTopology.continuous_eval (γ : Γ))
  simp only [adjointSubId_apply]
  exact (h.clm_apply continuous_const).sub continuous_const

/-- The dimension of the space cut out by finitely many of the equations `Ad_{σ γ} X = X` does not
increase near `ρ`. -/
private theorem eventually_finrank_ker_adjointSubId_le (s : Finset Γ) (ρ : Γ →* G) :
    ∀ᶠ σ in 𝓝 ρ, finrank ℝ (LinearMap.ker (adjointSubId I s σ).toLinearMap) ≤
      finrank ℝ (LinearMap.ker (adjointSubId I s ρ).toLinearMap) := by
  have h := ContinuousLinearMap.isOpen_setOf_finrank_ker_le (𝕜 := ℝ) (E := E) (F := s → E)
    (finrank ℝ (LinearMap.ker (adjointSubId I s ρ).toLinearMap))
  exact (continuous_adjointSubId s).continuousAt.eventually
    (h.eventually_mem (Set.mem_ofPred.2 le_rfl))

variable (I G Γ) in
/-- **The regular locus is open** in `Hom(Γ, G)` with the topology of pointwise convergence, for
every group `Γ` and every finite-dimensional real Lie group `G`, connected or not. -/
theorem isOpen_homRegularLocus : IsOpen (homRegularLocus I G Γ : Set (Γ →* G)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine isOpen_iff_mem_nhds.2 fun ρ hρ ↦ ?_
  -- A finite set `s` cuts out the fixed vectors of `Ad ∘ ρ`.
  obtain ⟨s, hsinv⟩ := Representation.exists_finset_mem_invariants_iff
    ((adjointRepresentation ℝ I G).comp ρ)
  -- The kernel of `adjointSubId I s σ`, read as a subspace of the Lie algebra, to compare it with
  -- `𝔷` and with the vectors fixed by `Ad ∘ σ`.
  let K (σ : Γ →* G) : Submodule ℝ (GroupLieAlgebra I G) :=
    LinearMap.ker (show GroupLieAlgebra I G →ₗ[ℝ] s → E from (adjointSubId I s σ).toLinearMap)
  have hK {σ : Γ →* G} {X : GroupLieAlgebra I G} :
      X ∈ K σ ↔ ∀ γ ∈ s, adjointContinuousLinearMap (I := I) (σ γ) X = X :=
    mem_ker_adjointSubId_iff (I := I) s σ X
  have hs (X) (hX : X ∈ K ρ) : X ∈ (center ℝ (GroupLieAlgebra I G)).toSubmodule :=
    hρ <| (hsinv X).2 fun γ hγ ↦ (adjointRepresentation_apply (ρ γ) X).trans (hK.1 hX γ hγ)
  -- Near `ρ`, each `σ γ` with `γ ∈ s` lies in the component of `ρ γ`, and the kernel at `σ` has
  -- dimension at most that at `ρ`.
  have hU : IsOpen (⋂ γ ∈ s, {σ : Γ →* G | (ρ γ)⁻¹ * σ γ ∈ connectedComponent (1 : G)}) :=
    isOpen_biInter_finset fun γ _ ↦ isOpen_connectedComponent.preimage
      (continuous_const.mul (PointwiseTopology.continuous_eval γ))
  filter_upwards [hU.mem_nhds (Set.mem_iInter₂.2 fun γ _ ↦ by simpa using mem_connectedComponent),
    eventually_finrank_ker_adjointSubId_le (I := I) s ρ] with σ hσU hσ
  -- The kernel at `ρ` is central, so it is fixed by `Ad_{σ γ} = Ad_{ρ γ} Ad_{(ρ γ)⁻¹ σ γ}`.
  have hle : K ρ ≤ K σ := fun X hX ↦ hK.2 fun γ hγ ↦ by
    rw [← mul_inv_cancel_left (ρ γ) (σ γ), adjointContinuousLinearMap_mul,
      ContinuousLinearMap.comp_apply,
      adjointContinuousLinearMap_apply_eq_self_of_mem_connectedComponentOfOne
        (Set.mem_iInter₂.1 hσU γ hγ) (hs X hX)]
    exact hK.1 hX γ hγ
  exact fun X hX ↦ hs X <| (Submodule.eq_of_le_of_finrank_le hle hσ).ge <| hK.2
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
