/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Lie.RepresentationSpace.SurfaceGroup
public import TauCeti.GroupTheory.GroupAction.ConjAct.GoodHom
public import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Geometry.Lie.Adjoint.Representation.Stabilizer
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Manifold.GroupAction.Slice.OrbitType
import TauCeti.Geometry.Manifold.Instances.Comap.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The good locus of the representations of a surface group is a manifold

Let `Γ` be the fundamental group of the closed orientable surface of genus `g`, and let `G` be a
compact connected Lie group with Lie algebra `𝔤`, whose centre is `𝔷`. The good locus of
`Hom(Γ, G)` (`TauCeti.homGoodLocus`) consists of the representations `ρ` whose stabilizer under
conjugation is the centre `Z(G)`.

It is contained in the regular locus (`TauCeti.Lie.homGoodLocus_subset_homRegularLocus`), on which
the stabilizer is only required to have the same Lie algebra as `Z(G)`: if `Ad ∘ ρ` fixes `X`, then
every `exp (t X)` commutes with the image of `ρ`, so it is central, and `X ∈ 𝔷`. The inclusion can
be strict, since the stabilizer of a regular `ρ` can be a nontrivial finite extension of `Z(G)`.

The good locus is open in `Hom(Γ, G)` (`TauCeti.Lie.isOpen_homGoodLocus`), because by the slice
theorem the stabilizers near `ρ` which contain the stabilizer of `ρ` are equal to it. So it is an
open submanifold of the regular locus, of dimension `(2g - 1) dim 𝔤 + dim 𝔷`
(`TauCeti.Lie.homGoodLocusChartedSpace`), on which `G` acts smoothly and properly by conjugation.
As for the regular locus, a map into it is smooth exactly when its evaluations at all elements of
`Γ` are (`TauCeti.Lie.contMDiff_homGoodLocus_iff`).

## Main definitions

* `TauCeti.Lie.homGoodLocusInclusion`: the inclusion of the good locus in the regular locus.
* `TauCeti.Lie.homGoodLocusChartedSpace`: the smooth atlas of the good locus.
* `TauCeti.Lie.homGoodLocusTangentEquiv`: the tangent spaces as spaces of one-cocycles.

## Main results

* `TauCeti.Lie.homGoodLocus_subset_homRegularLocus`: the good locus is contained in the regular
  locus.
* `TauCeti.Lie.isOpen_homGoodLocus`: the good locus is open.
* `TauCeti.Lie.contMDiffSMul_conjAct_homRegularLocus`,
  `TauCeti.Lie.contMDiffSMul_conjAct_homGoodLocus`: conjugation is a smooth action on both loci.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* D. Johnson and J. J. Millson, *Deformation spaces associated to compact hyperbolic manifolds*, in
  Discrete Groups in Geometry and Analysis, Progress in Mathematics 67, Birkhäuser, 1987, 48–106.
-/

public section

noncomputable section

open Function LieAlgebra Manifold MulAction Set TauCeti.SurfaceGroup Topology
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Γ : Type*} [Group Γ]

/-! ### Proper actions of a compact group -/

section Proper

variable [CompactSpace G]

variable (I G Γ) in
include I in
/-- For a compact Lie group `G`, conjugation is a proper action on the good locus. -/
theorem properSMul_conjAct_homGoodLocus : ProperSMul (ConjAct G) (homGoodLocus G Γ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup (ConjAct G) := topologicalGroup_of_lieGroup I ∞
  -- `ConjAct G` has the topology of `G`, and `ConjAct.toConjAct` is the identity.
  have : ContinuousSMul (ConjAct G) (homGoodLocus G Γ) :=
    ⟨((PointwiseTopology.continuous_conjAct_smul (M := Γ) (H := G)).comp
      (continuous_id.prodMap continuous_subtypeVal)).subtype_mk _⟩
  exact properSMul_of_compactSpace _ _

variable [FiniteDimensional ℝ E]

variable (I G Γ) in
/-- For a compact Lie group `G`, conjugation is a proper action on the regular locus. -/
theorem properSMul_conjAct_homRegularLocus :
    ProperSMul (ConjAct G) (homRegularLocus I G Γ) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup (ConjAct G) := topologicalGroup_of_lieGroup I ∞
  -- `ConjAct G` has the topology of `G`, and `ConjAct.toConjAct` is the identity.
  have : ContinuousSMul (ConjAct G) (homRegularLocus I G Γ) :=
    ⟨((PointwiseTopology.continuous_conjAct_smul (M := Γ) (H := G)).comp
      (continuous_id.prodMap continuous_subtypeVal)).subtype_mk _⟩
  exact properSMul_of_compactSpace _ _

end Proper

/-! ### The good locus is contained in the regular locus -/

variable [FiniteDimensional ℝ E]

variable (I G Γ) in
/-- **The good locus is contained in the regular locus.** If `Ad ∘ ρ` fixes `X`, the elements
`exp (t X)` commute with the image of `ρ`. If they are therefore central, every `Ad g` fixes `X`,
and `X` is in the centre of the Lie algebra. -/
theorem homGoodLocus_subset_homRegularLocus :
    (homGoodLocus G Γ : Set (Γ →* G)) ⊆ homRegularLocus I G Γ := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  refine fun ρ hρ ↦ mem_homRegularLocus_iff.2 fun X hX ↦ ?_
  refine invariants_adjointRepresentation_le_center fun g ↦ ?_
  rw [← Representation.mem_stabilizer, stabilizer_adjointRepresentation_eq_centralizer,
    Subgroup.mem_centralizer_iff, forall_mem_range]
  intro t
  refine (Subgroup.mem_center_iff.1
    (mem_homGoodLocus_iff.1 hρ (Subgroup.mem_centralizer_iff.2 ?_)) g).symm
  rintro _ ⟨γ, rfl⟩
  have h : ρ γ ∈ (adjointRepresentation ℝ I G).stabilizer X :=
    Representation.mem_stabilizer.2 (hX γ)
  rw [stabilizer_adjointRepresentation_eq_centralizer, Subgroup.mem_centralizer_iff,
    forall_mem_range] at h
  exact (h t).symm

variable (I G Γ) in
/-- The inclusion of the good locus in the regular locus. -/
def homGoodLocusInclusion (ρ : homGoodLocus G Γ) : homRegularLocus I G Γ :=
  ⟨ρ, homGoodLocus_subset_homRegularLocus I G Γ ρ.property⟩

@[simp]
theorem coe_homGoodLocusInclusion (ρ : homGoodLocus G Γ) :
    (homGoodLocusInclusion I G Γ ρ : Γ →* G) = ρ :=
  (rfl)

/-! ### The good locus is open -/

section Surface

variable {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} [I.Boundaryless]
  [PreconnectedSpace G]
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) (e : Orientable g 0 ≃* Γ)

local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-- **Conjugation is a smooth action on the regular locus** of the representations of a closed
surface group. -/
theorem contMDiffSMul_conjAct_homRegularLocus :
    letI := homRegularLocusChartedSpace hB hB' e
    ContMDiffSMul I 𝓚 ∞ (ConjAct G) (homRegularLocus I G Γ) :=
  letI := homRegularLocusChartedSpace hB hB' e
  -- The charts of `ConjAct G` are those of `G`, and `ConjAct.toConjAct` is the identity.
  ⟨contMDiff_conjAct_smul_homRegularLocus hB hB' e⟩

variable [CompactSpace G]

include hB hB' e in
/-- **The good locus is open** in the space of representations of a closed surface group in a
compact connected Lie group. The stabilizer of every representation contains the centre, and near a
point whose stabilizer is the centre there are no larger ones. -/
theorem isOpen_homGoodLocus : IsOpen (homGoodLocus G Γ : Set (Γ →* G)) := by
  let := homRegularLocusChartedSpace hB hB' e
  have := isManifold_homRegularLocus hB hB' e
  have := contMDiffSMul_conjAct_homRegularLocus hB hB' e
  have := properSMul_conjAct_homRegularLocus I G Γ
  rw [isOpen_iff_mem_nhds]
  intro ρ hρ
  have hρ' := homGoodLocus_subset_homRegularLocus I G Γ hρ
  rw [← map_nhds_subtypeVal_eq_nhds hρ' ((isOpen_homRegularLocus e hB hB').mem_nhds hρ'),
    Filter.mem_map]
  filter_upwards [ProperSMul.eventually_stabilizer_eq_of_le I 𝓚 (G := ConjAct G)
    (⟨ρ, hρ'⟩ : homRegularLocus I G Γ)] with σ hσ
  simp only [stabilizer_conjAct_homRegularLocus, mem_homGoodLocus_iff_stabilizer_eq.1 hρ] at hσ
  exact mem_homGoodLocus_iff_stabilizer_eq.2 (hσ σ.val.center_le_stabilizer_conjAct)

include hB hB' e in
/-- The good locus is an open subset of the regular locus. -/
theorem isOpenEmbedding_homGoodLocusInclusion :
    IsOpenEmbedding (homGoodLocusInclusion I G Γ) := by
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).1 .subtypeVal, ?_⟩
  have h : range (homGoodLocusInclusion I G Γ) =
      Subtype.val ⁻¹' (homGoodLocus G Γ : Set (Γ →* G)) :=
    range_inclusion (homGoodLocus_subset_homRegularLocus I G Γ)
  rw [h]
  exact (isOpen_homGoodLocus hB hB' e).preimage continuous_subtypeVal

/-! ### The smooth structure -/

/-- **The smooth atlas of the good locus**, for which it is an open submanifold of the regular
locus (`TauCeti.Lie.homRegularLocusChartedSpace`). The atlas is not a global instance. Its smooth
structure is characterized by `TauCeti.Lie.contMDiff_homGoodLocus_iff`, which does not mention the
isomorphism `e` or the invariant form. -/
@[instance_reducible]
def homGoodLocusChartedSpace :
    ChartedSpace (Fin (homRegularLocusDim I G g) → ℝ) (homGoodLocus G Γ) :=
  letI := homRegularLocusChartedSpace hB hB' e
  (isOpenEmbedding_homGoodLocusInclusion hB hB' e).isLocalHomeomorph.chartedSpaceComap

/-- The good locus is a smooth manifold. -/
theorem isManifold_homGoodLocus :
    letI := homGoodLocusChartedSpace hB hB' e
    IsManifold 𝓚 ∞ (homGoodLocus G Γ) :=
  letI := homRegularLocusChartedSpace hB hB' e
  haveI := isManifold_homRegularLocus hB hB' e
  (isOpenEmbedding_homGoodLocusInclusion hB hB' e).isLocalHomeomorph.isManifold_chartedSpaceComap

/-- The inclusion of the good locus in the regular locus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_homGoodLocusInclusion :
    letI := homRegularLocusChartedSpace hB hB' e
    letI := homGoodLocusChartedSpace hB hB' e
    IsLocalDiffeomorph 𝓚 𝓚 ∞ (homGoodLocusInclusion I G Γ) :=
  letI := homRegularLocusChartedSpace hB hB' e
  (isOpenEmbedding_homGoodLocusInclusion hB hB' e).isLocalHomeomorph
    |>.isLocalDiffeomorph_chartedSpaceComap

section Smooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]

/-- **The universal property of the smooth structure**: a map into the good locus is smooth exactly
when its evaluations at all elements of `Γ` are. -/
theorem contMDiff_homGoodLocus_iff {f : M → homGoodLocus G Γ} :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiff J 𝓚 ∞ f ↔ ∀ γ, ContMDiff J I ∞ fun y ↦ (f y).val γ := by
  let := homRegularLocusChartedSpace hB hB' e
  let := homGoodLocusChartedSpace hB hB' e
  have h := isOpenEmbedding_homGoodLocusInclusion hB hB' e
  have hiff := contMDiff_homRegularLocus_iff hB hB' e (J := J)
    (f := homGoodLocusInclusion I G Γ ∘ f)
  -- A map is continuous as soon as its composite with the open embedding `h` is.
  exact h.isLocalHomeomorph.contMDiff_chartedSpaceComap_iff.trans
    ⟨fun hf ↦ hiff.1 hf.2, fun hf ↦
      ⟨h.isInducing.continuous_iff.2 (hiff.2 hf).continuous, hiff.2 hf⟩⟩

end Smooth

/-- **Evaluation at every element of `Γ` is smooth on the good locus.** -/
theorem contMDiff_eval_homGoodLocus (γ : Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiff 𝓚 I ∞ fun ρ : homGoodLocus G Γ ↦ ρ.val γ :=
  letI := homGoodLocusChartedSpace hB hB' e
  (contMDiff_homGoodLocus_iff hB hB' e).1 contMDiff_id γ

/-- **Conjugation is a smooth action on the good locus.** -/
theorem contMDiffSMul_conjAct_homGoodLocus :
    letI := homGoodLocusChartedSpace hB hB' e
    ContMDiffSMul I 𝓚 ∞ (ConjAct G) (homGoodLocus G Γ) := by
  let := homGoodLocusChartedSpace hB hB' e
  refine ⟨(contMDiff_homGoodLocus_iff hB hB' e).2 fun γ ↦ ?_⟩
  refine ((contMDiff_fst (I := I) (M := ConjAct G)).smul
    ((contMDiff_eval_homGoodLocus hB hB' e γ).comp contMDiff_snd)).congr fun p ↦ ?_
  rw [SubMulAction.val_smul, MonoidHom.conjAct_smul_def, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact (ConjAct.smul_def p.1 (p.2.val γ)).symm

/-! ### The tangent spaces -/

section Tangent

variable {Γ : Type} [Group Γ] (e : Orientable g 0 ≃* Γ) (ρ : homGoodLocus G Γ)

/-- **The tangent spaces of the good locus are the spaces of one-cocycles** of `Γ` with values in
the Lie algebra, twisted by `Ad ∘ ρ`: the isomorphism `TauCeti.Lie.homRegularLocusTangentEquiv` for
the regular locus, restricted to an open subset. -/
def homGoodLocusTangentEquiv :
    letI := homGoodLocusChartedSpace hB hB' e
    TangentSpace 𝓚 ρ ≃ₗ[ℝ]
      groupCohomology.cocycles₁ (Rep.of ((adjointRepresentation ℝ I G).comp ρ.val)) :=
  letI := homRegularLocusChartedSpace hB hB' e
  letI := homGoodLocusChartedSpace hB hB' e
  ((isLocalDiffeomorph_homGoodLocusInclusion hB hB' e).mfderivToContinuousLinearEquiv (by simp)
    ρ).toLinearEquiv.trans (homRegularLocusTangentEquiv hB hB' e (homGoodLocusInclusion I G Γ ρ))

/-- The cocycle of a tangent vector `v` at `ρ` takes at `γ` the value `d(ev_γ)_ρ(v) · ρ(γ)⁻¹`. -/
theorem homGoodLocusTangentEquiv_apply (γ : Γ) :
    letI := homGoodLocusChartedSpace hB hB' e
    ∀ v : TangentSpace 𝓚 ρ, homGoodLocusTangentEquiv hB hB' e ρ v γ =
      (mulRightInvariantVectorFieldEquiv I (ρ.val γ)).symm
        (mfderiv 𝓚 I (fun σ : homGoodLocus G Γ ↦ σ.val γ) ρ v) := by
  let := homRegularLocusChartedSpace hB hB' e
  let := homGoodLocusChartedSpace hB hB' e
  intro v
  have hd := isLocalDiffeomorph_homGoodLocusInclusion hB hB' e
  have h := mfderiv_comp_apply ρ
    ((contMDiff_eval_homRegularLocus hB hB' e γ).mdifferentiableAt (by simp))
    (hd.contMDiff.mdifferentiableAt (x := ρ) (by simp)) v
  have hv : hd.mfderivToContinuousLinearEquiv (by simp) ρ v =
      mfderiv 𝓚 𝓚 (homGoodLocusInclusion I G Γ) ρ v :=
    DFunLike.congr_fun (hd.mfderivToContinuousLinearEquiv_coe (by simp) ρ) v
  rw [← hv] at h
  -- By definition the composite equivalence applies its two factors in turn, and the inclusion
  -- does not change the representation `ρ`.
  exact (homRegularLocusTangentEquiv_apply hB hB' e (homGoodLocusInclusion I G Γ ρ) γ
    (hd.mfderivToContinuousLinearEquiv (by simp) ρ v)).trans
      (congrArg (mulRightInvariantVectorFieldEquiv I (ρ.val γ)).symm h.symm)

end Tangent

end Surface

end TauCeti.Lie
