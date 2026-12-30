/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RepresentationSpace.Stabilizer
public import TauCeti.Geometry.Lie.RepresentationSpace.SurfaceGroup
public import TauCeti.Geometry.Manifold.GroupAction.Quotient.FiniteIsotropy
import TauCeti.Topology.Algebra.ProperAction.SubMulAction

/-!
# The orbifold of regular representations of a surface group

Let `Γ` be the fundamental group of the closed orientable surface of genus `g`, and let `G` be a
compact connected Lie group with Lie algebra `𝔤`, whose centre is `𝔷`. The regular locus of
`Hom(Γ, G)` is a smooth manifold (`TauCeti.Lie.homRegularLocusChartedSpace`), and `G` acts on it by
conjugation, through its conjugation copy `ConjAct G`
(`TauCeti.Lie.contMDiffSMul_conjAct_homRegularLocus`). The centre `Z(G)` acts trivially and the
stabilizer of `ρ` in `G ⧸ Z(G)` is the finite group `C(ρ) / Z(G)`, where `C(ρ)` is the centralizer
of the image of `ρ`. The quotient is open in the space `Hom(Γ, G) / G` of all conjugacy classes
(`TauCeti.Lie.isOpenEmbedding_toConjugacyClass_homRegularLocus`), and this file proves that it is an
orbifold.

* Near the class of `ρ` the quotient is modelled on the quotient of a neighbourhood of `0` in a
  linear representation of `C(ρ) / Z(G)` (`TauCeti.Lie.exists_orbifoldChart_homRegularLocus`). For
  `g ≠ 0` the dimension of this representation is `(2g - 2) dim 𝔤 + 2 dim 𝔷`. The whole group
  `C(ρ) / Z(G)` is kept, whether or not it acts faithfully on the representation.
* The quotient is the coarse space of a proper étale Lie groupoid
  (`TauCeti.Lie.exists_slicePresentation_homRegularLocus`).

Where the group `C(ρ) / Z(G)` is trivial, these charts are charts of a manifold.

As for the atlas of the regular locus, the statements use a nondegenerate `Ad`-invariant bilinear
form, which exists for every compact `G`
(`TauCeti.Lie.exists_bilinForm_isInvariantForm_adjointRepresentation`), and an isomorphism of `Γ`
with the standard presentation.

## Main results

* `TauCeti.Lie.exists_orbifoldChart_homRegularLocus`: the orbifold charts.
* `TauCeti.Lie.exists_slicePresentation_homRegularLocus`: the groupoid presentation.

## References

* W. M. Goldman, *The symplectic nature of fundamental groups of surfaces*, Advances in
  Mathematics 54 (1984), 200–225, §1.
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, arXiv:dg-ga/9411006, §2.
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2.
-/

public section

noncomputable section

open CategoryTheory LieAlgebra Manifold Module MulAction Set TauCeti.SurfaceGroup Topology
  TopologicalSpace
open scoped ContDiff Manifold TauCeti.PointwiseTopology

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

universe u v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G] [PreconnectedSpace G]
  {Γ : Type v} [Group Γ] {g : ℕ} {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
  (hB' : B.Nondegenerate) (e : Orientable g 0 ≃* Γ)

/-- The model with corners of the regular locus. -/
local notation "𝓚" => 𝓘(ℝ, Fin (homRegularLocusDim I G g) → ℝ)

/-- **Orbifold charts of the space of regular representations modulo conjugation.** Let `ρ` be a
regular representation of a closed surface group in a compact connected Lie group `G`, and let
`C(ρ)` be the centralizer of its image. There are a linear representation `r` of the finite group
`C(ρ) / Z(G)` on a space `V`, an open invariant neighbourhood `U` of `0` in `V`, and a map
`σ : U → Hom(Γ, G)` into the regular locus with `σ 0 = ρ`, smooth, immersive, transverse to the
orbits of conjugation and equivariant, such that `v ↦ [σ v]` is an open map to the space of
conjugacy classes, and an element `k` of `G` conjugates `σ v` to `σ w`, for `v` and `w` in `U`,
exactly when `k ∈ C(ρ)` and the class of `k` carries `v` to `w`. So `U / (C(ρ) / Z(G))` is
homeomorphic to an open neighbourhood of the class of `ρ`. The dimension of `V` is
`d - dim 𝔤 + dim 𝔷`, where `d` is the dimension of the regular locus. For `g ≠ 0`,
`d = (2g - 1) dim 𝔤 + dim 𝔷` by `TauCeti.Lie.homRegularLocusDim_add_finrank`, so
`dim V = (2g - 2) dim 𝔤 + 2 dim 𝔷`. -/
theorem exists_orbifoldChart_homRegularLocus (ρ : homRegularLocus I G Γ) :
    letI := homRegularLocusChartedSpace hB hB' e
    haveI := isManifold_homRegularLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homRegularLocus hB hB' e
    ∃ (V : Submodule ℝ (Fin (homRegularLocusDim I G g) → ℝ))
      (r : ContRepresentation ℝ (Subgroup.centralizer (range ρ.val) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer (range ρ.val))) V)
      (σ : V → homRegularLocus I G Γ) (U : Set V),
      finrank ℝ V + finrank ℝ E = homRegularLocusDim I G g +
        finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G))) ∧
      IsOpen U ∧ 0 ∈ U ∧ σ 0 = ρ ∧ ContMDiffOn 𝓘(ℝ, V) 𝓚 ∞ σ U ∧
      (∀ v ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓚 σ v) ∧
        IsCompl ((InfinitesimalAction.fundamental I (ConjAct G) 𝓚
            (homRegularLocus I G Γ)).orbitTangent (σ v))
          (LinearMap.range (mfderiv 𝓘(ℝ, V) 𝓚 σ v).toLinearMap)) ∧
      (∀ k : Subgroup.centralizer (range ρ.val), ∀ v ∈ U, r k v ∈ U ∧
        (σ (r k v)).val = ConjAct.toConjAct (k : G) • (σ v).val) ∧
      IsOpenMap (fun v : U ↦ (σ v).val.conjugacyClass) ∧
      ∀ k : G, ∀ v ∈ U, ∀ w ∈ U, ConjAct.toConjAct k • (σ v).val = (σ w).val ↔
        ∃ hk : k ∈ Subgroup.centralizer (range ρ.val),
          r (⟨k, hk⟩ : Subgroup.centralizer _) v = w := by
  let := homRegularLocusChartedSpace hB hB' e
  have := isManifold_homRegularLocus hB hB' e
  have := contMDiffSMul_conjAct_homRegularLocus hB hB' e
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : Nonempty (homRegularLocus I G Γ) := ⟨ρ⟩
  have := finite_stabilizer_quotientKerToPermHom_homRegularLocus ρ
  obtain ⟨V, r, σ, U, hdim, -, hU, h0, hσ0, hσ, htr, hinv, hopen, hiff⟩ :=
    ProperSMul.exists_slice_quotientKerToPermHom I 𝓚 (G := ConjAct G) ρ
  refine ⟨V, r.restrict (homRegularLocusStabilizerEquiv ρ).toMonoidHom, σ, U, ?_, hU, h0, hσ0, hσ,
    htr, fun k v hv ↦ ?_, ?_, fun k v hv w hw ↦ ?_⟩
  · rw [hdim, finrank_lieSubalgebraOfSubgroup_ker_toPermHom_homRegularLocus, finrank_fin_fun]
  · obtain ⟨h₁, h₂⟩ := hinv (homRegularLocusStabilizerEquiv ρ k) v hv
    rw [ContRepresentation.restrict_apply_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    refine ⟨h₁, (congrArg Subtype.val h₂).trans ?_⟩
    rw [coe_homRegularLocusStabilizerEquiv_mk, quotientKerToPermHom_mk_smul, SubMulAction.val_smul]
  · simpa only [Function.comp_def, SubMulAction.toConjugacyClass_mk] using
      isOpenEmbedding_toConjugacyClass_homRegularLocus.isOpenMap.comp hopen
  · have h := hiff (QuotientGroup.mk (ConjAct.toConjAct k)) v hv w hw
    rw [quotientKerToPermHom_mk_smul, Subtype.ext_iff, SubMulAction.val_smul] at h
    simp only [ContRepresentation.restrict_apply_apply, MulEquiv.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass]
    refine h.trans ⟨fun ⟨hq, hqv⟩ ↦ ?_, fun ⟨hk, hkv⟩ ↦ ?_⟩
    · have hk := mk_mem_stabilizer_homRegularLocus_iff.1 hq
      refine ⟨hk, .trans ?_ hqv⟩
      exact congrArg (r · v) (Subtype.ext (coe_homRegularLocusStabilizerEquiv_mk ρ ⟨k, hk⟩))
    · refine ⟨mk_mem_stabilizer_homRegularLocus_iff.2 hk, .trans ?_ hkv⟩
      exact congrArg (r · v) (Subtype.ext (coe_homRegularLocusStabilizerEquiv_mk ρ ⟨k, hk⟩).symm)

/-- **The space of regular representations modulo conjugation is presented by a proper étale Lie
groupoid.** Let the regular locus of the representations of a closed surface group in a compact
connected Lie group `G` be nonempty, and let `F` be a model space of the dimension of the orbifold
charts. The kernel of the action of `G` on the regular locus by conjugation, stated for the
conjugation copy `ConjAct G`, is `Z(G)` (`TauCeti.Lie.ker_toPermHom_homRegularLocus`). There are
countably many slices `σ`, modelled on open subsets of `F`, smooth, immersive and transverse to the
orbits, such that the pullback along `σ` of the action groupoid of `G ⧸ Z(G)` on the regular locus
is a proper étale Lie groupoid, and has coarse space homeomorphic to the orbit space of the regular
locus, by the map sending the class of `z` to that of `σ z`. Its isotropy group at `z` is the
stabilizer of `σ z` in `G ⧸ Z(G)`, which is the finite group `C(σ z) / Z(G)`
(`TauCeti.Lie.homRegularLocusStabilizerEquiv`). -/
theorem exists_slicePresentation_homRegularLocus [Nonempty (homRegularLocus I G Γ)]
    {F : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F + finrank ℝ E = homRegularLocusDim I G g +
      finrank ℝ (LieSubmodule.toSubmodule (center ℝ (GroupLieAlgebra I G)))) :
    letI := homRegularLocusChartedSpace hB hB' e
    haveI := isManifold_homRegularLocus hB hB' e
    haveI := contMDiffSMul_conjAct_homRegularLocus hB hB' e
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    ∃ (S : Set (homRegularLocus I G Γ)) (_ : S.Countable) (U : S → Opens F)
      (σ : (Σ z : S, U z) → homRegularLocus I G Γ) (_ : ContMDiff 𝓘(ℝ, F) 𝓚 ∞ σ)
      (_ : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓚 σ z) ∧
        IsCompl ((InfinitesimalAction.fundamental I (ConjAct G) 𝓚
            (homRegularLocus I G Γ)).orbitTangent (σ z))
          (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓚 σ z).toLinearMap))
      (h : IsLocalHomeomorph fun p :
        (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) × (Σ z : S, U z) ↦
          p.1 • σ p.2)
      (c : _root_.Quotient (isIsomorphicSetoid (InducedCategory (ActionCategory
          (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) (homRegularLocus I G Γ))
            fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (σ z))) ≃ₜ
        orbitRel.Quotient (ConjAct G) (homRegularLocus I G Γ)),
      (∀ z, c (_root_.Quotient.mk _ z) = _root_.Quotient.mk _ (σ z)) ∧
      letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul h
        ).chartedSpaceComap (H := F)
      haveI : IsManifold 𝓘(ℝ, F) ∞ (Quiver.Total (InducedCategory (ActionCategory
          (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) (homRegularLocus I G Γ))
            fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (σ z))) :=
        (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul h
          ).isManifold_chartedSpaceComap
      IsProperEtaleGroupoid 𝓘(ℝ, F) 𝓘(ℝ, F) (InducedCategory (ActionCategory
        (ConjAct G ⧸ (toPermHom (ConjAct G) (homRegularLocus I G Γ)).ker) (homRegularLocus I G Γ))
          fun z : (Σ z : S, U z) ↦ ActionCategory.objEquiv _ _ (σ z)) := by
  let := homRegularLocusChartedSpace hB hB' e
  have := isManifold_homRegularLocus hB hB' e
  have := contMDiffSMul_conjAct_homRegularLocus hB hB' e
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : SecondCountableTopology G := LieGroup.secondCountableTopology_of_preconnectedSpace I ∞
  -- `ConjAct G` has the topology of `G`.
  have : SecondCountableTopology (ConjAct G) := inferInstanceAs (SecondCountableTopology G)
  have : SecondCountableTopology (homRegularLocus I G Γ) :=
    (isSmoothEmbedding_eval_homRegularLocus hB hB' e).isEmbedding.secondCountableTopology
  have := finite_stabilizer_quotientKerToPermHom_homRegularLocus (I := I) (G := G) (Γ := Γ)
  exact ProperSMul.exists_slicePresentation_quotientKerToPermHom (G := ConjAct G) (I := I) 𝓚 (by
    rw [hF, finrank_lieSubalgebraOfSubgroup_ker_toPermHom_homRegularLocus, finrank_fin_fun])

end TauCeti.Lie
