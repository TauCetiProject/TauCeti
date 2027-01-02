/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
public import TauCeti.RepresentationTheory.Continuous.KFinite
import TauCeti.Geometry.Lie.Subgroup.IdentityComponent
import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity

/-!
# Automorphic forms are dense in the smooth automorphic forms

Let `G` be a real Lie group with a compact subgroup `K`, for instance a real reductive group with
its maximal compact subgroup (`TauCeti.Lie.CartanInvolution.isCompact_fixedSubgroup`). Let `D` be
the group of finite adelic points, `Γ` a subgroup of `G × D` and `H` a height on `G × D`. The smooth
automorphic forms of level `J` and exponent `N` which are annihilated by an ideal `𝔞` of the centre
of the enveloping algebra form a topological vector space `smoothAutomorphicStage I H Γ J N 𝔞`. This
file proves that, for `𝔞` of finite codimension, the automorphic forms are dense in it if the level
`J` is open and the model with corners is boundaryless.

If `𝔞` is stable under the adjoint action, `G` acts on the stage by right translation, and the
automorphic forms are the `K`-finite vectors of this representation. So for an open level and a
boundaryless model the stage is a smooth representation of `G` on a Fréchet space, whose `K`-finite
vectors are the automorphic forms of level `J` and exponent `N` annihilated by `𝔞`. It has moderate
growth if the adjoint representation has moderate growth for the height
(`TauCeti.UniformGrowthStage.isOfModerateGrowth_smoothAutomorphicStageContRepresentation`,
`TauCeti.UniformGrowthStage.isOfModerateGrowth_contRepresentation`). No finiteness of multiplicities
is proved here.

Density does not need the stability of `𝔞`, as the elements of `K` in the identity component of `G`
act trivially on the centre and form a subgroup of finite index in `K`. It follows that every smooth
automorphic form is a limit of automorphic forms of the same level and exponent, for the topology
given by the seminorms `sup_x ‖R(u) f x‖ / H x ^ N`
(`TauCeti.adelicSmoothFunctions.exists_mem_topologicalClosure_automorphicForms`).

## Main results

* `TauCeti.UniformGrowthStage.kFiniteSubmodule_smoothAutomorphicStageContRepresentation`: the
  `K`-finite vectors of the stage are the automorphic forms.
* `TauCeti.UniformGrowthStage.dense_automorphicForms_smoothAutomorphicStage`: the automorphic forms
  are dense in the stage.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStage_le_topologicalClosure_automorphicForms`: a
  smooth automorphic form is a limit of automorphic forms of the same level and exponent.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §4 and Theorem 10.6.
-/

public section

noncomputable section

open Function Topology
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {N : ℝ} {K : Subgroup G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniformGrowthStage

section Finite

variable [CompleteSpace E] {𝔞 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}

/-- Let a group `S` act on the stage by right translation, through a homomorphism `θ` to `G`. Then
an element of the stage is `S`-finite if and only if the underlying smooth function is. -/
private theorem isGFinite_iff_isGFinite_toSmooth {S : Type*} [Group S] {θ : S →* G}
    {π : ContRepresentation ℂ S (smoothAutomorphicStage I H Γ J N 𝔞)}
    (hπ : ∀ s f, (π s f : UniformGrowthStage I H Γ J N) = contRepresentation I H Γ J N (θ s) f)
    {f : smoothAutomorphicStage I H Γ J N 𝔞} :
    π.toRepresentation.IsGFinite f ↔ Representation.IsGFinite
      ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp θ)) (toSmooth I H Γ J N f) := by
  let ψ := toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype
  have hψ (s : S) (f) : ψ ((π.toRepresentation : Representation ℂ S _) s f) =
      (rightTranslate I G D).comp ((MonoidHom.inl G D).comp θ) s (ψ f) := by
    simp [ψ, hπ]
  let φ := ψ.intertwiningMap_of_isIntertwiningMap _ _ hψ
  have hφ f : φ f = toSmooth I H Γ J N f.val := by
    simp only [φ, ψ, LinearMap.toIntertwiningMap, LinearMap.comp_apply, Submodule.subtype_apply]
  have hφi : Injective φ := fun f g h ↦ Subtype.ext <| toSmooth_injective <| by
    simpa only [hφ] using h
  rw [← hφ]
  exact ⟨.map φ, .of_injective φ hφi⟩

variable [Module.Finite ℂ (_ ⧸ 𝔞)]
  (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞)

/-- An element of the stage is finite under the subgroup `K` if and only if it is an automorphic
form for `K`. -/
theorem isKFinite_smoothAutomorphicStageContRepresentation_iff
    {f : smoothAutomorphicStage I H Γ J N 𝔞} :
    (smoothAutomorphicStageContRepresentation H Γ J N h𝔞).IsKFinite K f ↔
      IsAutomorphicForm Γ K H (toSmooth I H Γ J N f) :=
  (isGFinite_iff_isGFinite_toSmooth fun k f ↦ by
    rw [ContRepresentation.restrict_apply_apply,
      coe_smoothAutomorphicStageContRepresentation]).trans
    (isAutomorphicForm_iff_isGFinite (toSmooth_mem_smoothAutomorphicForms f.property)).symm

variable (H Γ J N K) in
/-- **The `K`-finite vectors of the stage are the automorphic forms** of level `J` and exponent `N`
annihilated by the ideal `𝔞`. -/
theorem kFiniteSubmodule_smoothAutomorphicStageContRepresentation :
    (smoothAutomorphicStageContRepresentation H Γ J N h𝔞).kFiniteSubmodule K =
      (automorphicForms I Γ K H.one_le).comap
        (toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype) := by
  ext f
  rw [Submodule.mem_comap, mem_automorphicForms, LinearMap.comp_apply, Submodule.subtype_apply]
  exact (Representation.mem_gFiniteSubmodule _).trans
    (isKFinite_smoothAutomorphicStageContRepresentation_iff h𝔞)

end Finite

variable [FiniteDimensional ℝ E] [I.Boundaryless] {𝔞 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))} [Module.Finite ℂ (_ ⧸ 𝔞)]

/-- **The automorphic forms for a compact subgroup `K` are dense in the stage** of an open level and
an ideal of finite codimension. The ideal need not be stable under the adjoint action. -/
theorem dense_automorphicForms_smoothAutomorphicStage (hK : IsCompact (K : Set G))
    (hJ : IsOpen (J : Set D)) :
    Dense ((automorphicForms I Γ K H.one_le).comap
      (toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype) :
        Set (smoothAutomorphicStage I H Γ J N 𝔞)) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := isCompact_iff_compactSpace.1 hK
  have := completeSpace_smoothAutomorphicStage (H := H) (Γ := Γ) (N := N) (𝔞 := 𝔞) hJ
  have : IsUniformAddGroup (smoothAutomorphicStage I H Γ J N 𝔞) :=
    (smoothAutomorphicStage I H Γ J N 𝔞).toAddSubgroup.isUniformAddGroup
  have : LocallyConvexSpace ℝ (smoothAutomorphicStage I H Γ J N 𝔞) :=
    .induced ((smoothAutomorphicStage I H Γ J N 𝔞).subtype.restrictScalars ℝ)
  -- The elements of `K` in the identity component of `G` form a compact group `S` of finite index
  -- in `K`. It acts trivially on the centre, so it acts on the stage, and `S`-finite vectors are
  -- `K`-finite.
  let S := (Subgroup.connectedComponentOfOne G).comap K.subtype
  have hS : IsOpen (S : Set K) := by
    rw [Subgroup.coe_comap]
    exact (Subgroup.isOpen_connectedComponentOfOne I).preimage continuous_subtypeVal
  have : CompactSpace S := isCompact_iff_compactSpace.1 (S.isClosed_of_isOpen hS).isCompact
  have : Finite (K ⧸ S) := S.quotient_finite_of_isOpen hS
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let θ : S →* G := K.subtype.comp S.subtype
  have hstable (s : S) (f) (hf : f ∈ smoothAutomorphicStage I H Γ J N 𝔞) :
      (contRepresentation I H Γ J N).restrict θ s f ∈ smoothAutomorphicStage I H Γ J N 𝔞 := by
    have h : Lie.centerAd I G (θ s)⁻¹ = 1 := MonoidHom.mem_ker.1 <| inv_mem <|
      Lie.connectedComponentOfOne_le_ker_centerAd I G s.property
    rw [ContRepresentation.restrict_apply_apply]
    exact contRepresentation_mem_smoothAutomorphicStage (by
      rw [h, AlgEquiv.aut_one, AlgEquiv.refl_toRingHom, Ideal.map_id]) hf
  let π := ((contRepresentation I H Γ J N).restrict θ).subrepresentation _ hstable
  have hπ s f : (π s f : UniformGrowthStage I H Γ J N) = contRepresentation I H Γ J N (θ s) f := by
    simp only [π, ContRepresentation.coe_subrepresentation_apply,
      ContRepresentation.restrict_apply_apply]
  refine (ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace π fun f ↦ ?_).mono
    fun f hf ↦ ?_
  · simp only [IsInducing.subtypeVal.continuous_iff, comp_def, hπ]
    exact continuous_contRepresentation.comp
      ((continuous_subtypeVal.comp continuous_subtypeVal).prodMk continuous_const)
  · rw [SetLike.mem_coe, Submodule.mem_comap, mem_automorphicForms, LinearMap.comp_apply,
      Submodule.subtype_apply,
      isAutomorphicForm_iff_isGFinite (toSmooth_mem_smoothAutomorphicForms f.property),
      ← Representation.isGFinite_comp_subtype_iff (H := S), MonoidHom.comp_assoc,
      MonoidHom.comp_assoc]
    exact (isGFinite_iff_isGFinite_toSmooth hπ).1 ((Representation.mem_gFiniteSubmodule _).1 hf)

/-- **Every smooth automorphic form is a limit of automorphic forms** for the compact subgroup `K`,
of the same level and exponent, in the space of functions of uniform moderate growth. -/
theorem smoothAutomorphicStage_le_topologicalClosure_automorphicForms (hK : IsCompact (K : Set G))
    (hJ : IsOpen (J : Set D)) :
    smoothAutomorphicStage I H Γ J N 𝔞 ≤
      ((automorphicForms I Γ K H.one_le).comap (toSmooth I H Γ J N)).topologicalClosure := by
  intro f hf
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact map_mem_closure continuous_subtypeVal
    (dense_automorphicForms_smoothAutomorphicStage hK hJ ⟨f, hf⟩) fun g hg ↦ by
      simpa only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply,
        Submodule.subtype_apply] using hg

end UniformGrowthStage

namespace adelicSmoothFunctions

open UniformGrowthStage

/-- **The automorphic forms are dense in the smooth automorphic forms**: for a compact subgroup `K`
of `G`, every smooth automorphic form has an open level `J` and an exponent `N` for which it is a
limit of automorphic forms of level `J` and exponent `N`, in the topology of the seminorms
`sup_x ‖R(u) f x‖ / H x ^ N`. -/
theorem exists_mem_topologicalClosure_automorphicForms [FiniteDimensional ℝ E] [I.Boundaryless]
    (hK : IsCompact (K : Set G)) {f : adelicSmoothFunctions I G D}
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    ∃ (J : OpenSubgroup D) (N : ℝ) (g : UniformGrowthStage I H Γ J.toSubgroup N),
      toSmooth I H Γ J.toSubgroup N g = f ∧
        g ∈ ((automorphicForms I Γ K H.one_le).comap
          (toSmooth I H Γ J.toSubgroup N)).topologicalClosure := by
  obtain ⟨J, N, 𝔞, h𝔞, g, hg, hgf⟩ := mem_smoothAutomorphicForms_iff_exists_stage.1 hf
  exact ⟨J, N, g, hgf,
    smoothAutomorphicStage_le_topologicalClosure_automorphicForms hK J.isOpen hg⟩

end adelicSmoothFunctions

end TauCeti
