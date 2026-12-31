/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.GroupAction
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
public import TauCeti.RepresentationTheory.Continuous.Restriction
import TauCeti.Geometry.Lie.RealReductive.Polar
import TauCeti.RepresentationTheory.Automorphic.UniformGrowth.Frechet
import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Automorphic forms are dense in the smooth automorphic forms

Let `G` be a real reductive group with maximal compact subgroup `K`, let `D` be the group of finite
adelic points, `Γ` a subgroup of `G × D` and `H` a height on `G × D`. The smooth automorphic forms
of level `J` and exponent `N` which are annihilated by an ideal `𝔞` of the centre of the enveloping
algebra form a topological vector space `smoothAutomorphicStage I H Γ J N 𝔞`. If `𝔞` is stable under
the adjoint action, `G` acts on it by right translation. This file proves that, for `𝔞` of finite
codimension, the `K`-finite vectors of this representation are the automorphic forms in the stage,
and that they are dense if the level `J` is open.

So the stage is a smooth Fréchet representation of `G`, and its `K`-finite vectors are the
automorphic forms of level `J` and exponent `N` annihilated by `𝔞`. No finiteness of multiplicities
is proved here.

For the ideals that are not stable one passes to a smaller ideal. The conclusion is that every
smooth automorphic form is a limit of automorphic forms of the same level and exponent, for the
topology given by the seminorms `sup_x ‖R(u) f x‖ / H x ^ N`
(`TauCeti.adelicSmoothFunctions.exists_mem_closure_automorphicForms`).

## Main results

* `TauCeti.UniformGrowthStage.gFiniteSubmodule_smoothAutomorphicStageContRepresentation`: the
  `K`-finite vectors of the stage are the automorphic forms.
* `TauCeti.UniformGrowthStage.dense_automorphicForms_smoothAutomorphicStage`: they are dense.
* `TauCeti.UniformGrowthStage.smoothAutomorphicStage_le_closure_automorphicForms`: a smooth
  automorphic form is a limit of automorphic forms of the same level and exponent.

## References

* R. Beuzart-Plessis, P.-H. Chaudouard and M. Zydor, arXiv:2007.05601, §2.7.1, p. 23.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, §4 and Theorem 10.6.
-/

public section

noncomputable section

open Function
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions _root_.TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {J : Subgroup D} {N : ℝ}
  (C : Lie.ReductiveCartanDatum I G)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔞 : Ideal (Subalgebra.center ℂ
  (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)))}

namespace UniformGrowthStage

section Finite

variable [Module.Finite ℂ (_ ⧸ 𝔞)] (h𝔞 : ∀ g, 𝔞.map (Lie.centerAd I G g) ≤ 𝔞)

/-- An element of the stage is finite under the maximal compact subgroup `K` if and only if it is an
automorphic form. -/
theorem isGFinite_smoothAutomorphicStageContRepresentation_iff
    {f : smoothAutomorphicStage I H Γ J N 𝔞} :
    ((smoothAutomorphicStageContRepresentation H Γ J N h𝔞).restrict
        C.fixedSubgroup.subtype).toRepresentation.IsGFinite f ↔
      IsAutomorphicForm Γ C.fixedSubgroup H (toSmooth I H Γ J N f) := by
  let φ : ((smoothAutomorphicStageContRepresentation H Γ J N h𝔞).restrict
      C.fixedSubgroup.subtype).toRepresentation.IntertwiningMap
        ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp C.fixedSubgroup.subtype)) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype) fun k f ↦ by simp
  have hφ f : φ f = toSmooth I H Γ J N f.val := rfl
  have hφi : Injective φ := fun f g h ↦ Subtype.ext <| toSmooth_injective <| by
    simpa only [hφ] using h
  rw [isAutomorphicForm_iff_mem_smoothAutomorphicForms_and_isGFinite, and_iff_right, ← hφ]
  · exact ⟨.map φ, .of_injective φ hφi⟩
  · exact mem_smoothAutomorphicForms.2
      ⟨uniformGrowthStage_le_uniformModerateGrowth (toSmooth_mem _),
        isCenterFinite_iff.2 ⟨𝔞, ‹_›, mem_smoothAutomorphicStage_iff_centralAction.1 f.property⟩⟩

variable (H Γ J N) in
/-- **The `K`-finite vectors of the stage are the automorphic forms** of level `J` and exponent `N`
annihilated by the ideal `𝔞`. -/
theorem gFiniteSubmodule_smoothAutomorphicStageContRepresentation :
    ((smoothAutomorphicStageContRepresentation H Γ J N h𝔞).restrict
        C.fixedSubgroup.subtype).toRepresentation.gFiniteSubmodule =
      (automorphicForms I Γ C.fixedSubgroup H.one_le).comap
        (toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype) := by
  ext f
  rw [Representation.mem_gFiniteSubmodule,
    isGFinite_smoothAutomorphicStageContRepresentation_iff, Submodule.mem_comap,
    mem_automorphicForms, LinearMap.comp_apply, Submodule.subtype_apply]

include h𝔞 in
/-- **The automorphic forms are dense in the stage** of an open level and a stable ideal of finite
codimension. -/
theorem dense_automorphicForms_smoothAutomorphicStage [I.Boundaryless]
    (hJ : IsOpen (J : Set D)) :
    Dense ((automorphicForms I Γ C.fixedSubgroup H.one_le).comap
      (toSmooth I H Γ J N ∘ₗ (smoothAutomorphicStage I H Γ J N 𝔞).subtype) :
        Set (smoothAutomorphicStage I H Γ J N 𝔞)) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := isCompact_iff_compactSpace.1 C.isCompact_fixedSubgroup
  have := completeSpace_smoothAutomorphicStage (H := H) (Γ := Γ) (N := N) (𝔞 := 𝔞) hJ
  have : IsUniformAddGroup (smoothAutomorphicStage I H Γ J N 𝔞) :=
    (smoothAutomorphicStage I H Γ J N 𝔞).toAddSubgroup.isUniformAddGroup
  rw [← gFiniteSubmodule_smoothAutomorphicStageContRepresentation H Γ J N C h𝔞]
  exact ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace _
    (ContRepresentation.continuous_restrict_apply
      (ContRepresentation.continuous_apply_of_continuous_apply_prod
        (continuous_smoothAutomorphicStageContRepresentation h𝔞)) continuous_subtypeVal)

end Finite

/-- **Every smooth automorphic form is a limit of automorphic forms** of the same level and
exponent, in the space of functions of uniform moderate growth. The ideal `𝔞` has finite
codimension, and it need not be stable under the adjoint action. -/
theorem smoothAutomorphicStage_le_closure_automorphicForms [I.Boundaryless]
    [Module.Finite ℂ (_ ⧸ 𝔞)] (hJ : IsOpen (J : Set D)) :
    smoothAutomorphicStage I H Γ J N 𝔞 ≤
      ((automorphicForms I Γ C.fixedSubgroup H.one_le).comap
        (toSmooth I H Γ J N)).topologicalClosure := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := C.finite_quotient_connectedComponentOfOne
  have := Lie.finiteIndex_ker_centerAd I G
  obtain ⟨𝔟, h𝔟𝔞, h𝔟, hstab⟩ :=
    Ideal.exists_le_finite_quotient_forall_map_eq (Lie.centerAd I G) 𝔞
  intro f hf
  have h := dense_automorphicForms_smoothAutomorphicStage (H := H) (Γ := Γ) (N := N) C
    (fun g ↦ (hstab g).le) hJ ⟨f, smoothAutomorphicStage_antitone I H Γ J N h𝔟𝔞 hf⟩
  exact map_mem_closure continuous_subtypeVal h fun _ hg ↦ hg

end UniformGrowthStage

namespace adelicSmoothFunctions

open UniformGrowthStage

/-- **The automorphic forms are dense in the smooth automorphic forms**: every smooth automorphic
form has an open level `J` and an exponent `N` for which it is a limit of automorphic forms of level
`J` and exponent `N`, in the topology of the seminorms `sup_x ‖R(u) f x‖ / H x ^ N`. -/
theorem exists_mem_closure_automorphicForms [I.Boundaryless] {f : adelicSmoothFunctions I G D}
    (hf : f ∈ smoothAutomorphicForms I H Γ) :
    ∃ (J : OpenSubgroup D) (N : ℝ) (g : UniformGrowthStage I H Γ J.toSubgroup N),
      toSmooth I H Γ J.toSubgroup N g = f ∧
        g ∈ ((automorphicForms I Γ C.fixedSubgroup H.one_le).comap
          (toSmooth I H Γ J.toSubgroup N)).topologicalClosure := by
  obtain ⟨J, N, 𝔞, h𝔞, g, hg, hgf⟩ := mem_smoothAutomorphicForms_iff_exists_stage.1 hf
  exact ⟨J, N, g, hgf, smoothAutomorphicStage_le_closure_automorphicForms C J.isOpen hg⟩

end adelicSmoothFunctions

end TauCeti
