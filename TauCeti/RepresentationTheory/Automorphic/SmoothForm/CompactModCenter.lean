/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantInner
public import TauCeti.RepresentationTheory.Automorphic.Form
public import TauCeti.RepresentationTheory.Automorphic.SmoothForm.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.RepresentationTheory.Automorphic.CompactModCenter
import TauCeti.RepresentationTheory.Automorphic.SmoothForm.KFinite
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteComponents

/-!
# Smooth automorphic forms on a group compact modulo its centre

Let `G` be the archimedean group and `D` the group of finite adelic points. A smooth automorphic
form on `G × D` is required to have all derivatives of moderate growth with one exponent, and an
automorphic form is required to be finite under a subgroup `K` of `G`, usually a maximal compact
one. If the Lie algebra of `G` has an `Ad`-invariant inner product, the first condition follows from
moderate growth of the function alone, because a function finite under the centre of the enveloping
algebra satisfies an elliptic equation and is reproduced by a test function on `G`. If `G` is
compact modulo a connected central subgroup, such an inner product exists and the second condition
is automatic. So in this case the smooth automorphic forms and the automorphic forms are the same
functions, for every choice of `K`. This applies to compact groups `G`, as they occur for definite
unitary and orthogonal groups, and to the unit groups of definite quaternion algebras.

## Main results

* `TauCeti.adelicSmoothFunctions.mem_smoothAutomorphicForms_iff_hasModerateGrowth`: for a σ-compact
  group with an `Ad`-invariant inner product, a smooth automorphic form is a left invariant function
  of moderate growth that is finite under the centre of the enveloping algebra.
* `adelicSmoothFunctions.automorphicForms_eq_smoothAutomorphicForms_of_compactSpace_quotient`:
  on a group compact modulo a connected central subgroup, all smooth automorphic forms are
  automorphic forms, and conversely.
* `TauCeti.adelicSmoothFunctions.automorphicForms_eq_smoothAutomorphicForms_of_compactSpace`: the
  same for a compact group.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §§1.6, 4.2 and 4.3.
-/

public section

open MeasureTheory

open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.adelicSmoothFunctions

open TauCeti.UniversalEnvelopingAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {D : Type*} [Group D] [TopologicalSpace D]
  {H : GroupHeight (G × D)} {Γ : Subgroup (G × D)} {f : adelicSmoothFunctions I G D}

/-- **Smooth automorphic forms without a condition on the derivatives.** If the Lie algebra of the
σ-compact group `G` has an `Ad`-invariant inner product, a smooth automorphic form is the same as a
left invariant function of moderate growth that is finite under the centre of the enveloping
algebra. All its derivatives then have moderate growth with one exponent. -/
theorem mem_smoothAutomorphicForms_iff_hasModerateGrowth (B : AdInvariantInner I G)
    [SigmaCompactSpace G] : f ∈ smoothAutomorphicForms I H Γ ↔ f ∈ leftInvariant I Γ ∧
      IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f ∧ HasModerateGrowth H f.val := by
  refine ⟨fun hf ↦ ⟨smoothAutomorphicForms_le_leftInvariant hf, (mem_smoothAutomorphicForms.1 hf).2,
    hasModerateGrowth_of_mem_smoothAutomorphicForms H.one_le hf⟩, fun ⟨hfΓ, hfZ, hfH⟩ ↦ ?_⟩
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  borelize G
  obtain ⟨𝔞, h𝔞, hf𝔞⟩ := isCenterFinite_iff.1 hfZ
  obtain ⟨α, hα⟩ := exists_lieTestFunction_forall_centralAction_integral_mul_eq (D := D) B
    Measure.haar h𝔞
  obtain ⟨N, -, hN⟩ := hfH.isBigO
  exact mem_smoothAutomorphicForms.2 ⟨(mem_uniformModerateGrowth H.one_le).2
    ⟨hfΓ, N, mem_uniformGrowth_of_integral_mul_eq (hα f hf𝔞) hN⟩, hfZ⟩

variable [ContinuousConstSMul (ConjAct D) D]

variable (H Γ) in
/-- **On a group compact modulo its centre the smooth automorphic forms are the automorphic forms.**
Let `G` be compact modulo a connected central subgroup `A`, and let `K` be any subgroup of `G`. Then
every smooth automorphic form is finite under `K`, and every automorphic form for `K` is a smooth
automorphic form. -/
theorem automorphicForms_eq_smoothAutomorphicForms_of_compactSpace_quotient
    {A : Subgroup G} (hA : A ≤ Subgroup.center G)
    (hAc : IsPreconnected (A : Set G)) [CompactSpace (G ⧸ A)]
    (K : Subgroup G) : automorphicForms I Γ K H.one_le = smoothAutomorphicForms I H Γ := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  have := I.locallyPathConnectedSpace_of_chartedSpace G
  have := Subgroup.finite_quotient_connectedComponentOfOne_of_isPreconnected hAc
  have : SigmaCompactSpace G :=
    IsTopologicalGroup.sigmaCompactSpace_of_countable_quotient_connectedComponentOfOne
  obtain ⟨B⟩ := nonempty_adInvariantInner_of_compactSpace_quotient (I := I) hA
  refine le_antisymm (fun f hf ↦ ?_) fun f hf ↦ ?_
  · rw [mem_automorphicForms] at hf
    exact (mem_smoothAutomorphicForms_iff_hasModerateGrowth B).2
      ⟨hf.left, hf.centerFinite, hf.growth⟩
  · exact mem_automorphicForms.2 <| (isAutomorphicForm_iff_isGFinite hf).2 <|
      (isGFinite_of_isCenterFinite hA hAc (mem_smoothAutomorphicForms.1 hf).2).comp K.subtype

variable (H Γ) in
/-- **On a compact archimedean group the smooth automorphic forms are the automorphic forms**, for
every subgroup `K` of `G`. -/
theorem automorphicForms_eq_smoothAutomorphicForms_of_compactSpace [CompactSpace G]
    (K : Subgroup G) : automorphicForms I Γ K H.one_le = smoothAutomorphicForms I H Γ :=
  automorphicForms_eq_smoothAutomorphicForms_of_compactSpace_quotient H Γ (A := ⊥) bot_le
    (by simpa using isPreconnected_singleton) K

end TauCeti.adelicSmoothFunctions
