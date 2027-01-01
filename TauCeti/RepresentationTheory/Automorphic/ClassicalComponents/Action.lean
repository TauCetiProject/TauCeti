/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.Automorphic.ClassicalComponents.Basic
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.RepresentationTheory.Pi.GFinite

/-!
# Classical components and the archimedean action

Let `f` be a left `Γ`-invariant smooth function of level `J` on `G × D`, and let `t` represent the
double cosets of `D` by the projection of `Γ` and by `J`. The classical components of `f` are the
functions `x ↦ f (x, t i)` on `G`, see `TauCeti.adelicSmoothFunctions.classicalEquiv`. This file
compares the actions of the archimedean group and its Lie algebra on `f` and on the components.

Restriction to a slice commutes with right translation by `G` and with the enveloping algebra, see
`TauCeti.adelicSmoothFunctions.slice_rightTranslate` and
`TauCeti.adelicSmoothFunctions.slice_representation`. So an operator of the enveloping algebra
annihilates `f` exactly when it annihilates every component. If there are finitely many double
cosets, then `f` is finite under a subgroup of `G`, or under the centre of the enveloping algebra,
exactly when every component is. These statements need only that the family `t` meets every double
coset. For a component system this is `TauCeti.IsComponentSystem.exists_mul_mul_eq`.

## Main results

* `TauCeti.adelicSmoothFunctions.representation_eq_zero_iff_forall_slice`: annihilation by an
  element of the enveloping algebra is a condition on the components.
* `TauCeti.adelicSmoothFunctions.isGFinite_iff_forall_slice`: compact finiteness is a condition on
  the components.
* `TauCeti.adelicSmoothFunctions.isCenterFinite_iff_forall_slice`: finiteness under the centre of
  the enveloping algebra is a condition on the components.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3(ii), p. 195.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti.adelicSmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] {ι : Type*}
  {Γ : Subgroup (G × D)} {J : Subgroup D} {t : ι → D}

section Translation

variable [ContMDiffMul I ∞ G] [ContinuousConstSMul (ConjAct D) D]

/-- If the right translates of `f` by `K` span a finite-dimensional space, so do those of each
slice. -/
theorem isGFinite_slice {K : Type*} [Monoid K] (κ : K →* G) {f : adelicSmoothFunctions I G D}
    (hf : Representation.IsGFinite
      ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ)) f) (d : D) :
    Representation.IsGFinite ((smoothRightTranslate I G).comp κ) (slice I G d f) := by
  have := (Representation.isGFinite_iff _ f).mp hf
  exact .of_apply_eq (slice I G d).toLinearMap (u := fun k ↦
    (rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ) k f) fun k ↦ by simp

/-- **Compact finiteness is a condition on the components.** Let `κ : K → G` be a homomorphism, for
instance the inclusion of a maximal compact subgroup. If the finite family `t` meets every double
coset, the right translates of `f` by `K` span a finite-dimensional space exactly when those of each
component `x ↦ f (x, t i)` do. -/
theorem isGFinite_iff_forall_slice [Finite ι] {K : Type*} [Monoid K] (κ : K →* G)
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) :
    Representation.IsGFinite ((rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ)) f ↔
      ∀ i, Representation.IsGFinite ((smoothRightTranslate I G).comp κ)
        (slice I G (t i) f) := by
  let ρ := (rightTranslate I G D).comp ((MonoidHom.inl G D).comp κ)
  let σ := (smoothRightTranslate I G).comp κ
  have hslice (i : ι) (k : K) (g : adelicSmoothFunctions I G D) :
      slice I G (t i) (ρ k g) = σ k (slice I G (t i) g) := by simp [ρ, σ]
  let s (i : ι) : Representation.IntertwiningMap ρ σ :=
    ⟨(slice I G (t i)).toLinearMap, fun k ↦ LinearMap.ext (hslice i k)⟩
  refine ⟨fun h i ↦ isGFinite_slice κ h (t i), fun h ↦ ?_⟩
  -- The slices embed the functions of level `J` in the product of the spaces of components.
  let S : Subrepresentation ρ := ⟨leftInvariantLevel I Γ J, fun k g hg ↦ by
    simpa [ρ] using rightTranslate_mem_leftInvariantLevel hg (κ k, 1)⟩
  let _ : AddCommGroup S.toSubmodule := S.toSubmodule.addCommGroup
  let e : Representation.IntertwiningMap S.toRepresentation (Representation.pi fun _ : ι ↦ σ) :=
    ⟨LinearMap.pi fun i ↦ (s i).toLinearMap ∘ₗ S.toSubmodule.subtype, fun k ↦
      LinearMap.ext fun g ↦ funext fun i ↦
        (hslice i k g).trans
          (Representation.pi_apply (fun _ ↦ σ) k (fun i ↦ slice I G (t i) g) i).symm⟩
  have he : Function.Injective e := fun g g' h ↦
    Subtype.ext (eq_of_forall_slice_eq ht g.property g'.property (congrFun h))
  exact (S.isGFinite_toRepresentation_iff ⟨f, hf⟩).mp
    (.of_injective e he ((Representation.isGFinite_pi_iff _).mpr h))

end Translation

section Lie

variable [LieGroup I ∞ G] [CompleteSpace E]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

open TauCeti.UniversalEnvelopingAlgebra

/-- **Annihilation is a condition on the components.** An element of the enveloping algebra
annihilates `f` exactly when it annihilates every component `x ↦ f (x, t i)`, if the family `t`
meets every double coset. In particular an ideal of the centre annihilates `f` exactly when it
annihilates every component. -/
theorem representation_eq_zero_iff_forall_slice
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J)
    (u : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G)) :
    representation ℂ _ _ u f = 0 ↔ ∀ i, representation ℂ _ _ u (slice I G (t i) f) = 0 := by
  simp only [← slice_representation]
  refine ⟨fun h i ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  exact eq_of_forall_slice_eq ht (representation_mem_leftInvariantLevel hf u)
    (Submodule.zero_mem _) fun i ↦ by rw [h, map_zero]

/-- If a function is finite under the centre of the enveloping algebra, so is each slice. -/
theorem isCenterFinite_slice {f : adelicSmoothFunctions I G D}
    (hf : IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f) (d : D) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (slice I G d f) := by
  simpa only [sliceLieModuleHom_apply] using hf.map (sliceLieModuleHom d)

/-- **Finiteness under the centre is a condition on the components.** If the finite family `t` meets
every double coset, an ideal of finite codimension in the centre of the enveloping algebra
annihilates `f` exactly when such an ideal annihilates each component `x ↦ f (x, t i)`. -/
theorem isCenterFinite_iff_forall_slice [Finite ι]
    (ht : ∀ d, ∃ i, ∃ γ ∈ Γ, ∃ u ∈ J, γ.2 * t i * u = d)
    {f : adelicSmoothFunctions I G D} (hf : f ∈ leftInvariantLevel I Γ J) :
    IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) f ↔
      ∀ i, IsCenterFinite ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) (slice I G (t i) f) := by
  refine ⟨fun h i ↦ isCenterFinite_slice h (t i), fun h ↦ ?_⟩
  simp only [← sliceLieModuleHom_apply] at h
  refine
    .of_disjoint_iInf_ker (fun i ↦ sliceLieModuleHom (t i)) (Submodule.disjoint_def.mpr ?_) h
  rintro _ ⟨z, rfl⟩ hz
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, centralAction_apply,
    Submodule.mem_iInf, LinearMap.mem_ker, LieModuleHom.coe_toLinearMap, sliceLieModuleHom_apply,
    slice_representation] at hz ⊢
  exact (representation_eq_zero_iff_forall_slice ht hf _).mpr hz

end Lie

end TauCeti.adelicSmoothFunctions
