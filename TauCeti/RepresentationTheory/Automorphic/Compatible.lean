/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.ComplexDifferential
public import TauCeti.RepresentationTheory.Automorphic.Occurrence
public import TauCeti.RepresentationTheory.GKModule.Compatible.Constructions

/-!
# Differentiating the group action in a realization by functions

A smooth homomorphism `κ : K →* G` acts by right translations on smooth functions
of finite level on `G × D`. In any injective realization intertwining these translations
and the Lie action, the differential of the `K`-action is the restriction of the Lie
action along `dκ`. Indeed, evaluation at adelic points separates the vectors, so we can
differentiate on each archimedean slice separately.

For the inclusion of a subgroup this gives compatibility on automorphic subquotients,
with the usual `TauCeti.complexLieSubtype` in the finite-dimensional Lie group case.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace TauCeti

open adelicSmoothFunctions

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

open GKModule GKModule.CommutingAction _root_.Manifold

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [AddCommGroup N] [Module ℂ N]

section Realization

variable [CompleteSpace E] [LieGroup I ∞ G] {K : Type*} [Group K]
  [TopologicalSpace K] [ChartedSpace H' K] {κ : K →* G}
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  {M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
    ((Lie.complexAd I G).comp κ) N}
  (r : N →ₗ⁅ℂ,ℂ ⊗[ℝ] GroupLieAlgebra I G⁆ adelicSmoothFunctions I G D)

private def evaluation (p : G × D) : Module.Dual ℂ N :=
  ((LinearMap.proj p).comp (adelicSmoothFunctions I G D).val.toLinearMap).comp r.toLinearMap

omit [ContinuousConstSMul (ConjAct D) D] [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N] in
private theorem evaluation_apply (p : G × D) (v : N) : evaluation r p v = (r v).val p :=
  rfl

omit [TopologicalSpace K] in
private theorem evaluation_orbit
    (hρ : ∀ k v, r (M.ρ k v) = rightTranslate I G D (κ k, 1) (r v))
    (p : G × D) (v : N) :
    (fun k ↦ evaluation r p (M.ρ k v)) =
      (slice I G p.2 (r v) ∘ (p.1 * ·)) ∘ (κ : K → G) := by
  funext k
  simp [evaluation_apply, hρ]

/-- Suppose `κ : K →* G` is smooth and an injective Lie module map into smooth functions
of finite level intertwines the `K`-action with right translation through `κ`.
Then the differential of the `K`-action agrees with the Lie algebra action through
the differential of `κ`. -/
theorem _root_.LieModuleHom.isCompatible_of_realization (hr : Function.Injective r)
    (hρ : ∀ k v, r (M.ρ k v) = rightTranslate I G D (κ k, 1) (r v))
    (hκ : ContMDiff J I ∞ (κ : K → G)) :
    M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (κ.groupLieAlgebraMap J I).toLinearMap) := by
  apply IsCompatible.of_separating (S := Set.range (evaluation r))
  · intro v hv
    by_contra! h
    apply hv
    apply hr
    rw [map_zero]
    refine Subtype.ext (funext fun p ↦ ?_)
    rw [ZeroMemClass.coe_zero, Pi.zero_apply, ← evaluation_apply]
    exact h _ ⟨p, rfl⟩
  · rintro _ ⟨p, rfl⟩ v
    rw [evaluation_orbit r hρ]
    exact (slice I G p.2 (r v)).contMDiff.comp (contMDiff_const.mul hκ)
  · rintro _ ⟨⟨x, d⟩, rfl⟩ v X
    suffices h : mvfderiv J (fun k ↦ evaluation r (x, d) (M.ρ k v)) 1 X =
        evaluation r (x, d)
          ⁅LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ (κ.groupLieAlgebraMap J I X), v⁆ by
      rwa [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
        NormedSpace.fromTangentSpace_apply] at h
    rw [evaluation_orbit r hρ]
    have hs := (slice I G d (r v)).contMDiff
    have hmul : MDifferentiableAt I 𝓘(ℝ, ℂ) (slice I G d (r v) ∘ (x * ·)) 1 :=
      (hs.mdifferentiableAt (by simp)).comp 1 (mdifferentiableAt_mul_left (a := x))
    rw [MonoidHom.mvfderiv_comp_one_apply hmul (hκ.mdifferentiableAt (by simp)),
      mvfderiv_comp_apply_of_eq (1 : G) (hs.mdifferentiableAt (by simp))
        (mdifferentiableAt_mul_left (a := x)) (mul_one x)]
    simp [evaluation_apply, lie_eq_derivedAction, GroupLieAlgebra.mulInvariantVectorField_apply]

end Realization

variable [FiniteDimensional ℝ E] [LieGroup I ∞ G]

/-- The joint module of compact-finite functions is compatible with the differential
of the smooth homomorphism defining right translation. -/
theorem adelicSmoothFunctions.isCompatible_kFiniteModule (D : Type*) [Group D] [TopologicalSpace D]
    [ContinuousConstSMul (ConjAct D) D] {K : Type*} [Group K] [TopologicalSpace K]
    [ChartedSpace H' K] {κ : K →* G} (hκ : ContMDiff J I ∞ (κ : K → G)) :
    (kFiniteModule I D κ).IsCompatible
      ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
        (κ.groupLieAlgebraMap J I).toLinearMap) := by
  refine (kFiniteFunctions I D κ).incl.isCompatible_of_realization
    (fun _ _ h ↦ Subtype.ext h) ?_ hκ
  intro k f
  rw [LieSubmodule.incl_apply, LieSubmodule.incl_apply, coe_kFiniteModule_ρ_apply]

variable {Γ : Subgroup (G × D)}
  {K : Subgroup G} [ChartedSpace H' K] {height : G × D → ℝ}
  [LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  [LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I G) N]
  {M : GKModule (k := ℂ) (𝔤 := ℂ ⊗[ℝ] GroupLieAlgebra I G) (K := K)
    ((Lie.complexAd I G).comp K.subtype) N}
  {B : M.CommutingAction D}

/-- The differential at the identity of the K-action of an automorphic representation
equals the ambient Lie algebra action through the differential of the smooth inclusion. -/
theorem GKModule.CommutingAction.IsAutomorphicRepresentation.isCompatible
    (h : B.IsAutomorphicRepresentation Γ height)
    (hK : ContMDiff J I ∞ (K.subtype : K → G)) :
    M.IsCompatible ((LieAlgebra.includeRight ℝ (GroupLieAlgebra I G) ℂ).toLinearMap ∘ₗ
      (K.subtype.groupLieAlgebraMap J I).toLinearMap) := by
  obtain ⟨_, _, U, _, q, _, _, hq⟩ := (isAutomorphicRepresentation_iff_exists_surjective B).mp h
  exact ((isCompatible_kFiniteModule D hK).submodule U).of_surjective q hq

/-- For a finite-dimensional Lie subgroup, compatibility uses the canonical inclusion
of its Lie algebra into the complexified Lie algebra of the ambient group. -/
theorem GKModule.CommutingAction.IsAutomorphicRepresentation.isCompatible_complexLieSubtype
    [FiniteDimensional ℝ E'] [LieGroup J ∞ K] (h : B.IsAutomorphicRepresentation Γ height) :
    M.IsCompatible (complexLieSubtype I J K : GroupLieAlgebra J K →ₗ[ℝ] _) := by
  rw [coe_complexLieSubtype]
  exact h.isCompatible (Lie.contMDiff_of_continuous_monoidHom K.subtype continuous_subtypeVal)

end TauCeti
