/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.Cone.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Minimal

/-!
# Minimality of a spherical cone

For a supplied link metric `g` and its cone metric `g.cone`, the positive-radius cone is a
minimal isometric immersion exactly when the spherical link is. Either minimality hypothesis
supplies the induced-metric condition; no injectivity or smoothness premise is needed.

Adapted from Yangyang Li's formalization, ported by Riccardo Brasca.
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (Subtype.val : sphere (0 : F) 1 → F)
local notation "C" => parametrization (incl ∘ f)
local notation "D" => radiusDomain × M
local notation "Icone" => (ModelWithCorners.prod (𝓘(ℝ)) I)
local notation "∇E" => leviCivitaConnection 𝓘(ℝ, F) F
local notation "∇S" => leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)

/-- For any supplied link metric and its cone metric, the positive-radius cone is a minimal
isometric immersion exactly when its spherical link is, including in dimension zero. -/
theorem isMinimalImmersion_parametrization_sphere_iff
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
    IsMinimalImmersion Icone ∇E C ↔ IsMinimalImmersion I ∇S f := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (fun q : D ↦ TangentSpace Icone q) := ⟨g.cone.toRiemannianMetric⟩
  let r : radiusDomain := ⟨1, by simp⟩
  let : Nonempty radiusDomain := ⟨r⟩
  have hzero (hf : ContMDiff I (𝓡 n) 2 f) :=
    (forall_congr' fun p ↦ immersionMeanCurvatureVector_parametrization_sphere_eq_zero_iff
      g p (hf p.2)).trans ((Prod.snd_surjective (α := radiusDomain) (β := M)).forall
        (p := fun x ↦ immersionMeanCurvatureVector (I := I) ∇S f x = 0)).symm
  have hlink (hf : ContMDiff I (𝓡 n) 2 f) (x : M) (v w : TangentSpace I x) :
      ⟪mfderiv I (𝓡 n) f x v, mfderiv I (𝓡 n) f x w⟫_ℝ =
        ⟪mvfderiv I (incl ∘ f) x v, mvfderiv I (incl ∘ f) x w⟫_ℝ := by
    simp only [inner_tangentSpace_sphere, mvfderiv_comp_apply x
      (contMDiff_coe_sphere.mdifferentiableAt two_ne_zero) (hf.mdifferentiableAt two_ne_zero)]
  constructor
  · intro h
    -- Recover the spherical link from the cone's radius-one slice.
    have hs : ContMDiff I 𝓘(ℝ, F) 2 (incl ∘ f) := by
      simpa only [Function.comp_def, parametrization_def, r, one_smul] using
        h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id :
          ContMDiff I Icone 2 (fun x : M ↦ (r, x)))
    have hf : ContMDiff I (𝓡 n) 2 f := hs.codRestrict_sphere (fun x ↦ (f x).property)
    refine ⟨isLeviCivitaConnection_leviCivitaConnection (𝓡 n), hf, ?_,
      (hzero hf).mp h.meanCurvatureVector_eq_zero⟩
    intro x v w
    have hi := h.inner_mfderiv (r, x)
      ((tangentSpaceProdEquiv (r, x)).symm (0, v))
      ((tangentSpaceProdEquiv (r, x)).symm (0, w))
    rw [inner_mfderiv_eq_inner_mvfderiv, g.cone.inner_eq] at hi
    simpa only [mvfderiv_parametrization_link (hs.mdifferentiableAt two_ne_zero),
      g.cone_inner_eq_mvfderiv, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      r, one_smul, one_pow, one_mul, zero_mul, zero_add, hlink hf, g.inner_eq] using hi
  · intro h
    -- The induced cone metric follows from the isometric link metric.
    have hf' : ContMDiff I 𝓘(ℝ, F) 2 (incl ∘ f) := contMDiff_coe_sphere.comp h.contMDiff
    refine ⟨isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F),
      contMDiff_parametrization hf', ?_, (hzero h.contMDiff).mpr h.meanCurvatureVector_eq_zero⟩
    intro p v w
    rw [inner_mfderiv_eq_inner_mvfderiv, g.cone.inner_eq]
    exact (cone_inner_eq_inner_mvfderiv_parametrization (hf'.mdifferentiableAt two_ne_zero)
      (Filter.Eventually.of_forall fun x ↦ norm_eq_of_mem_sphere (f x))
      (fun a b ↦ by rw [← hlink h.contMDiff, h.inner_mfderiv, g.inner_eq]) v w).symm

end TauCeti.Manifold.Cone
