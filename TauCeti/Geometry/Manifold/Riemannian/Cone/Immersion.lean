/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Immersion.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# The induced Riemannian metric of a spherical cone

The cone over a unit-length immersion in a real inner product space has
orthogonal radial and link directions. Its parametrization induces the
metric `dr² + r²g`, where `g` is the metric induced on the spherical link.
For the unit sphere, the cone differential is invertible at every positive radius.
-/

public noncomputable section

open Bundle ContinuousLinearMap Filter TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

section ConeMetric

variable [IsManifold I 1 M] {n : ℕ∞ω}
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)} {f : M → F}

/-- The cone metric is the inner product induced by the cone parametrization
whenever the link metric is induced by the link map. -/
theorem cone_inner_eq_inner_mvfderiv_parametrization
    {p : radiusDomain × M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    (h_unit : ∀ᶠ y in 𝓝 p.2, ‖f y‖ = 1)
    (h_link : ∀ a b : TangentSpace I p.2,
      g.inner p.2 a b = ⟪mvfderiv I f p.2 a, mvfderiv I f p.2 b⟫_ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (g.cone).inner p v w = ⟪mvfderiv (𝓘(ℝ).prod I) (parametrization f) p v,
      mvfderiv (𝓘(ℝ).prod I) (parametrization f) p w⟫_ℝ := by
  rw [g.cone_inner_eq_mvfderiv, h_link, inner_mvfderiv_parametrization hf h_unit]

/-- Isometry on link directions in the radius-one slice of the cone recovers the
metric induced by the link map. No unit-length hypothesis is needed for this restriction. -/
theorem inner_eq_inner_mvfderiv_of_cone
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f x)
    (hcone : ∀ v w : TangentSpace I x,
      g.cone.inner (⟨1, by simp⟩, x)
          ((tangentSpaceProdEquiv _).symm (0, v))
          ((tangentSpaceProdEquiv _).symm (0, w)) =
        ⟪mvfderiv (𝓘(ℝ).prod I) (parametrization f) (⟨1, by simp⟩, x)
            ((tangentSpaceProdEquiv _).symm (0, v)),
          mvfderiv (𝓘(ℝ).prod I) (parametrization f) (⟨1, by simp⟩, x)
            ((tangentSpaceProdEquiv _).symm (0, w))⟫_ℝ)
    (v w : TangentSpace I x) :
    g.inner x v w = ⟪mvfderiv I f x v, mvfderiv I f x w⟫_ℝ := by
  simpa only [g.cone_inner_eq_mvfderiv, ContinuousLinearEquiv.apply_symm_apply,
    mvfderiv_parametrization_link (p := (⟨1, by simp⟩, x)) hf, map_zero,
    one_pow, one_mul, zero_mul, zero_add, one_smul] using hcone v w

/-- The cone parametrization has injective derivative at each point where it induces
the cone metric. -/
theorem mfderiv_parametrization_injective
    {p : radiusDomain × M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    (h_unit : ∀ᶠ y in 𝓝 p.2, ‖f y‖ = 1)
    (h_link : ∀ a b : TangentSpace I p.2,
      g.inner p.2 a b = ⟪mvfderiv I f p.2 a, mvfderiv I f p.2 b⟫_ℝ) :
    Function.Injective (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ, F) (parametrization f) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra h
  have h_pos := (g.cone).pos p v h
  have hv' : mvfderiv (𝓘(ℝ).prod I) (parametrization f) p v = 0 := by
    rw [mvfderiv, comp_apply, hv, map_zero]
  rw [cone_inner_eq_inner_mvfderiv_parametrization hf h_unit h_link, hv', inner_zero_left] at h_pos
  exact (lt_irrefl 0) h_pos

/-- The positive-radius cone over a unit-length isometric link is an immersion. -/
theorem isImmersion_parametrization {m : ℕ∞ω} [I.Boundaryless] [IsManifold I m M]
    [FiniteDimensional ℝ F] (hm : 1 ≤ m) (hf : ContMDiff I 𝓘(ℝ, F) m f)
    (h_unit : ∀ x, ‖f x‖ = 1)
    (h_link : ∀ x (a b : TangentSpace I x),
      g.inner x a b = ⟪mvfderiv I f x a, mvfderiv I f x b⟫_ℝ) :
    _root_.Manifold.IsImmersion (𝓘(ℝ).prod I) 𝓘(ℝ, F) m (parametrization f) := by
  exact (contMDiff_parametrization hf).isImmersion_of_injective_mfderiv hm
    (fun p ↦ mfderiv_parametrization_injective ((hf p.2).mdifferentiableAt
      (zero_lt_one.trans_le hm).ne')
      (Eventually.of_forall h_unit) (h_link p.2))

/-- The standard Euclidean metric pulled back along the cone parametrization is the
warped cone metric of the induced link metric. -/
theorem pullback_parametrization_eq_cone [FiniteDimensional ℝ E]
    (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (h_unit : ∀ x, ‖f x‖ = 1)
    (h_link : ∀ x (a b : TangentSpace I x),
      g.inner x a b = ⟪mvfderiv I f x a, mvfderiv I f x b⟫_ℝ) :
    ((riemannianMetricVectorSpace F).ofLE (m := n) le_top).pullback (parametrization f)
        (contMDiff_parametrization hf)
        (fun p ↦ mfderiv_parametrization_injective ((hf p.2).mdifferentiableAt (by simp))
          (Eventually.of_forall h_unit) (h_link p.2)) = g.cone := by
  ext p v w
  rw [ContMDiffRiemannianMetric.pullback_inner, ContMDiffRiemannianMetric.ofLE_inner,
    riemannianMetricVectorSpace_inner]
  exact (cone_inner_eq_inner_mvfderiv_parametrization ((hf p.2).mdifferentiableAt (by simp))
    (Eventually.of_forall h_unit) (h_link p.2) v w).symm

end ConeMetric

section Sphere

open Metric (sphere)

variable {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)]

/-- The differential of the positive-radius unit-sphere parametrization is injective. -/
theorem mfderiv_parametrization_coe_sphere_injective
    (p : radiusDomain × sphere (0 : F) 1) :
    Function.Injective (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, F)
      (parametrization ((↑) : sphere (0 : F) 1 → F)) p) :=
  mfderiv_parametrization_injective
    ((contMDiff_coe_sphere (m := 1) p.2).mdifferentiableAt one_ne_zero)
    (Eventually.of_forall norm_eq_of_mem_sphere) (sphereRoundMetric_inner p.2)

/-- The differential of the positive-radius unit-sphere parametrization is invertible. -/
theorem isInvertible_mfderiv_parametrization_coe_sphere
    (p : radiusDomain × sphere (0 : F) 1) :
    (mfderiv (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, F)
      (parametrization ((↑) : sphere (0 : F) 1 → F)) p).IsInvertible := by
  have : FiniteDimensional ℝ F := .of_fact_finrank_eq_succ n
  refine (isInvertible_mfderiv_iff_injective ?_).2 (mfderiv_parametrization_coe_sphere_injective p)
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
    Fact.out (p := Module.finrank ℝ F = n + 1), add_comm]

end Sphere

end TauCeti.Manifold.Cone
