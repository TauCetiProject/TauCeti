/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Inner

/-!
# The induced Riemannian metric of a spherical cone

The cone over a unit-length immersion in a real inner product space has
orthogonal radial and link directions. Its parametrization induces the
metric `dr² + r²g`, where `g` is the metric induced on the spherical link.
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

/-- At a point where the link has unit length locally, the cone pullback
pairs radial components with the flat real metric and link components with
the link pullback metric multiplied by the squared radius. -/
theorem inner_mvfderiv_parametrization
    {f : M → F} {p : radiusDomain × M} (hf : MDifferentiableAt I 𝓘(ℝ, F) f p.2)
    (h_unit : ∀ᶠ y in 𝓝 p.2, ‖f y‖ = 1) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    ⟪mvfderiv (𝓘(ℝ).prod I) (parametrization f) p v,
        mvfderiv (𝓘(ℝ).prod I) (parametrization f) p w⟫_ℝ =
      mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p v).1 *
        mvfderiv 𝓘(ℝ) (Subtype.val : radiusDomain → ℝ) p.1 (tangentSpaceProdEquiv p w).1 +
      (p.1 : ℝ) ^ 2 * ⟪mvfderiv I f p.2 (tangentSpaceProdEquiv p v).2,
        mvfderiv I f p.2 (tangentSpaceProdEquiv p w).2⟫_ℝ := by
  have hz (a : TangentSpace I p.2) : ⟪f p.2, mvfderiv I f p.2 a⟫_ℝ = 0 :=
    inner_mvfderiv_eq_zero_of_eventually_norm_eq hf h_unit a
  have hz' (a : TangentSpace I p.2) : ⟪mvfderiv I f p.2 a, f p.2⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (hz a)
  simp only [mvfderiv_parametrization_apply hf, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hz, hz', mul_zero, add_zero, zero_add,
    real_inner_self_eq_norm_sq, h_unit.self_of_nhds, one_pow, mul_one]
  ring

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

end TauCeti.Manifold.Cone
