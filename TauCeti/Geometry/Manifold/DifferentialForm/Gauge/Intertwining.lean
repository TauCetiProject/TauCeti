/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature

/-!
# Coefficient maps intertwining two covariant derivatives

Let `A` be a one-form with values in a Lie algebra `𝔨` and `A'` a one-form with values in a Lie
algebra `𝔩`, on the same manifold. A coefficient map `L : 𝔨 → 𝔩` is not assumed to preserve
brackets, and `A'` is not assumed to be `L ∘ A`. If only

`L [A(v), a] = [A'(v), L a]`

for every tangent vector `v` and every `a ∈ 𝔨`, then `L` already carries `d_A` to `d_{A'}`, on
functions and on one-forms.

This applies when `L` is a linear map between representations rather than a homomorphism of Lie
algebras. For a homomorphism `φ : G → H` with differential `dφ : 𝔤 → 𝔥`, a `G`-equivariant linear
map `N : 𝔤 → 𝔥` carries `d_A` to `d_{dφ ∘ A}`, and a `G`-equivariant linear map `r : 𝔥 → 𝔤`
carries `d_{dφ ∘ A}` to `d_A`.

## Main results

* `TauCeti.mapCoeff_gaugeCovariantDeriv_of_forall_apply`: `L ∘ d_A ξ = d_{A'} (L ∘ ξ)` for a
  function `ξ`.
* `TauCeti.mapCoeff_gaugeCovariantExtDeriv_of_forall_apply`: `L ∘ d_A b = d_{A'} (L ∘ b)` for a
  one-form `b`.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M 𝔨 𝔩 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
  {β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨} {β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩} {L : 𝔨 →L[ℝ] 𝔩}
  {A : SmoothForm I M 𝔨 1} {A' : SmoothForm I M 𝔩 1}

/-- If a coefficient map `L` satisfies `L [A(v), a] = [A'(v), L a]` for all `v` and `a`, it
carries the covariant derivative `d_A ξ` of a function to `d_{A'} (L ∘ ξ)`. Unlike in
`TauCeti.mapCoeff_gaugeCovariantDeriv`, `L` need not preserve brackets. -/
theorem mapCoeff_gaugeCovariantDeriv_of_forall_apply
    (hL : ∀ x v a, L (β (A.val x v) a) = β' (A'.val x v) (L a)) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β' A' (SmoothForm.mapCoeff L ξ) :=
  SmoothBundleForm.ext fun x v ↦ by
    rw [gaugeCovariantDeriv_val, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, gaugeCovariantDeriv_val, map_add,
      hL, mextDerivₗ_apply]

/-- If a coefficient map `L` satisfies `L [A(v), a] = [A'(v), L a]` for all `v` and `a`, it
carries the covariant exterior derivative `d_A b` of a one-form to `d_{A'} (L ∘ b)`. -/
theorem mapCoeff_gaugeCovariantExtDeriv_of_forall_apply
    (hL : ∀ x v a, L (β (A.val x v) a) = β' (A'.val x v) (L a)) (b : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCovariantExtDeriv β A b) =
      gaugeCovariantExtDeriv β' A' (SmoothForm.mapCoeff L b) :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, gaugeCovariantExtDeriv_val,
      ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, gaugeCovariantExtDeriv_val,
      map_add, map_sub, hL, mextDerivₗ_apply]

end TauCeti
