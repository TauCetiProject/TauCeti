/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Basic
public import TauCeti.Dynamics.HyperbolicSet.Flow.Basic
public import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Roof
import TauCeti.Dynamics.HyperbolicSet.Flow.Suspension
import TauCeti.Dynamics.HyperbolicSet.Flow.TimeChange.Variable

/-!
# Suspensions of Anosov diffeomorphisms with a variable roof are Anosov flows

Let `φ` be a smooth Anosov diffeomorphism of a compact manifold `M`, and let `R` be a positive `C^n`
function on `M`, `1 ≤ n ≤ ∞`. The suspension flow of `φ` with roof `R`, realized on the smooth
mapping torus as the flow of `h ∂_t` for a positive `C^n` function `h`
(`TauCeti.RoofProfile.suspensionFlow`), is a time change of the suspension flow with roof `1`. That
flow is Anosov (`TauCeti.SmoothMappingTorus.isAnosovFlow_flow_of_isAnosov`), and time changes of
Anosov flows are Anosov (`TauCeti.IsAnosovFlow.of_generator_eq_smul`). So every positive `C^n` roof
gives an Anosov flow with `C^n` generator whose first return map to a fibre is `φ`, with return time
`R`.

## Main results

* `TauCeti.RoofProfile.isAnosovFlow_suspensionFlow`: the suspension flow with roof `R` is Anosov.
* `TauCeti.IsAnosov.exists_isAnosovFlow_isLeast_return`: the existence of an Anosov flow with
  return map `φ` and return time `R`.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  Chapter 17.
* R. Bowen, D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975), Section 1,
  p. 182, and Section 2, pp. 183–184.
-/

public section

open Bundle Function Set
open scoped Manifold ContDiff

namespace TauCeti

open SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [RiemannianBundle (TangentSpace I : M → Type _)]
  {φ : M ≃ₘ⟮I, I⟯ M} {R : M → ℝ}

/-- **Suspensions with a variable roof are Anosov flows.** Let `φ` be a smooth diffeomorphism of a
compact manifold that is Anosov for a continuous Riemannian metric, and let `R` be a `C¹` roof with
a profile. Then the suspension flow of `φ` with roof `R` is Anosov, for every continuous Riemannian
metric on the mapping torus. -/
theorem RoofProfile.isAnosovFlow_suspensionFlow [CompactSpace M]
    [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
    [IsContinuousRiemannianBundle (ℝ × E)
      (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
    (P : RoofProfile R) (h : IsAnosov I (φ.ofLE (m := 1) (by simp)))
    (hR : ContMDiff I 𝓘(ℝ) 1 R) : IsAnosovFlow (𝓘(ℝ).prod I) (P.suspensionFlow φ hR) :=
  (isAnosovFlow_flow_of_isAnosov φ h).of_generator_eq_smul
    (P.contMDiff_speed φ (n := 1) (by simp) hR) (P.speed_pos φ)
    (P.contMDiff_uncurry_suspensionFlow φ (n := 1) le_rfl hR) fun y ↦ by simp

/-- **Every positive roof is a return time of an Anosov flow.** Let `φ` be a smooth Anosov
diffeomorphism of a compact manifold `M`, and let `R` be a positive `C^n` function on `M`,
`1 ≤ n ≤ ∞`. Then the mapping torus of `φ` carries an Anosov flow, jointly `C^n` and with `C^n`
generator, whose first return to the fibre over `0` is `[0, x] ↦ [0, φ x]`, at time `R x`. -/
theorem IsAnosov.exists_isAnosovFlow_isLeast_return [LocallyCompactSpace M]
    [RiemannianBundle (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
    [IsContinuousRiemannianBundle (ℝ × E)
      (TangentSpace (𝓘(ℝ).prod I) : SmoothMappingTorus φ → Type _)]
    (h : IsAnosov I (φ.ofLE (m := 1) (by simp))) {n : ℕ∞} (hn : 1 ≤ n)
    (hR : ContMDiff I 𝓘(ℝ) n R) (hpos : ∀ x, 0 < R x) :
    ∃ ψ : Flow ℝ (SmoothMappingTorus φ), IsAnosovFlow (𝓘(ℝ).prod I) ψ ∧
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent n (fun y ↦
        (⟨y, ψ.generator (𝓘(ℝ).prod I) y⟩ :
          TangentBundle (𝓘(ℝ).prod I) (SmoothMappingTorus φ))) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) (𝓘(ℝ).prod I) n (uncurry ψ.toFun) ∧
      ∀ x, ψ (R x) (SmoothMappingTorus.mk φ 0 x) = SmoothMappingTorus.mk φ 0 (φ x) ∧
        IsLeast {τ : ℝ | 0 < τ ∧ ψ τ (SmoothMappingTorus.mk φ 0 x) ∈
          range (SmoothMappingTorus.mk φ 0)} (R x) := by
  have := h.compactSpace
  obtain ⟨P, -⟩ := RoofProfile.exists_base_lt hR.continuous hpos
  have hR₁ : ContMDiff I 𝓘(ℝ) 1 R := hR.of_le (by exact_mod_cast hn)
  refine ⟨P.suspensionFlow φ hR₁, P.isAnosovFlow_suspensionFlow h hR₁, ?_,
    P.contMDiff_uncurry_suspensionFlow φ hn hR,
    fun x ↦ ⟨P.suspensionFlow_roof_mk_zero φ hR₁ x, P.isLeast_return φ hR₁ x⟩⟩
  simpa using P.contMDiff_speed_smul_timeVectorField φ hR

end TauCeti
