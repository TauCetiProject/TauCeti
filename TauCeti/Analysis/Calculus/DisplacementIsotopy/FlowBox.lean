/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension
public import TauCeti.Dynamics.Flow.TimeDependent.FlowBox

/-!
# Steering a time-dependent flow across a slab

Let `v` be a jointly `C¹` time-dependent vector field on a Banach space `E` whose suspension
`(τ, y) ↦ (1, v τ y)` is globally Lipschitz, with time-dependent flow `φ`, and let
`Ψ (τ, z) = (τ, φ(τ₀, τ) z)` be its flow box based at `τ₀` (`TauCeti.timeDependentFlowBox`). In
the coordinates of `Ψ` the suspension of `v` is the constant field `(1, 0)`. Steering that constant
field by the displacement isotopy `h_τ z = z + ρ(τ) • (h z - z)` of a map `h` close to the
identity, as in `TauCeti.Analysis.Calculus.DisplacementIsotopy.Suspension`, and carrying the result
back through `Ψ` gives the **steered field**

`v' = Ψ_* Z`, `v' τ y = v τ y + Dφ(τ₀, τ)(z) (Z_τ z)` with `z = φ(τ, τ₀) y`

(`TauCeti.timeDependentFlowBoxPushforward` of the generator `TauCeti.displacementIsotopyGenerator`).
Its suspension still advances the time coordinate at unit speed. It agrees with `v` outside the open
slab `τ₀ < τ < τ₁` when `ρ` is constant on each side of it
(`TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`). Its integral
curves include the images `t ↦ (t, φ(τ₀, t) (h_t w))` of the tracks of the isotopy
(`TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`), and for a
cutoff with `ρ τ₀ = 0` and `ρ τ₁ = 1` its transit map from the level `τ₀` to the level `τ₁` is
`φ(τ₀, τ₁) ∘ h`, where that of `v` is `φ(τ₀, τ₁)`
(`IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`).

So a prescribed endpoint map `h` close to the identity, inserted before the flow of `v` across a
slab of regular levels, is realized by a modification of `v` supported in that slab. The steered
field is as regular as its ingredients: `TauCeti.contDiff_timeDependentFlowBoxPushforward` with
`TauCeti.contDiff_displacementIsotopyGenerator` makes it `C^n` for a `C^(n+1)` field `v`, a `C^n`
map `h` and a `C^(n+1)` cutoff `ρ`, `1 ≤ n`.

## Main results

* `TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo`: the
  steered field is `v` outside the open slab.
* `TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator`: the curves
  `t ↦ (t, φ(τ₀, t) (h_t w))` are integral curves of the steered field.
* `IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator`: the
  transit map of the steered field across the slab is `φ(τ₀, τ₁) ∘ h`.

## References

* S. Smale, *On gradient dynamical systems*, Ann. of Math. **74** (1961), 199–206 (modifying a
  gradient-like field in a slab of regular levels to achieve transversality).
* M. Audin and M. Damian, *Théorie de Morse et homologie de Floer*, EDP Sciences, 2010,
  Lemme 2.2.8 (perturbing a pseudo-gradient field in a slab of regular levels).
-/

public section

open Set Function TauCeti
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K : ℝ≥0}
  {v : ℝ → E → E} {hv : LipschitzWith K (timeDependentSuspension v)} {τ₀ : ℝ}
  {h : E → E} {ρ : ℝ → ℝ} {c : ℝ≥0}

/-- **The steered field is `v` outside the slab**: if `ρ` is constant up to `τ₀` and from `τ₁` on,
the pushforward of the generator of the displacement isotopy by the flow box of `v` is `v` at every
time outside the open slab `(τ₀, τ₁)`. -/
theorem TauCeti.timeDependentFlowBoxPushforward_displacementIsotopyGenerator_of_notMem_Ioo
    (hu : LipschitzWith c fun z ↦ h z - z) (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) {τ₁ τ : ℝ}
    (hρ₀ : ∀ τ ≤ τ₀, ρ τ = ρ τ₀) (hρ₁ : ∀ τ, τ₁ ≤ τ → ρ τ = ρ τ₁) (hτ : τ ∉ Ioo τ₀ τ₁) :
    timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ) τ = v τ :=
  timeDependentFlowBoxPushforward_of_eq_zero hv τ₀ <|
    displacementIsotopyGenerator_of_notMem_Ioo hu hc hρ hρ₀ hρ₁ hτ

/-- **The tracks of the steered field**: for a jointly `C¹` field `v` and a differentiable `ρ`, the
curve `t ↦ (t, φ(τ₀, t) (h_t w))` is an integral curve of the suspension of the steered field. -/
theorem TauCeti.isIntegralCurve_timeDependentFlowBoxPushforward_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) (hu : LipschitzWith c fun z ↦ h z - z)
    (hc : c < 1) (hρ : ∀ τ, |ρ τ| ≤ 1) (hρd : Differentiable ℝ ρ) (w : E) :
    IsIntegralCurve (fun t ↦ (t, timeDependentFlow v hv τ₀ t (displacementIsotopy h ρ t w)))
      (fun _ ↦ timeDependentSuspension
        (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ))) := by
  rw [← isIntegralCurveOn_univ]
  have hΨ := (isIntegralCurveOn_univ.2
    (isIntegralCurve_timeDependentSuspension_displacementIsotopyGenerator hu hc hρ hρd w)
    ).timeDependentFlowBox_comp (hv := hv) (τ₀ := τ₀) hvs
  simpa [Function.comp_def] using hΨ

/-- **The transit map of the steered field across the slab is `φ(τ₀, τ₁) ∘ h`**: for a jointly
`C¹` field `v` and a `C¹` cutoff `ρ` with `ρ τ₀ = 0` and `ρ τ₁ = 1`, `τ₀ ≤ τ₁`, an integral curve
of the suspension of the steered field that is at `(τ₀, y)` at time `a` is at
`(τ₁, φ(τ₀, τ₁) (h y))` at time `a + (τ₁ - τ₀)`. -/
theorem IsIntegralCurveOn.apply_add_sub_eq_timeDependentFlow_of_displacementIsotopyGenerator
    (hvs : ContDiff ℝ 1 fun p : ℝ × E ↦ v p.1 p.2) {hu : LipschitzWith c fun z ↦ h z - z}
    {hc : c < 1} {hρ : ∀ τ, |ρ τ| ≤ 1} (hρc : ContDiff ℝ 1 ρ) {τ₁ : ℝ} (hρ₀ : ρ τ₀ = 0)
    (hρ₁ : ρ τ₁ = 1) (hτ : τ₀ ≤ τ₁) {η : ℝ → ℝ × E} {a : ℝ} {y : E}
    (hη : IsIntegralCurveOn η (fun _ ↦ timeDependentSuspension
      (timeDependentFlowBoxPushforward hv τ₀ (displacementIsotopyGenerator hu hc hρ)))
      (Icc a (a + (τ₁ - τ₀))))
    (ha : η a = (τ₀, y)) :
    η (a + (τ₁ - τ₀)) = (τ₁, timeDependentFlow v hv τ₀ τ₁ (h y)) := by
  -- In flow-box coordinates the curve is an integral curve of the steered constant field.
  have hγ := hη.timeDependentFlowBox_symm_comp hvs
  have hγa : ((timeDependentFlowBox hv τ₀).symm ∘ η) a = (τ₀, y) := by simp [ha]
  have hend := hγ.apply_add_sub_eq_of_displacementIsotopyGenerator hρc hρ₀ hρ₁ hτ hγa
  rw [comp_apply, Homeomorph.symm_apply_eq] at hend
  simpa using hend
