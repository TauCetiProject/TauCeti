/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.RightTranslationDeriv

/-!
# Integrals of derivatives along left translations

Let `μ` be an s-finite left-invariant measure on a group `G` and `γ : ℝ → G` a measurable map.
If `F` is integrable and, at almost every `g`, the function `t ↦ F (γ t * g)` has derivative
`F' (γ t * g)` for `t ∈ [0, 1]`, then `∫ F' dμ = 0`. Inversion of `G` turns this into the statement
for right translations and right-invariant measures of
`TauCeti.MeasureTheory.Group.RightTranslationDeriv`.

When `γ` is a one-parameter subgroup this is the infinitesimal form of left invariance, from which
the Schwinger–Dyson equations of a compact matrix group are derived.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_left`: `∫ F' dμ = 0` for a derivative `F'`
  of `F` along the left translations by `γ t`, with the additive version
  `MeasureTheory.integral_eq_zero_of_hasDerivAt_add_left`.
-/

public section

open Set

namespace MeasureTheory

/-- The integral of a derivative along left translations vanishes: let `γ : ℝ → G` be measurable,
and let `F` be integrable for a left-invariant s-finite measure `μ`. If, at almost every `g`, the
function `t ↦ F (γ t * g)` has derivative `F' (γ t * g)` at every `t ∈ [0, 1]`, then
`∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive left translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a left-invariant s-finite measure `μ`.
If, at almost every `g`, the function `t ↦ F (γ t + g)` has derivative `F' (γ t + g)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_left {G E : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant] {γ : ℝ → G} (hγ : Measurable γ)
    {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (γ s * g)) (F' (γ t * g)) t) :
    ∫ g, F' g ∂μ = 0 := by
  have hinv : MeasurePreserving Inv.inv μ.inv μ := ⟨measurable_inv, μ.inv_inv⟩
  -- `g ↦ F g⁻¹` has derivative `g ↦ F' g⁻¹` along the right translations by `(γ t)⁻¹`
  rw [← μ.inv_inv, TauCeti.integral_inv_measure]
  refine integral_eq_zero_of_hasDerivAt_mul_right (F := fun g ↦ F g⁻¹) hγ.inv
    (hinv.integrable_comp_of_integrable hF) ?_
  simpa only [mul_inv_rev, Pi.inv_apply, inv_inv] using hinv.quasiMeasurePreserving.ae h_deriv

end MeasureTheory
