/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.MeasurePreservingDeriv

/-!
# Integrals of derivatives along translations

Let `μ` be a right-invariant measure on a group `G` and `γ : ℝ → G` a measurable map. If `F` is
integrable and, at almost every `g`, the function `t ↦ F (g * γ t)` has derivative `F' (g * γ t)`
for `t ∈ [0, 1]`, then `∫ F' dμ = 0`. For `γ t = exp (t Y)` on a Lie group this says that the
integral of a right derivative `R_Y F` vanishes.

For left translations and left-invariant measures the statement is: if `t ↦ F (γ t * g)` has
derivative `F' (γ t * g)`, then `∫ F' dμ = 0`. When `γ` is a one-parameter subgroup this is the
infinitesimal form of left invariance, from which the Schwinger–Dyson equations of a compact matrix
group are derived.

Both are cases of `MeasureTheory.integral_eq_zero_of_hasDerivAt_comp`, the statement for any family
of measure-preserving maps.

## Main results

* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_right`: `∫ F' dμ = 0` for a derivative `F'`
  of `F` along the right translations by `γ t`, with the additive version
  `MeasureTheory.integral_eq_zero_of_hasDerivAt_add_right`.
* `MeasureTheory.integral_eq_zero_of_hasDerivAt_mul_left`: the same along the left translations by
  `γ t`, with the additive version `MeasureTheory.integral_eq_zero_of_hasDerivAt_add_left`.

## Provenance

The statement for right translations is adapted from `New.integral_eq_zero_of_hasDerivAt_expU` in
`src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). The source
states it for the one-parameter subgroups `t ↦ exp (t Y)` of `U(diag ε)` and its Haar measure,
with `F'` continuous along them; here `G` is any group with a measurable multiplication, `γ` any
measurable map and `μ` any right-invariant measure. The proof is that of the general statement in
`TauCeti.MeasureTheory.Integral.MeasurePreservingDeriv`.
-/

public section

open Set

namespace MeasureTheory

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G}

/-- The integral of a derivative along right translations vanishes: let `γ : ℝ → G` be
measurable, and let `F` be integrable for a right-invariant measure `μ`. If, at almost every `g`,
the function `t ↦ F (g * γ t)` has derivative `F' (g * γ t)` at every `t ∈ [0, 1]`, then
`∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive right translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a right-invariant measure `μ`. If, at
almost every `g`, the function `t ↦ F (g + γ t)` has derivative `F' (g + γ t)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_right [μ.IsMulRightInvariant] {γ : ℝ → G}
    (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (g * γ s)) (F' (g * γ t)) t) :
    ∫ g, F' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_comp (φ := fun t g ↦ g * γ t)
    (measurable_snd.mul (hγ.comp measurable_fst)) (fun t _ ↦ map_mul_right_eq_self μ (γ t)) hF
    h_deriv

/-- The integral of a derivative along left translations vanishes: let `γ : ℝ → G` be measurable,
and let `F` be integrable for a left-invariant measure `μ`. If, at almost every `g`, the function
`t ↦ F (γ t * g)` has derivative `F' (γ t * g)` at every `t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive left translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a left-invariant measure `μ`. If, at
almost every `g`, the function `t ↦ F (γ t + g)` has derivative `F' (γ t + g)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_left [μ.IsMulLeftInvariant] {γ : ℝ → G}
    (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (γ s * g)) (F' (γ t * g)) t) :
    ∫ g, F' g ∂μ = 0 :=
  integral_eq_zero_of_hasDerivAt_comp (φ := fun t g ↦ γ t * g)
    ((hγ.comp measurable_fst).mul measurable_snd) (fun t _ ↦ map_mul_left_eq_self μ (γ t)) hF
    h_deriv

end MeasureTheory
