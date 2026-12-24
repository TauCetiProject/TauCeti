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
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Integrals of derivatives along translations

Let `μ` be an s-finite right-invariant measure on a group `G` and `γ : ℝ → G` a measurable map.
If `F` is integrable and, at almost every `g`, the function `t ↦ F (g * γ t)` has derivative
`F' (g * γ t)` for `t ∈ [0, 1]`, then `∫ F' dμ = 0`: by the fundamental theorem of calculus and
Fubini's theorem, `∫ F' dμ = ∫ (F (g * γ 1) - F (g * γ 0)) dμ(g)`, which vanishes by right
invariance. For
`γ t = exp (t Y)` on a Lie group this says that the integral of a right derivative `R_Y F`
vanishes.

Inversion of `G` turns this into the statement for left translations and left-invariant measures:
if `t ↦ F (γ t * g)` has derivative `F' (γ t * g)`, then `∫ F' dμ = 0`. When `γ` is a one-parameter
subgroup this is the infinitesimal form of left invariance, from which the Schwinger–Dyson
equations of a compact matrix group are derived.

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
with `F'` continuous along them; here `G` is any group with a measurable multiplication and `γ`
any measurable map, `F'` need not be integrable (otherwise its integral is `0` by definition), and
the integrability of `F'` along almost every curve follows from Fubini's theorem.
-/

public section

open Set

namespace MeasureTheory

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure G} [SFinite μ]

/-- The integral of a derivative along right translations vanishes: let `γ : ℝ → G` be
measurable, and let `F` be integrable for a right-invariant s-finite measure `μ`. If, at almost
every `g`, the function `t ↦ F (g * γ t)` has derivative `F' (g * γ t)` at every `t ∈ [0, 1]`,
then `∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive right translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a right-invariant s-finite measure `μ`.
If, at almost every `g`, the function `t ↦ F (g + γ t)` has derivative `F' (g + γ t)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_right [μ.IsMulRightInvariant] {γ : ℝ → G}
    (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (g * γ s)) (F' (g * γ t)) t) :
    ∫ g, F' g ∂μ = 0 := by
  -- without completeness or integrability the integral is `0` by definition
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hF' : Integrable F' μ
  swap
  · exact integral_undef hF'
  -- `(t, g) ↦ (t, g * γ t)` preserves `volume.restrict (Ioc 0 1) × μ`
  have h_pres : MeasurePreserving (fun p : ℝ × G ↦ (p.1, p.2 * γ p.1))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) :=
    (MeasurePreserving.id _).skew_product (g := fun t g ↦ g * γ t)
      (measurable_snd.mul (hγ.comp measurable_fst))
      (.of_forall fun t ↦ map_mul_right_eq_self μ (γ t))
  -- so `t ↦ F' (g * γ t)` is integrable on `[0, 1]` for almost every `g`
  have h_int : ∀ᵐ g ∂μ, IntegrableOn (fun t ↦ F' (g * γ t)) (Ioc 0 1) :=
    (h_pres.integrable_comp_of_integrable (hF'.comp_snd _)).prod_left_ae
  -- the fundamental theorem of calculus along the curves `t ↦ g * γ t`
  have h_ftc : ∀ᵐ g ∂μ,
      ∫ t in Ioc (0 : ℝ) 1, F' (g * γ t) = F (g * γ 1) - F (g * γ 0) := by
    filter_upwards [h_int, h_deriv] with g hg hd
    rw [← intervalIntegral.integral_of_le zero_le_one]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hd t (by simpa [uIcc_of_le zero_le_one] using ht))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hg)
  -- averaging over `t ∈ (0, 1]` (`integral_eq_of_probability_mean`)
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  calc ∫ g, F' g ∂μ = ∫ g, (F (g * γ 1) - F (g * γ 0)) ∂μ :=
        integral_eq_of_probability_mean (T := fun t g ↦ g * γ t)
          (measurable_snd.mul (hγ.comp measurable_fst))
          (.of_forall fun t ↦ map_mul_right_eq_self μ (γ t)) hF' h_ftc
    _ = 0 := by
      rw [integral_sub (hF.comp_mul_right _) (hF.comp_mul_right _), integral_mul_right_eq_self,
        integral_mul_right_eq_self, sub_self]

/-- The integral of a derivative along left translations vanishes: let `γ : ℝ → G` be measurable,
and let `F` be integrable for a left-invariant s-finite measure `μ`. If, at almost every `g`, the
function `t ↦ F (γ t * g)` has derivative `F' (γ t * g)` at every `t ∈ [0, 1]`, then
`∫ F' dμ = 0`. -/
@[to_additive /-- The integral of a derivative along additive left translations vanishes: let
`γ : ℝ → G` be measurable, and let `F` be integrable for a left-invariant s-finite measure `μ`.
If, at almost every `g`, the function `t ↦ F (γ t + g)` has derivative `F' (γ t + g)` at every
`t ∈ [0, 1]`, then `∫ F' dμ = 0`. -/]
theorem integral_eq_zero_of_hasDerivAt_mul_left [MeasurableInv G] [μ.IsMulLeftInvariant]
    {γ : ℝ → G} (hγ : Measurable γ) {F F' : G → E} (hF : Integrable F μ)
    (h_deriv : ∀ᵐ g ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ F (γ s * g)) (F' (γ t * g)) t) :
    ∫ g, F' g ∂μ = 0 := by
  have hinv : MeasurePreserving Inv.inv μ.inv μ := ⟨measurable_inv, μ.inv_inv⟩
  -- `g ↦ F g⁻¹` has derivative `g ↦ F' g⁻¹` along the right translations by `(γ t)⁻¹`
  rw [← μ.inv_inv, TauCeti.integral_inv_measure]
  refine integral_eq_zero_of_hasDerivAt_mul_right (F := fun g ↦ F g⁻¹) hγ.inv
    (hinv.integrable_comp_of_integrable hF) ?_
  simpa only [mul_inv_rev, Pi.inv_apply, inv_inv] using hinv.quasiMeasurePreserving.ae h_deriv

end MeasureTheory
