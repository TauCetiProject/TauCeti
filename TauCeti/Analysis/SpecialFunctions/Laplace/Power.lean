/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.LaplaceTransform.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.LaplaceTransform.Elementary

/-!
# Exponential-growth Laplace integrability and polar functions

Integrability of complex Laplace transforms on `(0, ∞)` for exponentially bounded functions and the
Tauberian/Landau polar predicate built on `TauCeti.HasLaplace`:

* `TauCeti.integrableOn_mul_exp_neg_mul_Ioi`: if `E : ℝ → ℝ` is measurable with exponential growth
  `|E v| ≤ C * Real.exp (a * v)` on `[0, ∞)` and `a < s.re`, then
  `v ↦ (E v : ℂ) * Complex.exp (-s * v)` is integrable on `Set.Ioi 0`.
* `TauCeti.IsPolar`: the Tauberian/Landau predicate asserting that `E : ℝ → ℝ` is measurable with
  `|E v| ≤ C * Real.exp v` on `[0, ∞)` and that `HasLaplace (fun v ↦ (E v : ℂ)) (s - 1) (Φ s)`
  for `2 < s.re` with a meromorphic continuation `Φ` on `ℂ` having at most simple poles of residue
  `r ρ` in `0 < ρ.re`.
* `TauCeti.isPolar_const_one`: witness that `E v = 1` is polar with continuation `Φ(s) = (s - 1)⁻¹`
  and residue `1` at `ρ = 1` and `0` elsewhere.

## Provenance

Adapted from `New.IsPolar` and `New.integrableOn_laplace_of_abs_le` in
`grh/src/Lib/Analytic/EntireLFunction.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/Analytic/EntireLFunction.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalizing the exponential growth
integrability bound from rate `a = 1` to arbitrary `a : ℝ` and expressing `IsPolar` via
`TauCeti.HasLaplace`.
-/

public section

namespace TauCeti

open Complex Set Filter MeasureTheory Topology Real

/-- If `E : ℝ → ℝ` is measurable with `|E v| ≤ C * Real.exp (a * v)` for all `v ≥ 0`, then
`v ↦ (E v : ℂ) * Complex.exp (-s * v)` is integrable on `Set.Ioi 0` whenever `a < s.re`. -/
theorem integrableOn_mul_exp_neg_mul_Ioi {E : ℝ → ℝ} {C a : ℝ} {s : ℂ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp (a * v)) (hs : a < s.re) :
    IntegrableOn (fun v : ℝ ↦ (E v : ℂ) * Complex.exp (-s * v)) (Ioi 0) := by
  have hneg : a - s.re < 0 := sub_neg.2 hs
  refine ((integrableOn_exp_mul_Ioi hneg 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc ‖(E v : ℂ) * Complex.exp (-s * v)‖
      = |E v| * Real.exp (-s.re * v) := by simp [Complex.norm_exp]
    _ ≤ C * Real.exp (a * v) * Real.exp (-s.re * v) := by
        exact mul_le_mul_of_nonneg_right (hE_growth v hv.le) (Real.exp_pos _).le
    _ = C * Real.exp ((a - s.re) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- `E : ℝ → ℝ` is *polar* with residue function `r : ℂ → ℂ` if `E` is measurable, satisfies
`|E v| ≤ C * Real.exp v` for all `v ≥ 0`, and its Laplace transform `HasLaplace (E · : ℂ) (s - 1)`
continues from `2 < s.re` to a meromorphic function `Φ` on `ℂ` whose poles in `0 < ρ.re` are at
most simple with residue `r ρ`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → HasLaplace (fun v ↦ (E v : ℂ)) (s - 1) (Φ s)) ∧
    ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

/-- The constant function `1` is polar with continuation `s ↦ (s - 1)⁻¹` and residue `1` at `1`
and `0` elsewhere. -/
theorem isPolar_const_one :
    IsPolar (fun _ ↦ (1 : ℝ)) (fun ρ ↦ if ρ = 1 then 1 else 0) := by
  classical
  refine ⟨measurable_const, 1, fun s ↦ (s - 1)⁻¹, ?_, ?_, ?_, ?_⟩
  · intro s
    fun_prop
  · intro v hv
    simpa using Real.one_le_exp hv
  · intro s hs
    have hre : 0 < (s - 1).re := by simp; linarith
    simpa using hasLaplace_one hre
  · intro ρ _
    by_cases hρ : ρ = 1
    · subst hρ
      simp only [↓reduceIte]
      have h_ev : (fun z : ℂ ↦ (z - 1) * (z - 1)⁻¹) =ᶠ[𝓝[≠] (1 : ℂ)] fun _ ↦ (1 : ℂ) :=
        eventually_nhdsWithin_of_forall fun z hz ↦ mul_inv_cancel₀ (sub_ne_zero.mpr hz)
      exact tendsto_const_nhds.congr' h_ev.symm
    · simp only [hρ, ↓reduceIte]
      have hcont : ContinuousAt (fun z : ℂ ↦ (z - ρ) * (z - 1)⁻¹) ρ :=
        (continuousAt_id.sub continuousAt_const).mul
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hρ))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end TauCeti
