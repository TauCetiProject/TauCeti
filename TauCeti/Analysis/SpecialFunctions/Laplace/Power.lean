/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Moments.ComplexMGF

/-!
# Complex Laplace transforms of powers and exponentially bounded functions

Integrability and exact evaluation of complex Laplace transforms on `(0, ∞)`:

* `TauCeti.integrableOn_mul_exp_neg_mul_Ioi`: if `E : ℝ → ℝ` is measurable with exponential growth
  `|E v| ≤ C * Real.exp (a * v)` on `[0, ∞)` and `a < s.re`, then
  `v ↦ (E v : ℂ) * Complex.exp (-s * v)` is integrable on `Set.Ioi 0`.
* `TauCeti.integral_pow_mul_cexp_neg_mul_Ioi`: for `0 < s.re` and `k : ℕ`,
  `∫ t in Set.Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1)`.
* `TauCeti.IsPolar`: the Tauberian/Landau predicate asserting that `E : ℝ → ℝ` is measurable with
  `|E v| ≤ C * Real.exp v` on `[0, ∞)` and that `∫ v in Set.Ioi 0, E v * exp ((1 - s) * v)`
  continues from `2 < s.re` to a meromorphic function on `ℂ` with at most simple poles of residue
  `r ρ` in `0 < ρ.re`.
* `TauCeti.isPolar_const_one`: witness that `E v = 1` is polar with continuation `Φ(s) = (s - 1)⁻¹`
  and residue `1` at `ρ = 1` and `0` elsewhere.

## Provenance

Adapted from `New.IsPolar`, `New.integrableOn_laplace_of_abs_le`, and `New.laplace_pow` in
`grh/src/Lib/Analytic/EntireLFunction.lean`
(https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/Analytic/EntireLFunction.lean)
of `grh-lean` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalizing the exponential growth
integrability bound from rate `a = 1` to arbitrary `a : ℝ`.
-/

public section

namespace TauCeti

open Complex Set Filter MeasureTheory ProbabilityTheory Nat Topology Real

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

/-- **Complex Laplace transform of a power.** For `0 < s.re` and `k : ℕ`,
`∫ t in Set.Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1)`. -/
theorem integral_pow_mul_cexp_neg_mul_Ioi {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  have h_lhs :
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) =
        iteratedDeriv k (complexMGF id μ) (-s) := by
    simpa [μ, mul_comm] using (iteratedDeriv_complexMGF h_int k).symm
  rw [h_lhs,
    h_eq.iteratedDeriv_of_isOpen (isOpen_lt Complex.continuous_re continuous_const) k hs_neg]
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos hs
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 hs_ne), neg_pow s, pow_succ]
  field_simp

/-- `E : ℝ → ℝ` is *polar* with residue function `r : ℂ → ℂ` if `E` is measurable, satisfies
`|E v| ≤ C * Real.exp v` for all `v ≥ 0`, and its Laplace transform
`∫ v in Set.Ioi 0, E v * Complex.exp ((1 - s) * v)` continues from `2 < s.re` to a meromorphic
function on `ℂ` whose poles in `0 < ρ.re` are at most simple with residue `r ρ`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, (E v : ℂ) * Complex.exp ((1 - s) * v)) ∧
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
    have h := integral_pow_mul_cexp_neg_mul_Ioi hre 0
    simpa [neg_sub] using h.symm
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
