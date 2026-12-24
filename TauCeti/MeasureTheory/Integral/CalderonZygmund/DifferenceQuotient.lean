/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.CauchyKernel
import TauCeti.Analysis.Complex.LipschitzCurve
import TauCeti.Analysis.Contour.Cycle.Grid
import TauCeti.Analysis.Contour.Cycle.Residue

/-!
# Holomorphic functions of difference quotients as integrals of Cauchy kernels

Let `h : ℝ → ℝ` be `L`-Lipschitz and let `F` be holomorphic on an open neighbourhood `U` of
`[-L, L]` in `ℂ`, with values in a complex Banach space. The kernel
`(x - y)⁻¹ • F ((h x - h y) / (x - y))` is an integral over a contour in `U \ [-L, L]` of the Cauchy
kernels of the curves `s ↦ ζ * s - h s`, with weight `F ζ`. By
`LipschitzWith.exists_infDist_mul_sub_le_re`, a rotation of each of these curves is accretive.

## Main results

* `TauCeti.Contour.Cycle.integral_cauchyCurveKernel_smul`: the integral of `F ζ` times these Cauchy
  kernels at `(x, y)`, for `F` holomorphic on any open `U` and any `h : ℝ → ℂ`, over a cycle in `U`
  that is null-homologous in `U` and avoids `(h x - h y) / (x - y)`.
* `TauCeti.exists_cycle_inv_smul_apply_div_eq_integral`: the representation, over one cycle
  in `U \ [-L, L]` for all `F` and all `h`.

## References

* R. R. Coifman, A. McIntosh and Y. Meyer, *L'intégrale de Cauchy définit un opérateur borné sur
  `L²` pour les courbes lipschitziennes*, Ann. of Math. (2) **116** (1982), 361–387.
-/

public section

open Complex Set
open scoped NNReal Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ}

/-- **Cauchy kernels of the curves `s ↦ ζ * s - h s`, integrated over a cycle.** Let `F` be
holomorphic on an open set `U` with values in a complex Banach space, and let `Γ` be a cycle in `U`
that is null-homologous in `U`. For `h : ℝ → ℂ` and real `x`, `y` such that
`q = (h x - h y) / (x - y)` is not on the trace of `Γ`, the integral over `ζ ∈ Γ` of
`((ζ * x - h x) - (ζ * y - h y))⁻¹ • F ζ` is `2πi` times the winding number of `Γ` about `q` times
`(x - y)⁻¹ • F q`. For `x = y`, `q = 0` and both sides are `0`. -/
theorem Contour.Cycle.integral_cauchyCurveKernel_smul (hU : IsOpen U) {F : ℂ → E}
    (hF : DifferentiableOn ℂ F U) {Γ : Contour.Cycle} (hΓU : Γ.IsIn U) (hΓ : Γ.IsNullHomologous U)
    {h : ℝ → ℂ} {x y : ℝ} (hq : (h x - h y) / (x - y) ∉ Γ.trace) :
    integral (fun ζ ↦ cauchyCurveKernel (fun s ↦ ζ * s - h s) x y • F ζ) Γ =
      (2 * π * I * windingNumber ((h x - h y) / (x - y)) Γ) •
        ((x : ℂ) - y)⁻¹ • F ((h x - h y) / (x - y)) := by
  have hker (ζ : ℂ) : cauchyCurveKernel (fun s ↦ ζ * s - h s) x y • F ζ =
      ((x : ℂ) - y)⁻¹ • (ζ - (h x - h y) / (x - y))⁻¹ • F ζ := by
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hmul : ((x : ℂ) - y) * (ζ - (h x - h y) / (x - y)) = ζ * x - h x - (ζ * y - h y) := by
      rw [mul_sub, mul_div_cancel₀ _ (sub_ne_zero.2 (ofReal_injective.ne hxy))]
      ring
    rw [cauchyCurveKernel_apply, smul_smul, ← mul_inv, hmul]
  simp only [hker]
  rw [integral_smul, cauchyIntegralFormula_smul_nullHomologous hU hF hΓU hΓ hq, smul_comm]

/-- **Contour representation of a holomorphic function of difference quotients.** Let `U ⊆ ℂ` be
open and contain `[-L, L]`. There is a cycle `Γ` in `U \ [-L, L]` such that, for every `F`
holomorphic on `U` with values in a given complex Banach space, every `L`-Lipschitz `h : ℝ → ℝ` and
all real `x`, `y`, the kernel `(x - y)⁻¹ • F ((h x - h y) / (x - y))` is `(2πi)⁻¹` times the
integral over `ζ ∈ Γ` of `F ζ` times the Cauchy kernel of `s ↦ ζ * s - h s` at `(x, y)`. -/
theorem exists_cycle_inv_smul_apply_div_eq_integral (hU : IsOpen U) {L : ℝ≥0}
    (hLU : ofReal '' Icc (-(L : ℝ)) L ⊆ U) :
    ∃ Γ : Contour.Cycle, Γ.IsIn (U \ ofReal '' Icc (-(L : ℝ)) L) ∧
      ∀ F : ℂ → E, DifferentiableOn ℂ F U → ∀ h : ℝ → ℝ, LipschitzWith L h → ∀ x y : ℝ,
        ((x : ℂ) - y)⁻¹ • F ((h x - h y) / (x - y)) = (2 * π * I : ℂ)⁻¹ •
          Contour.Cycle.integral (fun ζ ↦ cauchyCurveKernel (fun s ↦ ζ * s - h s) x y • F ζ) Γ := by
  obtain ⟨Γ, hΓU, hΓ, hw⟩ :=
    (isCompact_Icc.image continuous_ofReal).exists_cycle_windingNumber_eq_one hU hLU
  refine ⟨Γ, hΓU, fun F hF h hh x y ↦ ?_⟩
  have hq := hh.sub_div_sub_mem_ofReal_image_Icc x y
  have hint := Contour.Cycle.integral_cauchyCurveKernel_smul (h := fun s ↦ (h s : ℂ)) hU hF
    (hΓU.mono sdiff_subset) hΓ fun ht ↦ (Contour.Cycle.isIn_iff.1 hΓU ht).2 hq
  rw [hint, hw _ hq, mul_one, inv_smul_smul₀ two_pi_I_ne_zero]

end TauCeti
