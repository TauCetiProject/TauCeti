/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Asymptotics
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Dirichlet's test for improper integrals

Let `g` be locally integrable on `[a, ∞)` with bounded primitive `G(t) = ∫ₐᵗ g`, and let `φ` be a
`C¹` scalar function that tends to `0` at `∞` and whose derivative is integrable on `(a, ∞)`. Then
the improper integral `∫ₐ^∞ φ(t) g(t) dt` converges, and its value is `-∫ₐ^∞ φ'(t) G(t) dt`, where
the last integral converges absolutely. The product `φ g` need not be integrable on `(a, ∞)`.

## Main results

* `MeasureTheory.LocallyIntegrableOn.tendsto_intervalIntegral_smul_of_isBigO_one`: Dirichlet's
  test.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

/-- **Dirichlet's test for improper integrals.** Let `g` be locally integrable on `[a, ∞)`, let its
primitive `T ↦ ∫ₐᵀ g` be bounded as `T → ∞`, and let `φ` be a `C¹` scalar function that tends to `0`
at `∞` and whose derivative is integrable on `(a, ∞)`. Then `∫ₐᵀ φ(t) g(t) dt` tends to
`-∫ₐ^∞ φ'(t) (∫ₐᵗ g) dt` as `T → ∞`. -/
theorem MeasureTheory.LocallyIntegrableOn.tendsto_intervalIntegral_smul_of_isBigO_one
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    {φ : ℝ → 𝕜} {g : ℝ → E} {a : ℝ} (hg : LocallyIntegrableOn g (Ici a))
    (hG : (fun T : ℝ ↦ ∫ t in a..T, g t) =O[atTop] (1 : ℝ → ℝ)) (hφ : ContDiff ℝ 1 φ)
    (hφ' : IntegrableOn (deriv φ) (Ioi a)) (hφ0 : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∫ t in a..T, φ t • g t) atTop
      (𝓝 (-∫ t in Ioi a, deriv φ t • ∫ s in a..t, g s)) := by
  have hint : IntegrableOn (fun t ↦ deriv φ t • ∫ s in a..t, g s) (Ioi a) :=
    hφ'.smul_of_continuousOn_of_isBigO_one Ioi_subset_Ici_self
      (hg.continuousOn_primitive_of_ordConnected ordConnected_Ici a) hG
  have hbdry : Tendsto (fun T : ℝ ↦ φ T • ∫ t in a..T, g t) atTop (𝓝 0) :=
    hφ0.zero_smul_isBoundedUnder_le (by simpa using hG.isBoundedUnder_le)
  have hlim := hbdry.sub (intervalIntegral_tendsto_integral_Ioi a hint tendsto_id)
  rw [zero_sub] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop a] with T hT
  rw [id, TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hT hφ
    (hg.integrableOn_uIcc_of_Ici hT).intervalIntegrable, sub_sub_cancel]
