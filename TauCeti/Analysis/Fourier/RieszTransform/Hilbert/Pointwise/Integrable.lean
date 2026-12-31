/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Pointwise.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Absolutely convergent and divergent Hilbert transform integrals

The principal value `TauCeti.HasHilbertTransformAt f L x` is a limit of Bochner integrals of
`f(y) / (π (x - y))` over `{y | ε < |x - y|}`. This file treats the two cases in which no
cancellation at `x` is involved.

* If `f(y) / (x - y)` is integrable over the line, the principal value is the integral
  (`TauCeti.hasHilbertTransformAt_of_integrable_inv_sub_smul`).
* If the truncated integrals do not converge absolutely for small `ε`, for instance because `f` is
  not locally integrable or does not decay, they are `0` by the convention for Bochner integrals,
  and so is the principal value (`TauCeti.hasHilbertTransformAt_zero_of_not_integrableOn`).

## Main results

* `TauCeti.hasHilbertTransformAt_of_integrable_inv_sub_smul`: the absolutely convergent case.
* `TauCeti.hasHilbertTransformAt_zero_of_not_integrableOn`: the divergent case.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}

/-- If `f(y) / (x - y)` is integrable over the line, the principal value at `x` is the absolutely
convergent integral. -/
theorem hasHilbertTransformAt_of_integrable_inv_sub_smul
    (hf : Integrable fun y ↦ (x - y)⁻¹ • f y) :
    HasHilbertTransformAt f (Real.pi⁻¹ • ∫ y, (x - y)⁻¹ • f y) x := by
  rw [hasHilbertTransformAt_iff_tendsto]
  have h := (hf.integrableOn (s := univ)).tendsto_integral_sdiff_closedBall_nhdsGT
    (ξ := x) (by simp)
  rw [setIntegral_univ] at h
  refine (h.const_smul Real.pi⁻¹).congr fun ε ↦ ?_
  rw [hilbertTruncated_def]
  congr 3
  ext y
  simp [Real.dist_eq, abs_sub_comm y x]

/-- If for all small `ε > 0` the truncated integral at `x` does not converge absolutely, the
principal value at `x` is `0`, by the convention that such an integral is `0`. -/
theorem hasHilbertTransformAt_zero_of_not_integrableOn
    (hf : ∀ᶠ ε in 𝓝[>] 0, ¬IntegrableOn (fun y ↦ (x - y)⁻¹ • f y) {y : ℝ | ε < |x - y|}) :
    HasHilbertTransformAt f 0 x := by
  rw [hasHilbertTransformAt_iff_tendsto]
  refine tendsto_const_nhds.congr' (hf.mono fun ε hε ↦ ?_)
  simp only [hilbertTruncated_def, integral_undef hε, smul_zero]

end TauCeti
