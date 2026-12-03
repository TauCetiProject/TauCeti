/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The upper incomplete Gamma function at one half

The nonnegative real formula `Complex.upperIncompleteGamma_half_ofReal_eq_erfc` follows from
`Complex.partialGamma_add_upperIncompleteGamma` and
`TauCeti.Real.erf_eq_regularizedGamma_half_sq`. The identity theorem extends it to
`Complex.upperIncompleteGamma_half_sq_eq_erfc` (DLMF 8.4.6).
-/

public section

open Set

namespace Complex

/-- The upper incomplete Gamma at shape `1/2` and nonnegative real argument `x` equals
`√π` times the complementary error function at `√x` (DLMF 8.4.6). -/
theorem upperIncompleteGamma_half_ofReal_eq_erfc {x : ℝ} (hx : 0 ≤ x) :
    upperIncompleteGamma (1 / 2) (x : ℂ) =
      (Real.sqrt Real.pi * TauCeti.Real.erfc (Real.sqrt x) : ℝ) := by
  have hre : 0 < (1 / 2 : ℂ).re := by norm_num
  have hP := regularizedGamma_ofReal (s := 1 / 2) (by norm_num) hx
  push_cast at hP
  have herf := TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg x)
  rw [Real.sq_sqrt hx] at herf
  have hsum := partialGamma_add_upperIncompleteGamma hre hx
  rw [← lowerIncompleteGamma_ofReal_eq_partialGamma _ hre hx, lowerIncompleteGamma_def,
    hP, ← herf, Gamma_one_half_eq_sqrt] at hsum
  -- Express the scaled complement as the difference of the two terms in the sum.
  rw [TauCeti.Real.erfc_def, ofReal_mul, ofReal_sub, ofReal_one, mul_sub, mul_one]
  exact eq_sub_of_add_eq' hsum

/-- **DLMF 8.4.6**: on the right half-plane, `Γ(1/2, z²) = √π erfc(z)`. -/
theorem upperIncompleteGamma_half_sq_eq_erfc {z : ℂ} (hz : 0 < z.re) :
    upperIncompleteGamma (1 / 2) (z ^ 2) =
      (Real.sqrt Real.pi : ℂ) * TauCeti.Complex.erfc z := by
  let U : Set ℂ := {w | 0 < w.re}
  have hsquare : MapsTo (fun w : ℂ => w ^ 2) U slitPlane := by
    intro w (hw : 0 < w.re)
    simpa only [pow_two] using TauCeti.mul_mem_slitPlane_of_re_pos hw hw
  have hΓ : AnalyticOnNhd ℂ (fun w : ℂ => upperIncompleteGamma (1 / 2) (w ^ 2)) U :=
    (analyticOnNhd_upperIncompleteGamma _).comp (by fun_prop) hsquare
  have hE : AnalyticOnNhd ℂ (fun w => (Real.sqrt Real.pi : ℂ) * TauCeti.Complex.erfc w) U :=
    analyticOnNhd_const.mul (fun w _ => TauCeti.Complex.differentiable_erfc.analyticAt w)
  have h₁ : (1 : ℂ) ∈ U := (by norm_num : 0 < (1 : ℂ).re)
  -- The real points strictly greater than 1 give an equality locus accumulating at 1.
  apply hΓ.eqOn_of_preconnected_of_mem_closure hE (convex_halfSpace_re_gt 0).isPreconnected h₁ _ hz
  have hclosure : (1 : ℂ) ∈ closure (ofReal '' Ioi (1 : ℝ)) := by
    have hone : (1 : ℝ) ∈ closure (Ioi 1) := by simp [closure_Ioi]
    simpa only [ofReal_one] using mem_closure_image continuous_ofReal.continuousAt hone
  refine closure_mono ?_ hclosure
  rintro _ ⟨x, hx, rfl⟩
  have hx' : 0 ≤ x := zero_le_one.trans hx.le
  refine ⟨?_, ?_⟩
  · simpa only [mem_ofPred_eq, ofReal_pow, ofReal_mul, Real.sqrt_sq hx',
      TauCeti.Complex.erfc_ofReal] using upperIncompleteGamma_half_ofReal_eq_erfc (sq_nonneg x)
  · simpa only [mem_singleton_iff, ← ofReal_one, ofReal_inj] using hx.ne'

end Complex
