/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.OfReal
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The upper incomplete Gamma function at one half

For real `x ≥ 0`, the upper incomplete Gamma function at shape `1/2` satisfies
`Γ(1/2, x) = √π · erfc(√x)`. For complex `z` with `Re z > 0`, it satisfies
`Γ(1/2, z²) = √π · erfc(z)` (DLMF 8.4.6). These identities relate the complementary
error function to the upper incomplete Gamma family.
-/

public section

open Filter Set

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
  have hlower : partialGamma (1 / 2) x =
      (Real.sqrt Real.pi : ℂ) * (TauCeti.Real.erf (Real.sqrt x) : ℂ) := calc
    _ = lowerIncompleteGamma (1 / 2) x :=
      (lowerIncompleteGamma_ofReal_eq_partialGamma _ hre hx).symm
    _ = _ := by rw [lowerIncompleteGamma_def, Gamma_one_half_eq_sqrt, hP, ← herf]
  have hsum := partialGamma_add_upperIncompleteGamma hre hx
  rw [hlower, Gamma_one_half_eq_sqrt] at hsum
  rw [TauCeti.Real.erfc_def]
  push_cast
  linear_combination hsum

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
  have h₁ : ((1 : ℝ) : ℂ) ∈ U := by
    norm_num [U]
  refine hΓ.differentiableOn.eqOn_of_frequently_ofReal_eq hE.differentiableOn
    (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0).isPreconnected h₁ ?_ hz
  refine (eventually_nhdsWithin_of_eventually_nhds
    ((lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).mono ?_)).frequently
  intro x hx
  simpa only [ofReal_pow, ofReal_mul, Real.sqrt_sq hx.le, TauCeti.Complex.erfc_ofReal]
    using upperIncompleteGamma_half_ofReal_eq_erfc (sq_nonneg x)

end Complex
