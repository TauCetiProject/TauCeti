/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
import Mathlib.Analysis.Complex.SqrtDeriv
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.Constant
import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure.Density

/-!
# The spectral measure of a real constant potential

For a real constant potential `q = c` the Weyl function `m(z) = z / (c + √(c² - z²))`
(`TauCeti.diracWeylFunction_ofReal_const`) extends continuously to the punctured interval
`(-|c|, |c|) \ {0}`, with real values there. Since the density of the Neumann spectral measure is
the nontangential boundary value of `Im m` almost everywhere, it vanishes almost everywhere on
`(-|c|, |c|)` (`TauCeti.ae_rnDeriv_diracSpectralMeasure_ofReal_const_eq_zero`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- For a real constant potential `q = c`, the density of the Neumann spectral measure vanishes
almost everywhere on `(-|c|, |c|)`. -/
theorem ae_rnDeriv_diracSpectralMeasure_ofReal_const_eq_zero (c : ℝ) :
    ∀ᵐ x, |x| < |c| →
      ((diracSpectralMeasure fun _ ↦ (c : ℂ)).rnDeriv volume x).toReal = 0 := by
  filter_upwards [ae_tendsto_nontangentialFilter_im_diracWeylFunction
    (q := fun _ ↦ (c : ℂ)) (locallyIntegrableOn_const _), Measure.ae_ne volume 0] with x hx hx0 hxc
  have := nontangentialFilter_neBot one_pos x
  have hpos : 0 < c ^ 2 - x ^ 2 := sub_pos.2 (sq_lt_sq.2 hxc)
  have hval : ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) = ((c ^ 2 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hroot : Complex.sqrt ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) = (√(c ^ 2 - x ^ 2) : ℝ) := by
    rw [hval, sqrt_ofReal_of_nonneg hpos.le]
  have hne : (c : ℂ) + Complex.sqrt ((c : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
    rw [hroot]
    norm_cast
    intro h0
    have hsq := Real.sq_sqrt hpos.le
    rw [eq_neg_of_add_eq_zero_right h0] at hsq
    exact hx0 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [neg_sq c]))
  -- The formula for `m` is continuous at `x`, with a real value.
  have hsqrt : ContinuousAt (fun z : ℂ ↦ Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2)) (x : ℂ) :=
    ContinuousAt.comp (g := Complex.sqrt)
      (continuousAt_sqrt (.inl (by rw [hval, ofReal_re]; exact hpos.le))) (by fun_prop)
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (z / (c + Complex.sqrt ((c : ℂ) ^ 2 - z ^ 2))).im) (x : ℂ) :=
    continuous_im.continuousAt.comp (continuousAt_id.div (continuousAt_const.add hsqrt) hne)
  refine tendsto_nhds_unique (hx 1) ?_
  have h := hcont.tendsto.mono_left (nontangentialFilter_le_nhds 1 x)
  rw [hroot, ← ofReal_add, ← ofReal_div, ofReal_im] at h
  refine h.congr' ?_
  filter_upwards [eventually_im_pos_nontangentialFilter 1 x] with z hz
  rw [diracWeylFunction_ofReal_const c hz]

end TauCeti
