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
# The spectral measure of a constant potential

For a constant potential `q = c` the Weyl function `m(z) = (z + Im c) / (Re c + √(|c|² - z²))`
(`TauCeti.diracWeylFunction_const`) extends continuously to `(-|c|, |c|) \ {Im c, -Im c}`, with
real values there. Since the density of the Neumann spectral measure is the nontangential boundary
value of `Im m` almost everywhere, it vanishes almost everywhere on `(-|c|, |c|)`
(`TauCeti.ae_rnDeriv_diracSpectralMeasure_const_eq_zero`).
-/

public section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-- For a constant potential `q = c`, the density of the Neumann spectral measure vanishes almost
everywhere on `(-|c|, |c|)`. -/
theorem ae_rnDeriv_diracSpectralMeasure_const_eq_zero (c : ℂ) :
    ∀ᵐ x, |x| < ‖c‖ → ((diracSpectralMeasure fun _ ↦ c).rnDeriv volume x).toReal = 0 := by
  filter_upwards [ae_rnDeriv_diracSpectralMeasure_eq_im (q := fun _ ↦ c)
    (locallyIntegrableOn_const _), Measure.ae_ne volume c.im, Measure.ae_ne volume (-c.im)]
    with x hx hx1 hx2 hxc
  have hpos : 0 < ‖c‖ ^ 2 - x ^ 2 := sub_pos.2 (sq_lt_sq.2 (by rwa [abs_norm]))
  have hval : ((‖c‖ : ℂ) ^ 2 - (x : ℂ) ^ 2) = ((‖c‖ ^ 2 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hroot : Complex.sqrt ((‖c‖ : ℂ) ^ 2 - (x : ℂ) ^ 2) = (√(‖c‖ ^ 2 - x ^ 2) : ℝ) := by
    rw [hval, sqrt_ofReal_of_nonneg hpos.le]
  have hne : (c.re : ℂ) + Complex.sqrt ((‖c‖ : ℂ) ^ 2 - (x : ℂ) ^ 2) ≠ 0 := by
    rw [hroot]
    norm_cast
    intro h0
    have hsq := Real.sq_sqrt hpos.le
    rw [eq_neg_of_add_eq_zero_right h0] at hsq
    have hx3 : x ^ 2 = c.im ^ 2 := by linarith [neg_sq c.re, sq_norm_sub_sq_re c]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 hx3).elim hx1 hx2
  -- The formula for `m` is continuous at `x`, with a real value.
  have hsqrt : ContinuousAt (fun z : ℂ ↦ Complex.sqrt ((‖c‖ : ℂ) ^ 2 - z ^ 2)) (x : ℂ) :=
    ContinuousAt.comp (g := Complex.sqrt)
      (continuousAt_sqrt (.inl (by rw [hval, ofReal_re]; exact hpos.le))) (by fun_prop)
  have hcont : ContinuousAt
      (fun z : ℂ ↦ (z + c.im) / (c.re + Complex.sqrt ((‖c‖ : ℂ) ^ 2 - z ^ 2))) (x : ℂ) :=
    (continuousAt_id.add continuousAt_const).div (continuousAt_const.add hsqrt) hne
  have h := hcont.tendsto.mono_left (nontangentialFilter_le_nhds 1 x)
  rw [hroot, ← ofReal_add, ← ofReal_add, ← ofReal_div] at h
  refine (hx 1 one_pos _ (h.congr' ?_)).trans (ofReal_im _)
  filter_upwards [eventually_im_pos_nontangentialFilter 1 x] with z hz
  rw [diracWeylFunction_const c hz]

end TauCeti
