/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import TauCeti.Analysis.Complex.Inner

/-!
# The hyperbolic sine and cosine integrals through `Ei` and `E₁`

On the positive real axis, `Shi(x) = (Ei(x) + E₁(x))/2` and `Chi(x) = (Ei(x) − E₁(x))/2`
(DLMF 6.5.3–6.5.4). Both follow from `Ei(x) = γ + ln x − Ein(−x)` and
`E₁(x) = −γ − ln x + Ein(x)` together with `Shi(z) = (Ein(z) − Ein(−z))/2` and
`Chi(z) = γ + ln z − (Ein(z) + Ein(−z))/2`.

## Main results

* `TauCeti.sinhIntegral_ofReal_eq_expIntegralEi_add_expIntegralE`,
  `TauCeti.coshIntegral_ofReal_eq_expIntegralEi_sub_expIntegralE`: DLMF 6.5.3–6.5.4,
  `Shi(x) = (Ei(x) + E₁(x))/2` and `Chi(x) = (Ei(x) − E₁(x))/2` for `x > 0`.

## References

* NIST *Digital Library of Mathematical Functions*, §6.5, <https://dlmf.nist.gov/6.5>.
-/

public section

noncomputable section

open Complex

namespace TauCeti

/-- **DLMF 6.5.3**: `Shi(x) = (Ei(x) + E₁(x))/2` for `x > 0`. -/
theorem sinhIntegral_ofReal_eq_expIntegralEi_add_expIntegralE {x : ℝ} (hx : 0 < x) :
    sinhIntegral x = (Real.expIntegralEi x + expIntegralE 1 x) / 2 := by
  rw [sinhIntegral_eq_expIntegralEin, Real.ofReal_expIntegralEi,
    expIntegralE_one (ofReal_mem_slitPlane.2 hx), ← ofReal_log hx.le]
  ring

/-- **DLMF 6.5.4**: `Chi(x) = (Ei(x) − E₁(x))/2` for `x > 0`. -/
theorem coshIntegral_ofReal_eq_expIntegralEi_sub_expIntegralE {x : ℝ} (hx : 0 < x) :
    coshIntegral x = (Real.expIntegralEi x - expIntegralE 1 x) / 2 := by
  rw [coshIntegral_eq_cosIntegralCin, cosIntegralCin_eq_expIntegralEin, Real.ofReal_expIntegralEi,
    expIntegralE_one (ofReal_mem_slitPlane.2 hx), ← ofReal_log hx.le, neg_mul, I_mul_I_mul,
    neg_neg]
  ring

end TauCeti
