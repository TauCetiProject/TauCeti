/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.InfiniteUnits

/-!
# Real coordinates and the infinite ideles

Let `W` be Weil data for a CM type `Φ` of a CM field `E`, with real scales `λ_w > 0`. Read through
the CM type, the units of the infinite adeles are the families `a` of units of `ℂ`
(`TauCeti.CMType.infiniteAdeleUnitsEquiv`). This file relates these coordinates to the real
coordinates of `W`: the real coordinate `a` of a line is the infinite adele `Φ⁻¹(λ a)`, and the
character `∏_w (y_w / |y_w|)^{2 μ_w}` and the norm `∏_w |y_w|²` at `y = Φ⁻¹(λ a)` are those at
`a`, the norm multiplied by `∏_w λ_w²`.

## Main results

* `TauCeti.WeilData.realCoord_eq_infiniteAdeleUnitsEquiv_symm`: the real coordinate `a` is
  `Φ⁻¹(λ a)`.
* `TauCeti.WeilData.prod_div_norm_zpow_mul_cpow_realScale`: the character and a power of the norm
  at `Φ⁻¹(λ a)`.

## References

Adapted from `New.Exchange.coneKernel_eq` in `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where these identities are steps of the
change of variables of the cone kernel.
-/

public section
noncomputable section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

/-- The real line coordinate `a` read as an infinite adele is `Φ⁻¹(λ a)`, for the real scales
`λ_w` of the Weil data. -/
theorem realCoord_eq_infiniteAdeleUnitsEquiv_symm (a : InfinitePlace E → ℂˣ) :
    W.realCoord (fun x : InfinitePlace E × Unit ↦ (a x.1 : ℂ)) () =
      (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E) := by
  apply Φ.infiniteAdeleHomeomorphPi.injective
  funext w
  rw [CMType.infiniteAdeleHomeomorphPi_apply, CMType.infiniteAdeleHomeomorphPi_apply,
    CMType.infiniteAdeleToComplex_infiniteAdeleUnitsEquiv_symm]
  simp [CMType.infiniteAdeleToComplex_apply]

/-- The character and the power of the norm at `Φ⁻¹(λ a)`: the angular factors do not see the
positive scales `λ_w`, and the norm is multiplied by `∏ λ_w²`. -/
theorem prod_div_norm_zpow_mul_cpow_realScale (μ : InfinitePlace E → ℤ)
    (a : InfinitePlace E → ℂˣ) (σ : ℂ) :
    (∏ w, (Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E) /
        ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
          ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
            InfiniteAdeleRing E)‖) ^ (2 * μ w)) *
      (((∏ w, ‖Φ.infiniteAdeleToComplex w (Φ.infiniteAdeleUnitsEquiv.symm
        ((fun w ↦ Units.mk0 (W.realScale w : ℂ) (W.ofReal_realScale_ne_zero w)) * a) :
          InfiniteAdeleRing E)‖ ^ 2 : ℝ) : ℂ) ^ σ) =
    (((∏ w, W.realScale w ^ 2 : ℝ) : ℂ) ^ σ) *
      ((∏ w, ((a w : ℂ) / ‖(a w : ℂ)‖) ^ (2 * μ w)) *
        (((∏ w, ‖(a w : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ σ)) := by
  simp only [CMType.infiniteAdeleToComplex_infiniteAdeleUnitsEquiv_symm, Pi.mul_apply,
    Units.val_mul, Units.val_mk0, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (W.realScale_pos _).le]
  have h_ang (w : InfinitePlace E) : (W.realScale w : ℂ) * a w / ((W.realScale w * ‖(a w : ℂ)‖ :
      ℝ) : ℂ) = (a w : ℂ) / ‖(a w : ℂ)‖ := by
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (W.ofReal_realScale_ne_zero w)]
  simp only [h_ang, mul_pow, Finset.prod_mul_distrib]
  rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow (by positivity)]
  ring

end TauCeti.WeilData
