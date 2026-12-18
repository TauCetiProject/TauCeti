/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Whittaker.Connection

/-!
# The irregular Coulomb function `h(ε, ℓ; r)`

For real `ε ≠ 0`, `ℓ : ℕ` and real `r ≠ 0`, the irregular Coulomb function of the variables
`(ε, r)` is (DLMF 33.14.7)

`h(ε, ℓ; r) = Re [Γ(ℓ + 1 - κ)/(π κ^ℓ) · (W_{κ,ℓ+1/2}(2r/κ)
  + (-1)^ℓ S(ε, r) Γ(ℓ + 1 + κ)/(2 (2ℓ + 1)!) · M_{κ,ℓ+1/2}(2r/κ))]`,

with `κ` of DLMF 33.14.6 (`TauCeti.coulombKappa`), Whittaker's functions `M_{κ,μ}` and `W_{κ,μ}`
on the principal branch, and the factor `S(ε, r)` of DLMF 33.14.8: `2 cos(π (-ε)^{-1/2})` for
`ε < 0 < r`, `0` for `ε < 0` and `r ≤ 0`, `exp(π ε^{-1/2})` for `ε ≥ 0` and `r > 0`, and
`exp(-π ε^{-1/2})` for `ε ≥ 0` and `r ≤ 0`. The argument `2r/κ` lies in the slit plane for
`ε ≠ 0` and `r ≠ 0`.

The value of `h` is a junk value at `ε = 0`, at `r = 0`, and at the poles of `Γ(ℓ + 1 - κ)`,
which occur exactly for `r > 0` and `ε = -1/n²` with `n > ℓ` (there `κ = n`, and Mathlib's
`Complex.Gamma` is `0` at its poles, so `h` vanishes near `r`).

Away from these values, `h` and the regular function `f(ε, ℓ; r)` (`TauCeti.coulombEnergyF`)
have the Wronskian `𝒲{h, f} = h f' - h' f = 2/π` (DLMF 33.14.16). Near a point `r ≠ 0` the
parameters `κ` and `S` are constant, so `h` is the real part of a holomorphic function of `r`,
and `f = κ^{ℓ+1} M_{κ,ℓ+1/2}(2r/κ)/(2ℓ + 1)!` is real; the Wronskian is the real part of the
complex one, which is a multiple of the Whittaker Wronskian `𝒲{M_{κ,μ}, W_{κ,μ}}`
(DLMF 13.14.26, `Complex.wronskian_whittakerM_whittakerW`).

## Main declarations

* `TauCeti.coulombStokesFactor`: the factor `S(ε, r)` (DLMF 33.14.8), with its four cases
  (`TauCeti.coulombStokesFactor_of_neg_of_pos`, `TauCeti.coulombStokesFactor_of_neg_of_nonpos`,
  `TauCeti.coulombStokesFactor_of_nonneg_of_pos`,
  `TauCeti.coulombStokesFactor_of_nonneg_of_nonpos`).
* `TauCeti.coulombEnergyH`: the irregular Coulomb function `h(ε, ℓ; r)` (DLMF 33.14.7).
* `TauCeti.two_mul_div_coulombKappa_mem_slitPlane`: `2r/κ` lies in the slit plane.
* `TauCeti.Gamma_natCast_add_one_sub_coulombKappa_ne_zero`: `Γ(ℓ + 1 - κ) ≠ 0` off the poles.
* `TauCeti.wronskian_coulombEnergyH_coulombEnergyF`: `𝒲{h, f} = 2/π` (DLMF 33.14.16).

## References

* *NIST Digital Library of Mathematical Functions*, [§33.14](https://dlmf.nist.gov/33.14),
  33.14.6–33.14.8 and 33.14.16.

The definitions follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Coulomb/Energy/Basic.lean` (`coulombSFactor`, `coulombEnergyHKappa`); there the Wronskian
DLMF 33.14.16 (`coulomb_wronskian_hf` in `DLMF/Coulomb/Energy/Properties.lean`) is stated without
proof, and the proof here is new.
-/

public section

noncomputable section

open Complex Filter Set
open scoped Nat Real Topology

namespace TauCeti

/-! ### The factor `S(ε, r)` -/

/-- The factor `S(ε, r)` of DLMF 33.14.8: `2 cos(π (-ε)^{-1/2})` for `ε < 0` and `r > 0`, `0`
for `ε < 0` and `r ≤ 0`, `exp(π ε^{-1/2})` for `ε ≥ 0` and `r > 0`, and `exp(-π ε^{-1/2})` for
`ε ≥ 0` and `r ≤ 0`. The values at `ε = 0` and at `r = 0` are junk values. -/
def coulombStokesFactor (ε r : ℝ) : ℝ :=
  if ε < 0 then (if 0 < r then 2 * Real.cos (π / Real.sqrt (-ε)) else 0)
  else if 0 < r then Real.exp (π / Real.sqrt ε) else Real.exp (-(π / Real.sqrt ε))

/-- The defining formula of `TauCeti.coulombStokesFactor`. -/
theorem coulombStokesFactor_def (ε r : ℝ) :
    coulombStokesFactor ε r =
      if ε < 0 then (if 0 < r then 2 * Real.cos (π / Real.sqrt (-ε)) else 0)
      else if 0 < r then Real.exp (π / Real.sqrt ε) else Real.exp (-(π / Real.sqrt ε)) := (rfl)

/-- `S(ε, r) = 2 cos(π (-ε)^{-1/2})` for `ε < 0` and `r > 0`. -/
theorem coulombStokesFactor_of_neg_of_pos {ε r : ℝ} (hε : ε < 0) (hr : 0 < r) :
    coulombStokesFactor ε r = 2 * Real.cos (π / Real.sqrt (-ε)) := by
  rw [coulombStokesFactor_def, ite_eq_left hε, ite_eq_left hr]

/-- `S(ε, r) = 0` for `ε < 0` and `r ≤ 0`. -/
theorem coulombStokesFactor_of_neg_of_nonpos {ε r : ℝ} (hε : ε < 0) (hr : r ≤ 0) :
    coulombStokesFactor ε r = 0 := by
  rw [coulombStokesFactor_def, ite_eq_left hε, ite_eq_right (not_lt.2 hr)]

/-- `S(ε, r) = exp(π ε^{-1/2})` for `ε ≥ 0` and `r > 0`. -/
theorem coulombStokesFactor_of_nonneg_of_pos {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) :
    coulombStokesFactor ε r = Real.exp (π / Real.sqrt ε) := by
  rw [coulombStokesFactor_def, ite_eq_right (not_lt.2 hε), ite_eq_left hr]

/-- `S(ε, r) = exp(-π ε^{-1/2})` for `ε ≥ 0` and `r ≤ 0`. -/
theorem coulombStokesFactor_of_nonneg_of_nonpos {ε r : ℝ} (hε : 0 ≤ ε) (hr : r ≤ 0) :
    coulombStokesFactor ε r = Real.exp (-(π / Real.sqrt ε)) := by
  rw [coulombStokesFactor_def, ite_eq_right (not_lt.2 hε), ite_eq_right (not_lt.2 hr)]

/-- `S(ε, r)` depends on `r` only through the sign condition `0 < r`. -/
theorem coulombStokesFactor_eq_of_pos_iff (ε : ℝ) {r s : ℝ} (h : 0 < r ↔ 0 < s) :
    coulombStokesFactor ε r = coulombStokesFactor ε s := by
  simp only [coulombStokesFactor_def, h]

/-- `κ(ε, r)` depends on `r` only through the sign condition `0 < r`. -/
theorem coulombKappa_eq_of_pos_iff (ε : ℝ) {r s : ℝ} (h : 0 < r ↔ 0 < s) :
    coulombKappa ε r = coulombKappa ε s := by
  simp only [coulombKappa_def, h]

/-! ### The irregular Coulomb function -/

/-- The irregular Coulomb function `h(ε, ℓ; r)` (DLMF 33.14.7): the real part of
`Γ(ℓ + 1 - κ)/(π κ^ℓ) (W_{κ,ℓ+1/2}(2r/κ) + (-1)^ℓ S(ε, r) Γ(ℓ + 1 + κ) M_{κ,ℓ+1/2}(2r/κ)/
(2 (2ℓ + 1)!))`, with `κ = κ(ε, r)` of DLMF 33.14.6. The values at `ε = 0`, at `r = 0` and, for
`r > 0`, at the poles `ε = -1/n²` (`n > ℓ`) of `Γ(ℓ + 1 - κ)` are junk values. -/
def coulombEnergyH (ε : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  let κ := coulombKappa ε r
  (Gamma ((ℓ : ℂ) + 1 - κ) / ((π : ℂ) * κ ^ ℓ) *
      (Complex.whittakerW κ ((ℓ : ℂ) + 1 / 2) (2 * r / κ) +
        (-1 : ℂ) ^ ℓ * coulombStokesFactor ε r * Gamma ((ℓ : ℂ) + 1 + κ) /
            (2 * ((2 * ℓ + 1)! : ℂ)) *
          Complex.whittakerM κ ((ℓ : ℂ) + 1 / 2) (2 * r / κ))).re

/-- The defining formula of `TauCeti.coulombEnergyH`. -/
theorem coulombEnergyH_def (ε : ℝ) (ℓ : ℕ) (r : ℝ) :
    coulombEnergyH ε ℓ r =
      (Gamma ((ℓ : ℂ) + 1 - coulombKappa ε r) / ((π : ℂ) * coulombKappa ε r ^ ℓ) *
        (whittakerW (coulombKappa ε r) ((ℓ : ℂ) + 1 / 2) (2 * r / coulombKappa ε r) +
          (-1 : ℂ) ^ ℓ * coulombStokesFactor ε r * Gamma ((ℓ : ℂ) + 1 + coulombKappa ε r) /
              (2 * ((2 * ℓ + 1)! : ℂ)) *
            whittakerM (coulombKappa ε r) ((ℓ : ℂ) + 1 / 2) (2 * r / coulombKappa ε r))).re :=
  (rfl)

/-- For `ε ≠ 0` and `r ≠ 0`, the argument `2r/κ` of the Whittaker functions in `h(ε, ℓ; r)` lies
in the slit plane: it is positive for `ε < 0`, and nonzero imaginary for `ε > 0`. -/
theorem two_mul_div_coulombKappa_mem_slitPlane {ε r : ℝ} (hε : ε ≠ 0) (hr : r ≠ 0) :
    2 * (r : ℂ) / coulombKappa ε r ∈ slitPlane := by
  rcases lt_or_gt_of_ne hε with hε | hε
  · rcases lt_or_gt_of_ne hr with hr | hr
    · rw [coulombKappa_of_neg_of_nonpos hε hr.le, ← ofReal_inv, ← ofReal_neg, ← ofReal_ofNat,
        ← ofReal_mul, ← ofReal_div]
      have : 0 < (Real.sqrt (-ε))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hε))
      exact ofReal_mem_slitPlane.2 (div_pos_of_neg_of_neg (by linarith) (by linarith))
    · rw [coulombKappa_of_neg_of_pos hε hr, ← ofReal_inv, ← ofReal_ofNat, ← ofReal_mul,
        ← ofReal_div]
      have : 0 < (Real.sqrt (-ε))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hε))
      exact ofReal_mem_slitPlane.2 (by positivity)
  · rw [coulombKappa_of_nonneg hε.le, mem_slitPlane_iff]
    right
    have hs : Real.sqrt ε ≠ 0 := by positivity
    field_simp
    simp [hs, hr]

/-- For `ε ≠ 0`, `Γ(ℓ + 1 - κ) ≠ 0` except at its poles, which occur exactly for `r > 0` and
`ε = -1/n²` with `n > ℓ`. -/
theorem Gamma_natCast_add_one_sub_coulombKappa_ne_zero {ε : ℝ} (ℓ : ℕ) {r : ℝ}
    (hεn : ∀ n : ℕ, ℓ < n → 0 < r → ε ≠ -1 / (n : ℝ) ^ 2) :
    Gamma ((ℓ : ℂ) + 1 - coulombKappa ε r) ≠ 0 := by
  refine Gamma_ne_zero fun m hm => ?_
  have hκ : coulombKappa ε r = ((ℓ + 1 + m : ℕ) : ℂ) := by
    push_cast
    linear_combination -hm
  rcases lt_or_ge ε 0 with hε | hε
  · rcases le_or_gt r 0 with hr | hr
    · rw [coulombKappa_of_neg_of_nonpos hε hr, ← ofReal_inv, ← ofReal_neg, ← ofReal_natCast,
        ofReal_inj] at hκ
      have : 0 < (Real.sqrt (-ε))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (neg_pos.2 hε))
      have : (0 : ℝ) ≤ ((ℓ + 1 + m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [coulombKappa_of_neg_of_pos hε hr, ← ofReal_inv, ← ofReal_natCast, ofReal_inj,
        inv_eq_iff_eq_inv] at hκ
      refine hεn (ℓ + 1 + m) (by omega) hr ?_
      have hs := Real.sq_sqrt (neg_nonneg.2 hε.le)
      rw [hκ, inv_pow] at hs
      rw [div_eq_mul_inv, hs]
      ring
  · have h := congrArg re hκ
    rw [coulombKappa_of_nonneg hε, ← ofReal_inv, I_mul_re, ofReal_im, natCast_re] at h
    have : (0 : ℝ) < ((ℓ + 1 + m : ℕ) : ℝ) := by positivity
    linarith

/-- Near a point `r ≠ 0`, the parameters `κ` and `S` of `h(ε, ℓ; ·)` are constant, so `h` is the
real part of `x ↦ C (W_{κ,ℓ+1/2}(2x/κ) + D M_{κ,ℓ+1/2}(2x/κ))` with the values `κ`, `C`, `D`
at `r`. -/
private theorem coulombEnergyH_eventuallyEq (ε : ℝ) (ℓ : ℕ) {r : ℝ} (hr : r ≠ 0) :
    coulombEnergyH ε ℓ =ᶠ[𝓝 r] fun x : ℝ ↦
      (Gamma ((ℓ : ℂ) + 1 - coulombKappa ε r) / ((π : ℂ) * coulombKappa ε r ^ ℓ) *
        (whittakerW (coulombKappa ε r) ((ℓ : ℂ) + 1 / 2) (2 * x / coulombKappa ε r) +
          (-1 : ℂ) ^ ℓ * coulombStokesFactor ε r * Gamma ((ℓ : ℂ) + 1 + coulombKappa ε r) /
              (2 * ((2 * ℓ + 1)! : ℂ)) *
            whittakerM (coulombKappa ε r) ((ℓ : ℂ) + 1 / 2) (2 * x / coulombKappa ε r))).re := by
  have hev : ∀ᶠ x in 𝓝 r, (0 < x ↔ 0 < r) := by
    rcases lt_or_gt_of_ne hr with h | h
    · filter_upwards [Iio_mem_nhds h] with x hx
      exact iff_of_false (not_lt.2 (mem_Iio.1 hx).le) (not_lt.2 h.le)
    · filter_upwards [Ioi_mem_nhds h] with x hx
      exact iff_of_true hx h
  filter_upwards [hev] with x hx
  rw [coulombEnergyH_def, coulombKappa_eq_of_pos_iff ε hx, coulombStokesFactor_eq_of_pos_iff ε hx]

/-- **The Wronskian of `h` and `f`** (DLMF 33.14.16): for `ε ≠ 0` and `r ≠ 0`,
`h(ε, ℓ; r) f'(ε, ℓ; r) - h'(ε, ℓ; r) f(ε, ℓ; r) = 2/π`, except at the junk values of `h` at the
poles of `Γ(ℓ + 1 - κ)`, namely `r > 0` and `ε = -1/n²` with `n > ℓ`, where `h` vanishes near
`r` and the Wronskian is `0`. -/
theorem wronskian_coulombEnergyH_coulombEnergyF {ε : ℝ} (hε : ε ≠ 0) (ℓ : ℕ) {r : ℝ}
    (hr : r ≠ 0) (hεn : ∀ n : ℕ, ℓ < n → 0 < r → ε ≠ -1 / (n : ℝ) ^ 2) :
    coulombEnergyH ε ℓ r * deriv (coulombEnergyF ε ℓ) r -
        deriv (coulombEnergyH ε ℓ) r * coulombEnergyF ε ℓ r = 2 / π := by
  have hH := coulombEnergyH_eventuallyEq ε ℓ hr
  have hκ : coulombKappa ε r ≠ 0 := coulombKappa_ne_zero hε r
  have hw := two_mul_div_coulombKappa_mem_slitPlane hε hr
  have hΓ := Gamma_natCast_add_one_sub_coulombKappa_ne_zero ℓ hεn
  have hF := coulombEnergyF_eq_whittakerM (ofReal_mul_coulombKappa_sq hε r) ℓ
  have hWr := wronskian_whittakerM_whittakerW (coulombKappa ε r) ((ℓ : ℂ) + 1 / 2) hw
  generalize coulombKappa ε r = κ at hH hκ hw hΓ hF hWr
  set μ : ℂ := (ℓ : ℂ) + 1 / 2
  set C : ℂ := Gamma ((ℓ : ℂ) + 1 - κ) / ((π : ℂ) * κ ^ ℓ)
  set D : ℂ := (-1 : ℂ) ^ ℓ * coulombStokesFactor ε r * Gamma ((ℓ : ℂ) + 1 + κ) /
    (2 * ((2 * ℓ + 1)! : ℂ))
  set K : ℂ := κ ^ (ℓ + 1) / ((2 * ℓ + 1)! : ℂ)
  have hlin : HasDerivAt (fun z : ℂ ↦ 2 * z / κ) (2 / κ) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).const_mul 2).div_const κ
  -- the chain rule, stated for the composite `fun z ↦ Φ (2 * z / κ)`
  have hM : HasDerivAt (fun z : ℂ ↦ whittakerM κ μ (2 * z / κ))
      (deriv (whittakerM κ μ) (2 * r / κ) * (2 / κ)) r :=
    (differentiableAt_whittakerM κ μ hw).hasDerivAt.comp (r : ℂ) hlin
  have hW : HasDerivAt (fun z : ℂ ↦ whittakerW κ μ (2 * z / κ))
      (deriv (whittakerW κ μ) (2 * r / κ) * (2 / κ)) r :=
    ((analyticOnNhd_whittakerW κ μ _ hw).differentiableAt).hasDerivAt.comp (r : ℂ) hlin
  -- `f` is real and its derivative is the derivative of the complex Whittaker form
  have hF' : ((deriv (coulombEnergyF ε ℓ) r : ℝ) : ℂ) =
      K * (deriv (whittakerM κ μ) (2 * r / κ) * (2 / κ)) := by
    have h1 := (differentiable_coulombEnergyF ε ℓ r).hasDerivAt.ofReal_comp
    have h2 := (hM.const_mul K).comp_ofReal
    refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_))
    beta_reduce
    rw [hF x]
    ring
  have hG := ((hW.fun_add (hM.const_mul D)).const_mul C).real_of_complex
  rw [hH.eq_of_nhds, hH.deriv_eq, hG.deriv]
  -- the Whittaker Wronskian at `μ = ℓ + 1/2`: `𝒲{M, W} = -(2ℓ + 1)!/Γ(ℓ + 1 - κ)`
  rw [show 1 + 2 * μ = ((2 * ℓ + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial,
    show 1 / 2 + μ - κ = (ℓ : ℂ) + 1 - κ by ring] at hWr
  have hval : C * K * (2 / κ) * (((2 * ℓ + 1)! : ℂ) / Gamma ((ℓ : ℂ) + 1 - κ)) = 2 / π := by
    simp only [C, K]
    field_simp
    ring
  rw [← re_mul_ofReal, ← re_mul_ofReal, ← sub_re, hF', hF r, ← ofReal_re (2 / π)]
  congr 1
  push_cast
  linear_combination (-(C * K * (2 / κ))) * hWr + hval

end TauCeti
