/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Weber.Equation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weber's parabolic cylinder functions `U`, `V` and `D`

Weber's functions `U(a, z)` and `V(a, z)` are the solutions of Weber's equation
`w′′ = (z²/4 + a) w` (DLMF 12.2.2) fixed by their initial values DLMF 12.2.6–12.2.9. They are
defined here as combinations of the even and odd solutions `u₁ = TauCeti.parabolicCylinderEven` and
`u₂ = TauCeti.parabolicCylinderOdd`, with the Gamma factors of the initial values written as
reciprocals `(Γ s)⁻¹`, so that both functions are entire in `a` as well as in `z`. Whittaker's
function is `D_ν(z) = U(−ν − ½, z)` (DLMF 12.2.5).

## Main definitions

* `TauCeti.parabolicCylinderU a z`: `U(a, z) = U(a, 0) u₁(a, z) + U′(a, 0) u₂(a, z)`;
* `TauCeti.parabolicCylinderV a z`: `V(a, z) = V(a, 0) u₁(a, z) + V′(a, 0) u₂(a, z)`;
* `TauCeti.parabolicCylinderD ν z`: `D_ν(z) = U(−ν − ½, z)`.

## Main results

* `TauCeti.parabolicCylinderU_conj`, `TauCeti.parabolicCylinderV_conj`,
  `TauCeti.parabolicCylinderD_conj`: `U(conj a, conj z) = conj U(a, z)`, and the same for `V` and
  `D`;
* `TauCeti.parabolicCylinderU_ofReal_im`, `TauCeti.parabolicCylinderV_ofReal_im`,
  `TauCeti.parabolicCylinderD_ofReal_im`: `U(a, x)`, `V(a, x)` and `D_ν(x)` are real for real
  `a`, `ν` and `x`;
* `TauCeti.differentiable_parabolicCylinderU`, `TauCeti.differentiable_parabolicCylinderU_left`,
  `TauCeti.differentiable_uncurry_parabolicCylinderU`, and the same for `V` and `D`: the three
  functions are entire in each variable and holomorphic in both jointly;
* `TauCeti.deriv_deriv_parabolicCylinderU`, `TauCeti.deriv_deriv_parabolicCylinderV`,
  `TauCeti.deriv_deriv_parabolicCylinderD`: Weber's equation DLMF 12.2.2 for `U` and `V`, and
  DLMF 12.2.4 for `D_ν`;
* `TauCeti.parabolicCylinderU_zero_right`, `TauCeti.deriv_parabolicCylinderU_zero_right`,
  `TauCeti.parabolicCylinderV_zero_right`, `TauCeti.deriv_parabolicCylinderV_zero_right`: the
  initial values DLMF 12.2.6–12.2.9, for every `a`, with Mathlib's totalized Gamma function;
* `TauCeti.parabolicCylinderU_neg_one_half`, `TauCeti.parabolicCylinderU_neg_three_halves`:
  `U(−½, z) = e^{−z²/4}` and `U(−3/2, z) = z e^{−z²/4}`;
* `TauCeti.parabolicCylinderU_neg_natCast_sub_one_half_neg_right`,
  `TauCeti.parabolicCylinderV_natCast_add_one_half_neg_right`: the parities
  `U(−n − ½, −z) = (−1)ⁿ U(−n − ½, z)` and `V(n + ½, −z) = (−1)ⁿ V(n + ½, z)` (DLMF 12.2.13,
  12.2.14).

## References

* NIST Digital Library of Mathematical Functions, §12.2, <https://dlmf.nist.gov/12.2>, and
  §12.4, <https://dlmf.nist.gov/12.4>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §7.3.3, p. 179, equation (7.21).
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.1, p. 325 (reality of `U` and `V`).

The definitions follow the lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/ParabolicCylinder/Basic/Functions.lean` (`parabolicCylinderU`, `parabolicCylinderV`,
`parabolicCylinderD`); the initial values and Weber's equation are adapted from
`DLMF/ParabolicCylinder/Basic/WeberEquation.lean` (`parabolicCylinderU_zero`,
`parabolicCylinderUDeriv_zero`, `parabolicCylinderU_neg_half`, `deriv_deriv_parabolicCylinderU`)
and `DLMF/ParabolicCylinder/Basic/Wronskians.lean` (`parabolicCylinderV_zero`,
`parabolicCylinderVDeriv_zero`).
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate Real

namespace TauCeti

/-! ### Definitions -/

/-- **Weber's parabolic cylinder function** `U(a, z)` (DLMF 12.4.1): the solution of Weber's
equation with the initial values DLMF 12.2.6–12.2.7,
`U(a, z) = √π 2^{−(a/2+¼)} Γ(¾ + a/2)⁻¹ u₁(a, z) − √π 2^{−(a/2−¼)} Γ(¼ + a/2)⁻¹ u₂(a, z)`.
The reciprocal Gamma factors are `0` at the poles of `Γ`, so `U` is entire in `a`. -/
def parabolicCylinderU (a z : ℂ) : ℂ :=
  Real.sqrt π * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ *
      parabolicCylinderEven a z -
    Real.sqrt π * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ *
      parabolicCylinderOdd a z

/-- The defining combination of `u₁` and `u₂` for `U(a, z)`. -/
theorem parabolicCylinderU_def (a z : ℂ) :
    parabolicCylinderU a z =
      Real.sqrt π * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ *
          parabolicCylinderEven a z -
        Real.sqrt π * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹ *
          parabolicCylinderOdd a z := (rfl)

/-- **Weber's second function** `V(a, z)` (DLMF 12.4.2): the solution of Weber's equation with
the initial values DLMF 12.2.8–12.2.9 in reciprocal-Gamma form,
`V(a, z) = π 2^{a/2+¼} Γ(¾ − a/2)⁻² Γ(¼ + a/2)⁻¹ u₁(a, z)
  + π 2^{a/2+¾} Γ(¼ − a/2)⁻² Γ(¾ + a/2)⁻¹ u₂(a, z)`. It is entire in `a` and in `z`. -/
def parabolicCylinderV (a z : ℂ) : ℂ :=
  π * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ ^ 2 * (Gamma (1 / 4 + a / 2))⁻¹ *
      parabolicCylinderEven a z +
    π * (2 : ℂ) ^ (a / 2 + 3 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ ^ 2 * (Gamma (3 / 4 + a / 2))⁻¹ *
      parabolicCylinderOdd a z

/-- The defining combination of `u₁` and `u₂` for `V(a, z)`. -/
theorem parabolicCylinderV_def (a z : ℂ) :
    parabolicCylinderV a z =
      π * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ ^ 2 * (Gamma (1 / 4 + a / 2))⁻¹ *
          parabolicCylinderEven a z +
        π * (2 : ℂ) ^ (a / 2 + 3 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ ^ 2 *
          (Gamma (3 / 4 + a / 2))⁻¹ * parabolicCylinderOdd a z := (rfl)

/-- **Whittaker's parabolic cylinder function** `D_ν(z) = U(−ν − ½, z)` (DLMF 12.2.5). -/
def parabolicCylinderD (ν z : ℂ) : ℂ := parabolicCylinderU (-ν - 1 / 2) z

/-- Whittaker's `D_ν(z)` is Weber's `U(−ν − ½, z)`. -/
theorem parabolicCylinderD_def (ν z : ℂ) :
    parabolicCylinderD ν z = parabolicCylinderU (-ν - 1 / 2) z := (rfl)

/-! ### Conjugation and reality -/

/-- Weber's `U` commutes with complex conjugation: `U(conj a, conj z) = conj U(a, z)`. -/
theorem parabolicCylinderU_conj (a z : ℂ) :
    parabolicCylinderU (conj a) (conj z) = conj (parabolicCylinderU a z) := by
  simp only [parabolicCylinderU_def, map_sub, map_mul, map_inv₀, conj_ofReal, ← ofNat_cpow_conj,
    ← Gamma_conj, parabolicCylinderEven_conj, parabolicCylinderOdd_conj, map_neg, map_add,
    map_div₀, map_one, map_ofNat]

/-- Weber's `V` commutes with complex conjugation: `V(conj a, conj z) = conj V(a, z)`. -/
theorem parabolicCylinderV_conj (a z : ℂ) :
    parabolicCylinderV (conj a) (conj z) = conj (parabolicCylinderV a z) := by
  simp only [parabolicCylinderV_def, map_sub, map_mul, map_inv₀, map_pow, conj_ofReal,
    ← ofNat_cpow_conj, ← Gamma_conj, parabolicCylinderEven_conj, parabolicCylinderOdd_conj,
    map_add, map_div₀, map_one, map_ofNat]

/-- `U(a, x)` is real for real `a` and `x`. -/
@[simp]
theorem parabolicCylinderU_ofReal_im (a x : ℝ) : (parabolicCylinderU a x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← parabolicCylinderU_conj, conj_ofReal, conj_ofReal])

/-- `V(a, x)` is real for real `a` and `x`. -/
@[simp]
theorem parabolicCylinderV_ofReal_im (a x : ℝ) : (parabolicCylinderV a x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← parabolicCylinderV_conj, conj_ofReal, conj_ofReal])

/-- Whittaker's `D` commutes with complex conjugation: `D_{conj ν}(conj z) = conj D_ν(z)`. -/
theorem parabolicCylinderD_conj (ν z : ℂ) :
    parabolicCylinderD (conj ν) (conj z) = conj (parabolicCylinderD ν z) := by
  simp only [parabolicCylinderD_def, ← parabolicCylinderU_conj, map_sub, map_neg, map_div₀,
    map_one, map_ofNat]

/-- `D_ν(x)` is real for real `ν` and `x`. -/
@[simp]
theorem parabolicCylinderD_ofReal_im (ν x : ℝ) : (parabolicCylinderD ν x).im = 0 :=
  conj_eq_iff_im.1 (by rw [← parabolicCylinderD_conj, conj_ofReal, conj_ofReal])

/-! ### Analyticity -/

/-- `U(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly continuous. -/
theorem differentiable_uncurry_parabolicCylinderU :
    Differentiable ℂ (Function.uncurry parabolicCylinderU) := by
  simp only [Function.uncurry_def, parabolicCylinderU_def]
  apply Differentiable.sub
  · apply Differentiable.mul
    · apply Differentiable.mul
      · fun_prop
      · exact differentiable_one_div_Gamma.comp (by fun_prop)
    · exact differentiable_uncurry_parabolicCylinderEven
  · apply Differentiable.mul
    · apply Differentiable.mul
      · fun_prop
      · exact differentiable_one_div_Gamma.comp (by fun_prop)
    · exact differentiable_uncurry_parabolicCylinderOdd

/-- `V(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly continuous. -/
theorem differentiable_uncurry_parabolicCylinderV :
    Differentiable ℂ (Function.uncurry parabolicCylinderV) := by
  simp only [Function.uncurry_def, parabolicCylinderV_def]
  apply Differentiable.add
  · apply Differentiable.mul
    · apply Differentiable.mul
      · apply Differentiable.mul
        · fun_prop
        · exact (differentiable_one_div_Gamma.comp (by fun_prop)).pow 2
      · exact differentiable_one_div_Gamma.comp (by fun_prop)
    · exact differentiable_uncurry_parabolicCylinderEven
  · apply Differentiable.mul
    · apply Differentiable.mul
      · apply Differentiable.mul
        · fun_prop
        · exact (differentiable_one_div_Gamma.comp (by fun_prop)).pow 2
      · exact differentiable_one_div_Gamma.comp (by fun_prop)
    · exact differentiable_uncurry_parabolicCylinderOdd

/-- `D_ν(z)` is holomorphic in `(ν, z)` jointly; in particular it is jointly continuous. -/
theorem differentiable_uncurry_parabolicCylinderD :
    Differentiable ℂ (Function.uncurry parabolicCylinderD) := by
  have h : Function.uncurry parabolicCylinderD =
      Function.uncurry parabolicCylinderU ∘ fun q : ℂ × ℂ => (-q.1 - 1 / 2, q.2) :=
    funext fun q => parabolicCylinderD_def q.1 q.2
  rw [h]
  exact differentiable_uncurry_parabolicCylinderU.comp
    ((by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => -q.1 - 1 / 2).prodMk differentiable_snd)

/-- `U(a, ·)` is entire, for every `a`. -/
theorem differentiable_parabolicCylinderU (a : ℂ) : Differentiable ℂ (parabolicCylinderU a) :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderU.comp
      ((differentiable_const a).prodMk differentiable_id)

/-- `U(·, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderU_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderU a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderU.comp
      (differentiable_id.prodMk (differentiable_const z))

/-- `V(a, ·)` is entire, for every `a`. -/
theorem differentiable_parabolicCylinderV (a : ℂ) : Differentiable ℂ (parabolicCylinderV a) :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderV.comp
      ((differentiable_const a).prodMk differentiable_id)

/-- `V(·, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderV_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderV a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderV.comp
      (differentiable_id.prodMk (differentiable_const z))

/-- `D_ν` is entire, for every `ν`. -/
theorem differentiable_parabolicCylinderD (ν : ℂ) : Differentiable ℂ (parabolicCylinderD ν) :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderD.comp
      ((differentiable_const ν).prodMk differentiable_id)

/-- `ν ↦ D_ν(z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderD_left (z : ℂ) :
    Differentiable ℂ fun ν => parabolicCylinderD ν z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderD.comp
      (differentiable_id.prodMk (differentiable_const z))

/-! ### Weber's equation -/

/-- **Weber's equation** (DLMF 12.2.2) for `U`: `U′′(a, z) = (z²/4 + a) U(a, z)`. -/
theorem deriv_deriv_parabolicCylinderU (a z : ℂ) :
    deriv^[2] (parabolicCylinderU a) z = (z ^ 2 / 4 + a) * parabolicCylinderU a z := by
  conv_lhs =>
    rw [funext (parabolicCylinderU_def a)]
    simp only [sub_eq_add_neg, ← neg_mul]
  rw [deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd, parabolicCylinderU_def]
  simp only [sub_eq_add_neg, ← neg_mul]

/-- **Weber's equation** (DLMF 12.2.2) for `V`: `V′′(a, z) = (z²/4 + a) V(a, z)`. -/
theorem deriv_deriv_parabolicCylinderV (a z : ℂ) :
    deriv^[2] (parabolicCylinderV a) z = (z ^ 2 / 4 + a) * parabolicCylinderV a z := by
  conv_lhs => rw [funext (parabolicCylinderV_def a)]
  rw [deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd, parabolicCylinderV_def]

/-- **Weber's equation in Whittaker's form** (DLMF 12.2.4):
`D_ν′′(z) = (z²/4 − ν − ½) D_ν(z)`. -/
theorem deriv_deriv_parabolicCylinderD (ν z : ℂ) :
    deriv^[2] (parabolicCylinderD ν) z = (z ^ 2 / 4 - ν - 1 / 2) * parabolicCylinderD ν z := by
  have h : parabolicCylinderD ν = parabolicCylinderU (-ν - 1 / 2) :=
    funext fun w => parabolicCylinderD_def ν w
  rw [h, deriv_deriv_parabolicCylinderU]
  ring

/-! ### Initial values -/

/-- **DLMF 12.2.6**: `U(a, 0) = √π / (2^{a/2+¼} Γ(¾ + a/2))`, for every `a`; at the poles of
`Γ(¾ + a/2)` both sides are `0`. -/
@[simp]
theorem parabolicCylinderU_zero_right (a : ℂ) :
    parabolicCylinderU a 0 = Real.sqrt π / ((2 : ℂ) ^ (a / 2 + 1 / 4) * Gamma (3 / 4 + a / 2)) := by
  rw [parabolicCylinderU_def, parabolicCylinderEven_zero_right, parabolicCylinderOdd_zero_right]
  simp only [cpow_neg, div_eq_mul_inv, mul_inv]
  ring

/-- **DLMF 12.2.7**: `U′(a, 0) = −√π / (2^{a/2−¼} Γ(¼ + a/2))`, for every `a`; at the poles of
`Γ(¼ + a/2)` both sides are `0`. -/
@[simp]
theorem deriv_parabolicCylinderU_zero_right (a : ℂ) :
    deriv (parabolicCylinderU a) 0 =
      -Real.sqrt π / ((2 : ℂ) ^ (a / 2 - 1 / 4) * Gamma (1 / 4 + a / 2)) := by
  rw [funext (parabolicCylinderU_def a)]
  simp_rw [sub_eq_add_neg, ← neg_mul]
  rw [deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [deriv_parabolicCylinderEven_zero_right, deriv_parabolicCylinderOdd_zero_right,
    cpow_neg, div_eq_mul_inv, mul_inv]
  ring

/-- **DLMF 12.2.8**: `V(a, 0) = π 2^{a/2+¼} / (Γ(¾ − a/2)² Γ(¼ + a/2))`, for every `a`; at the
poles of either Gamma factor both sides are `0`. -/
@[simp]
theorem parabolicCylinderV_zero_right (a : ℂ) :
    parabolicCylinderV a 0 =
      π * (2 : ℂ) ^ (a / 2 + 1 / 4) / (Gamma (3 / 4 - a / 2) ^ 2 * Gamma (1 / 4 + a / 2)) := by
  rw [parabolicCylinderV_def, parabolicCylinderEven_zero_right, parabolicCylinderOdd_zero_right]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- **DLMF 12.2.9**: `V′(a, 0) = π 2^{a/2+¾} / (Γ(¼ − a/2)² Γ(¾ + a/2))`, for every `a`; at the
poles of either Gamma factor both sides are `0`. -/
@[simp]
theorem deriv_parabolicCylinderV_zero_right (a : ℂ) :
    deriv (parabolicCylinderV a) 0 =
      π * (2 : ℂ) ^ (a / 2 + 3 / 4) / (Gamma (1 / 4 - a / 2) ^ 2 * Gamma (3 / 4 + a / 2)) := by
  rw [funext (parabolicCylinderV_def a),
    deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [deriv_parabolicCylinderEven_zero_right, deriv_parabolicCylinderOdd_zero_right,
    div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-! ### Special values -/

/-- `U(−½, z) = e^{−z²/4}`: the coefficient of `u₂` vanishes because `Γ(0)⁻¹ = 0`. -/
@[simp]
theorem parabolicCylinderU_neg_one_half (z : ℂ) :
    parabolicCylinderU (-1 / 2) z = exp (-z ^ 2 / 4) := by
  have h₁ : (3 / 4 : ℂ) + -1 / 2 / 2 = 1 / 2 := by norm_num
  have h₂ : (1 / 4 : ℂ) + -1 / 2 / 2 = 0 := by norm_num
  have h₃ : -((-1 / 2 : ℂ) / 2 + 1 / 4) = 0 := by norm_num
  rw [parabolicCylinderU_def, h₁, h₂, h₃, Gamma_zero, inv_zero, Gamma_one_half_eq_sqrt,
    parabolicCylinderEven_neg_one_half, cpow_zero, mul_one,
    mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne')]
  ring

/-- `U(−3/2, z) = z e^{−z²/4}`: the coefficient of `u₁` vanishes because `Γ(0)⁻¹ = 0`. -/
@[simp]
theorem parabolicCylinderU_neg_three_halves (z : ℂ) :
    parabolicCylinderU (-3 / 2) z = z * exp (-z ^ 2 / 4) := by
  have h₁ : (3 / 4 : ℂ) + -3 / 2 / 2 = 0 := by norm_num
  have h₂ : (1 / 4 : ℂ) + -3 / 2 / 2 = -1 / 2 := by norm_num
  have h₃ : -((-3 / 2 : ℂ) / 2 - 1 / 4) = 1 := by norm_num
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  rw [parabolicCylinderU_def, h₁, h₂, h₃, Gamma_zero, inv_zero, Gamma_neg_one_half, cpow_one,
    parabolicCylinderOdd_neg_three_halves]
  field_simp
  ring

/-! ### Parity at special parameters -/

/-- **DLMF 12.2.13**: at the Hermite parameters `a = −n − ½`, `n : ℕ`, Weber's function has the
parity of `n`: `U(−n − ½, −z) = (−1)ⁿ U(−n − ½, z)`. -/
theorem parabolicCylinderU_neg_natCast_sub_one_half_neg_right (n : ℕ) (z : ℂ) :
    parabolicCylinderU (-n - 1 / 2) (-z) = (-1) ^ n * parabolicCylinderU (-n - 1 / 2) z := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h : (1 / 4 : ℂ) + (-((2 * m : ℕ) : ℂ) - 1 / 2) / 2 = -(m : ℂ) := by push_cast; ring
    simp only [parabolicCylinderU_def, h, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_mul,
      sub_zero, parabolicCylinderEven_neg_right,
      Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]
  · have h : (3 / 4 : ℂ) + (-((2 * m + 1 : ℕ) : ℂ) - 1 / 2) / 2 = -(m : ℂ) := by
      push_cast; ring
    simp only [parabolicCylinderU_def, h, Gamma_neg_nat_eq_zero, inv_zero, mul_zero, zero_mul,
      zero_sub, parabolicCylinderOdd_neg_right]
    rw [Odd.neg_one_pow ⟨m, rfl⟩]
    ring

/-- **DLMF 12.2.14**: at the parameters `a = n + ½`, `n : ℕ`, the second function has the parity
of `n`: `V(n + ½, −z) = (−1)ⁿ V(n + ½, z)`. -/
theorem parabolicCylinderV_natCast_add_one_half_neg_right (n : ℕ) (z : ℂ) :
    parabolicCylinderV (n + 1 / 2) (-z) = (-1) ^ n * parabolicCylinderV (n + 1 / 2) z := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h : (1 / 4 : ℂ) - (((2 * m : ℕ) : ℂ) + 1 / 2) / 2 = -(m : ℂ) := by push_cast; ring
    simp only [parabolicCylinderV_def, h, Gamma_neg_nat_eq_zero, inv_zero, zero_pow two_ne_zero,
      mul_zero, zero_mul, add_zero, parabolicCylinderEven_neg_right,
      Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]
  · have h : (3 / 4 : ℂ) - (((2 * m + 1 : ℕ) : ℂ) + 1 / 2) / 2 = -(m : ℂ) := by
      push_cast; ring
    simp only [parabolicCylinderV_def, h, Gamma_neg_nat_eq_zero, inv_zero, zero_pow two_ne_zero,
      mul_zero, zero_mul, zero_add, parabolicCylinderOdd_neg_right]
    rw [Odd.neg_one_pow ⟨m, rfl⟩]
    ring

end TauCeti
