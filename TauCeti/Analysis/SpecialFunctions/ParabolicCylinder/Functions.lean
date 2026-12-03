/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.WeberEquation
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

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

* `TauCeti.differentiable_uncurry_parabolicCylinderEven`,
  `TauCeti.differentiable_parabolicCylinderEven_left` and their odd counterparts: `u₁` and `u₂`
  are holomorphic in `(a, z)` jointly, in particular entire in `a` and jointly continuous;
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
  `U(−½, z) = e^{−z²/4}` and `U(−3/2, z) = z e^{−z²/4}`.

## References

* NIST Digital Library of Mathematical Functions, §12.2, <https://dlmf.nist.gov/12.2>, and
  §12.4, <https://dlmf.nist.gov/12.4>.
* N. M. Temme, *Asymptotic Methods for Integrals*, (7.21), p. 179.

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
open scoped Real

namespace TauCeti

/-! ### Analyticity of the even and odd solutions in the parameter -/

/-- The even solution `u₁(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly
continuous. -/
theorem differentiable_uncurry_parabolicCylinderEven :
    Differentiable ℂ (Function.uncurry parabolicCylinderEven) := by
  have h : Function.uncurry parabolicCylinderEven = fun q : ℂ × ℂ => exp (-q.2 ^ 2 / 4) *
      (Gamma (1 / 2) * regularizedHGFun {q.1 / 2 + 1 / 4} {1 / 2} (q.2 ^ 2 / 2)) :=
    funext fun q => parabolicCylinderEven_def q.1 q.2
  rw [h]
  exact (by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => exp (-q.2 ^ 2 / 4)).mul
    (((by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.1 / 2 + 1 / 4).regularizedHGFun_singleton
      (differentiable_const _) (by fun_prop)).const_mul _)

/-- The odd solution `u₂(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly
continuous. -/
theorem differentiable_uncurry_parabolicCylinderOdd :
    Differentiable ℂ (Function.uncurry parabolicCylinderOdd) := by
  have h : Function.uncurry parabolicCylinderOdd = fun q : ℂ × ℂ => q.2 * exp (-q.2 ^ 2 / 4) *
      (Gamma (3 / 2) * regularizedHGFun {q.1 / 2 + 3 / 4} {3 / 2} (q.2 ^ 2 / 2)) :=
    funext fun q => parabolicCylinderOdd_def q.1 q.2
  rw [h]
  exact (by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.2 * exp (-q.2 ^ 2 / 4)).mul
    (((by fun_prop : Differentiable ℂ fun q : ℂ × ℂ => q.1 / 2 + 3 / 4).regularizedHGFun_singleton
      (differentiable_const _) (by fun_prop)).const_mul _)

/-- `a ↦ u₁(a, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderEven_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderEven a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderEven.comp
      (differentiable_id.prodMk (differentiable_const z))

/-- `a ↦ u₂(a, z)` is entire, for every `z`. -/
theorem differentiable_parabolicCylinderOdd_left (z : ℂ) :
    Differentiable ℂ fun a => parabolicCylinderOdd a z :=
  by simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq] using
    differentiable_uncurry_parabolicCylinderOdd.comp
      (differentiable_id.prodMk (differentiable_const z))

/-! ### Linear combinations of the even and odd solutions -/

/-- The derivative of a linear combination `c u₁(a, ·) + d u₂(a, ·)` of the even and odd
solutions. -/
theorem deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd (a c d : ℂ) :
    deriv (fun z => c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) =
      fun z => c * deriv (parabolicCylinderEven a) z + d * deriv (parabolicCylinderOdd a) z :=
  funext fun z => ((((differentiable_parabolicCylinderEven a) z).hasDerivAt.const_mul c).add
    (((differentiable_parabolicCylinderOdd a) z).hasDerivAt.const_mul d)).deriv

/-- **Weber's equation** (DLMF 12.2.2) for every linear combination `c u₁(a, ·) + d u₂(a, ·)` of
the even and odd solutions. -/
theorem deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd (a c d z : ℂ) :
    deriv^[2] (fun z => c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) z =
      (z ^ 2 / 4 + a) * (c * parabolicCylinderEven a z + d * parabolicCylinderOdd a z) := by
  rw [Function.iterate_succ_apply', Function.iterate_one,
    deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  exact (((hasDerivAt_deriv_parabolicCylinderEven a z).const_mul c).add
    ((hasDerivAt_deriv_parabolicCylinderOdd a z).const_mul d)).deriv.trans (by ring)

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

/-! ### Analyticity -/

/-- `U(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly continuous. -/
theorem differentiable_uncurry_parabolicCylinderU :
    Differentiable ℂ (Function.uncurry parabolicCylinderU) := by
  have hΓ {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      Differentiable ℂ fun q : ℂ × ℂ => (Gamma (f q.1))⁻¹ :=
    differentiable_one_div_Gamma.comp (hf.comp differentiable_fst)
  have hp {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      Differentiable ℂ fun q : ℂ × ℂ => (2 : ℂ) ^ (f q.1) :=
    fun q => ((hf.comp differentiable_fst) q).const_cpow (Or.inl two_ne_zero)
  have h : Function.uncurry parabolicCylinderU = fun q : ℂ × ℂ =>
      Real.sqrt π * (2 : ℂ) ^ (-(q.1 / 2 + 1 / 4)) * (Gamma (3 / 4 + q.1 / 2))⁻¹ *
          parabolicCylinderEven q.1 q.2 -
        Real.sqrt π * (2 : ℂ) ^ (-(q.1 / 2 - 1 / 4)) * (Gamma (1 / 4 + q.1 / 2))⁻¹ *
          parabolicCylinderOdd q.1 q.2 :=
    funext fun q => parabolicCylinderU_def q.1 q.2
  rw [h]
  exact ((((differentiable_const _).mul
    (hp (by fun_prop : Differentiable ℂ fun a : ℂ => -(a / 2 + 1 / 4)))).mul
      (hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 3 / 4 + a / 2))).mul
        differentiable_uncurry_parabolicCylinderEven).sub
    ((((differentiable_const _).mul
      (hp (by fun_prop : Differentiable ℂ fun a : ℂ => -(a / 2 - 1 / 4)))).mul
        (hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 1 / 4 + a / 2))).mul
          differentiable_uncurry_parabolicCylinderOdd)

/-- `V(a, z)` is holomorphic in `(a, z)` jointly; in particular it is jointly continuous. -/
theorem differentiable_uncurry_parabolicCylinderV :
    Differentiable ℂ (Function.uncurry parabolicCylinderV) := by
  have hΓ {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      Differentiable ℂ fun q : ℂ × ℂ => (Gamma (f q.1))⁻¹ :=
    differentiable_one_div_Gamma.comp (hf.comp differentiable_fst)
  have hp {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      Differentiable ℂ fun q : ℂ × ℂ => (2 : ℂ) ^ (f q.1) :=
    fun q => ((hf.comp differentiable_fst) q).const_cpow (Or.inl two_ne_zero)
  have h : Function.uncurry parabolicCylinderV = fun q : ℂ × ℂ =>
      π * (2 : ℂ) ^ (q.1 / 2 + 1 / 4) * (Gamma (3 / 4 - q.1 / 2))⁻¹ ^ 2 *
          (Gamma (1 / 4 + q.1 / 2))⁻¹ * parabolicCylinderEven q.1 q.2 +
        π * (2 : ℂ) ^ (q.1 / 2 + 3 / 4) * (Gamma (1 / 4 - q.1 / 2))⁻¹ ^ 2 *
          (Gamma (3 / 4 + q.1 / 2))⁻¹ * parabolicCylinderOdd q.1 q.2 :=
    funext fun q => parabolicCylinderV_def q.1 q.2
  rw [h]
  exact (((((differentiable_const _).mul
    (hp (by fun_prop : Differentiable ℂ fun a : ℂ => a / 2 + 1 / 4))).mul
      ((hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 3 / 4 - a / 2)).pow 2)).mul
        (hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 1 / 4 + a / 2))).mul
          differentiable_uncurry_parabolicCylinderEven).add
    (((((differentiable_const _).mul
      (hp (by fun_prop : Differentiable ℂ fun a : ℂ => a / 2 + 3 / 4))).mul
        ((hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 1 / 4 - a / 2)).pow 2)).mul
          (hΓ (by fun_prop : Differentiable ℂ fun a : ℂ => 3 / 4 + a / 2))).mul
            differentiable_uncurry_parabolicCylinderOdd)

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

/-- `U(a, ·)` as the combination `U(a, 0) u₁(a, ·) + U′(a, 0) u₂(a, ·)`. -/
private theorem parabolicCylinderU_eq_fun (a : ℂ) : parabolicCylinderU a = fun z =>
    Real.sqrt π * (2 : ℂ) ^ (-(a / 2 + 1 / 4)) * (Gamma (3 / 4 + a / 2))⁻¹ *
        parabolicCylinderEven a z +
      -(Real.sqrt π * (2 : ℂ) ^ (-(a / 2 - 1 / 4)) * (Gamma (1 / 4 + a / 2))⁻¹) *
        parabolicCylinderOdd a z :=
  funext fun z => by rw [parabolicCylinderU_def, neg_mul, ← sub_eq_add_neg]

/-- `V(a, ·)` as the combination `V(a, 0) u₁(a, ·) + V′(a, 0) u₂(a, ·)`. -/
private theorem parabolicCylinderV_eq_fun (a : ℂ) : parabolicCylinderV a = fun z =>
    π * (2 : ℂ) ^ (a / 2 + 1 / 4) * (Gamma (3 / 4 - a / 2))⁻¹ ^ 2 * (Gamma (1 / 4 + a / 2))⁻¹ *
        parabolicCylinderEven a z +
      π * (2 : ℂ) ^ (a / 2 + 3 / 4) * (Gamma (1 / 4 - a / 2))⁻¹ ^ 2 * (Gamma (3 / 4 + a / 2))⁻¹ *
        parabolicCylinderOdd a z :=
  funext fun z => parabolicCylinderV_def a z

/-- **Weber's equation** (DLMF 12.2.2) for `U`: `U′′(a, z) = (z²/4 + a) U(a, z)`. -/
theorem deriv_deriv_parabolicCylinderU (a z : ℂ) :
    deriv^[2] (parabolicCylinderU a) z = (z ^ 2 / 4 + a) * parabolicCylinderU a z := by
  conv_lhs => rw [parabolicCylinderU_eq_fun]
  rw [deriv_deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd, parabolicCylinderU_def]
  ring

/-- **Weber's equation** (DLMF 12.2.2) for `V`: `V′′(a, z) = (z²/4 + a) V(a, z)`. -/
theorem deriv_deriv_parabolicCylinderV (a z : ℂ) :
    deriv^[2] (parabolicCylinderV a) z = (z ^ 2 / 4 + a) * parabolicCylinderV a z := by
  conv_lhs => rw [parabolicCylinderV_eq_fun]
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
theorem parabolicCylinderU_zero_right (a : ℂ) :
    parabolicCylinderU a 0 = Real.sqrt π / ((2 : ℂ) ^ (a / 2 + 1 / 4) * Gamma (3 / 4 + a / 2)) := by
  rw [parabolicCylinderU_def, parabolicCylinderEven_zero_right, parabolicCylinderOdd_zero_right]
  simp only [cpow_neg, div_eq_mul_inv, mul_inv]
  ring

/-- **DLMF 12.2.7**: `U′(a, 0) = −√π / (2^{a/2−¼} Γ(¼ + a/2))`, for every `a`; at the poles of
`Γ(¼ + a/2)` both sides are `0`. -/
theorem deriv_parabolicCylinderU_zero_right (a : ℂ) :
    deriv (parabolicCylinderU a) 0 =
      -Real.sqrt π / ((2 : ℂ) ^ (a / 2 - 1 / 4) * Gamma (1 / 4 + a / 2)) := by
  rw [parabolicCylinderU_eq_fun, deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [deriv_parabolicCylinderEven_zero_right, deriv_parabolicCylinderOdd_zero_right,
    cpow_neg, div_eq_mul_inv, mul_inv]
  ring

/-- **DLMF 12.2.8**: `V(a, 0) = π 2^{a/2+¼} / (Γ(¾ − a/2)² Γ(¼ + a/2))`, for every `a`; at the
poles of either Gamma factor both sides are `0`. -/
theorem parabolicCylinderV_zero_right (a : ℂ) :
    parabolicCylinderV a 0 =
      π * (2 : ℂ) ^ (a / 2 + 1 / 4) / (Gamma (3 / 4 - a / 2) ^ 2 * Gamma (1 / 4 + a / 2)) := by
  rw [parabolicCylinderV_def, parabolicCylinderEven_zero_right, parabolicCylinderOdd_zero_right]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-- **DLMF 12.2.9**: `V′(a, 0) = π 2^{a/2+¾} / (Γ(¼ − a/2)² Γ(¾ + a/2))`, for every `a`; at the
poles of either Gamma factor both sides are `0`. -/
theorem deriv_parabolicCylinderV_zero_right (a : ℂ) :
    deriv (parabolicCylinderV a) 0 =
      π * (2 : ℂ) ^ (a / 2 + 3 / 4) / (Gamma (1 / 4 - a / 2) ^ 2 * Gamma (3 / 4 + a / 2)) := by
  rw [parabolicCylinderV_eq_fun, deriv_mul_parabolicCylinderEven_add_mul_parabolicCylinderOdd]
  simp only [deriv_parabolicCylinderEven_zero_right, deriv_parabolicCylinderOdd_zero_right,
    div_eq_mul_inv, mul_inv, inv_pow]
  ring

/-! ### Special values -/

/-- `U(−½, z) = e^{−z²/4}`: the coefficient of `u₂` vanishes because `Γ(0)⁻¹ = 0`. -/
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
theorem parabolicCylinderU_neg_three_halves (z : ℂ) :
    parabolicCylinderU (-3 / 2) z = z * exp (-z ^ 2 / 4) := by
  have h₁ : (3 / 4 : ℂ) + -3 / 2 / 2 = 0 := by norm_num
  have h₂ : (1 / 4 : ℂ) + -3 / 2 / 2 = -1 / 2 := by norm_num
  have h₃ : -((-3 / 2 : ℂ) / 2 - 1 / 4) = 1 := by norm_num
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  -- `Γ(−½) = −2√π`, from `Γ(½) = −½ Γ(−½)`
  have hΓ : Gamma (-1 / 2) = -2 * Real.sqrt π := by
    have h := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq_sqrt] at h
    linear_combination 2 * h
  rw [parabolicCylinderU_def, h₁, h₂, h₃, Gamma_zero, inv_zero, hΓ, cpow_one,
    parabolicCylinderOdd_neg_three_halves]
  field_simp
  ring

end TauCeti
