/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian

/-!
# Wronskians and connection of Whittaker's functions

On the slit plane, Whittaker's functions `𝐌_{κ,μ}(z) = e^{−z/2} z^{½+μ} 𝐌(½ + μ − κ, 1 + 2μ, z)`,
`M_{κ,μ} = Γ(1 + 2μ) 𝐌_{κ,μ}` and `W_{κ,μ}(z) = e^{−z/2} z^{½+μ} U(½ + μ − κ, 1 + 2μ, z)` have the
Wronskians (written `𝒲{f, g} = f g′ − f′ g`)

* `𝒲{𝐌_{κ,μ}, 𝐌_{κ,−μ}} = −sin(2πμ)/π`,
* `𝒲{𝐌_{κ,μ}, W_{κ,μ}} = −1/Γ(½ + μ − κ)`,
* `𝒲{𝐌_{κ,−μ}, W_{κ,μ}} = −1/Γ(½ − μ − κ)`,

for all complex `κ`, `μ`. They are Kummer's Wronskians DLMF 13.2.33, 13.2.34 and 13.2.36,
multiplied by the square `e^{−z} z^{1+2μ}` of the common prefactor. Multiplying by the Gamma
factors gives DLMF 13.14.25, 13.14.26 and 13.14.28: `𝒲{M_{κ,μ}, M_{κ,−μ}} = −2μ` for
`2μ ∉ ℤ ∖ {0}` (under the totalized definition `M_{κ,−½} = 0`, so the condition is needed), and
`𝒲{M_{κ,±μ}, W_{κ,μ}} = −Γ(1 ± 2μ)/Γ(½ ± μ − κ)` for every `μ` (at a pole of `Γ(1 ± 2μ)` the
right-hand side is infinite in DLMF; with Lean's convention `Γ(−n) = 0`, both sides are `0` there).

Kummer's connection formula DLMF 13.2.41 gives the connection formula DLMF 13.14.32, for all
`κ`, `μ` and both signs,
`𝐌_{κ,μ}(z) = e^{∓(½+μ−κ)πi} W_{κ,μ}(z)/Γ(½ + μ + κ) + e^{±κπi} W_{−κ,μ}(e^{±πi} z)/Γ(½ + μ − κ)`,
where `W_{−κ,μ}(e^{±πi} z)` is Whittaker's function on the logarithmic plane
(`Complex.whittakerWLog`) at `log z ± πi`. The bracket formula for `U` (DLMF 13.2.42) gives the
connection formula DLMF 13.14.33, for `2μ ∉ ℤ`,
`W_{κ,μ} = (π / sin 2πμ) (𝐌_{κ,−μ}/Γ(½ + μ − κ) − 𝐌_{κ,μ}/Γ(½ − μ − κ))`, that is,
`W_{κ,μ} = Γ(−2μ)/Γ(½ − μ − κ) M_{κ,μ} + Γ(2μ)/Γ(½ + μ − κ) M_{κ,−μ}`.

## Main results

* `Complex.wronskian_regularizedWhittakerM_neg`,
  `Complex.wronskian_regularizedWhittakerM_whittakerW`,
  `Complex.wronskian_regularizedWhittakerM_neg_whittakerW`: the regularized Wronskians.
* `Complex.wronskian_whittakerM_neg` (DLMF 13.14.25), `Complex.wronskian_whittakerM_whittakerW`
  (DLMF 13.14.26), `Complex.wronskian_whittakerM_neg_whittakerW` (DLMF 13.14.28).
* `Complex.regularizedWhittakerMLog_eq_whittakerWLog_add`,
  `Complex.regularizedWhittakerM_eq_whittakerW_add`: the connection formula DLMF 13.14.32, both
  signs, on the logarithmic plane and for `z ≠ 0`.
* `Complex.whittakerWLog_eq_div_sin`, `Complex.whittakerW_eq_div_sin`: the connection formula
  DLMF 13.14.33 in regularized form; `Complex.whittakerW_eq_whittakerM_add`: DLMF 13.14.33.

## References

* NIST *Digital Library of Mathematical Functions*, §13.2(vii), §13.14(v) and §13.14(vi),
  <https://dlmf.nist.gov/13.14>.
* R. Beals and R. Wong, *Special Functions and Orthogonal Polynomials*, Cambridge University
  Press, 2016, (6.7.4), (6.7.5) and (6.7.7), pp. 206–207.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, (2.18a), (2.19) and
  (2.32), pp. 19–25.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §16.41, p. 346.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Confluent/Whittaker.lean` (`wronskian_whittakerM`, `wronskian_whittakerM_W`,
`wronskian_whittakerM_neg_W`) and `DLMF/Confluent/Basic/Whittaker.lean`
(`whittakerW_eq_connection`), here derived from Tau Ceti's Kummer Wronskians and stated with the
regularized function `𝐌_{κ,μ}` as well.
-/

public section

open Filter Set
open scoped Real Topology

namespace Complex

/-- `𝐌_{κ,μ}` as the Whittaker prefactor times Olver's `𝐌`. -/
private theorem regularizedWhittakerM_eq_fun (κ μ : ℂ) : regularizedWhittakerM κ μ = fun w =>
    exp (-(w / 2)) * w ^ (1 / 2 + μ) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} w :=
  funext fun w => by rw [regularizedWhittakerM_def, neg_div]

/-- `W_{κ,μ}` as the Whittaker prefactor times Tricomi's `U`. -/
private theorem whittakerW_eq_fun (κ μ : ℂ) : whittakerW κ μ = fun w =>
    exp (-(w / 2)) * w ^ (1 / 2 + μ) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) w :=
  funext fun w => by rw [whittakerW_def, neg_div]

/-- The power `z^{½−μ}` of the prefactor for `−μ` is `z^{½+μ} z^{1−b}`, with `b = 1 + 2μ`. -/
private theorem cpow_one_half_add_neg (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 / 2 + -μ) = z ^ (1 / 2 + μ) * z ^ (1 - (1 + 2 * μ)) := by
  rw [← cpow_add _ _ hz]
  congr 1
  ring

/-- `𝐌_{κ,−μ}` as the prefactor of `𝐌_{κ,μ}` times the shifted Kummer solution
`w^{1−b} 𝐌(a − b + 1, 2 − b, w)`, with `a = ½ + μ − κ` and `b = 1 + 2μ`. At `w = 0` both sides
are `0`. -/
private theorem regularizedWhittakerM_neg_eq_fun (κ μ : ℂ) :
    regularizedWhittakerM κ (-μ) = fun w => exp (-(w / 2)) * w ^ (1 / 2 + μ) *
      (w ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} w) := by
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  ext w
  rw [regularizedWhittakerM_def, neg_div, ha, hb]
  obtain rfl | hw := eq_or_ne w 0
  · -- The powers of `0` vanish unless `μ = ±½`.
    have hl : (0 : ℂ) ^ (1 / 2 + -μ) * regularizedHGFun {1 / 2 + -μ - κ} {1 + 2 * -μ} 0 = 0 := by
      rw [regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero]
      obtain h | h := eq_or_ne (1 / 2 + -μ) 0
      · have h' : 1 + 2 * -μ = 0 := by linear_combination 2 * h
        rw [h', Gamma_zero, inv_zero, mul_zero]
      · rw [zero_cpow h, zero_mul]
    have hr : (0 : ℂ) ^ (1 / 2 + μ) * 0 ^ (1 - (1 + 2 * μ)) = 0 := by
      obtain h | h := eq_or_ne (1 / 2 + μ) 0
      · have h' : 1 - (1 + 2 * μ) = 1 := by linear_combination -2 * h
        rw [h', cpow_one, mul_zero]
      · rw [zero_cpow h, zero_mul]
    linear_combination exp (-(0 / 2)) * hl -
      exp (-(0 / 2)) * regularizedHGFun {1 / 2 + -μ - κ} {1 + 2 * -μ} 0 * hr
  rw [cpow_one_half_add_neg μ hw]
  ring

/-- The square of the Whittaker prefactor cancels `z^{−(1+2μ)} e^z`. -/
private theorem whittaker_prefactor_sq_mul {μ z : ℂ} (hz : z ≠ 0) :
    (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * (exp z * z ^ (-(1 + 2 * μ))) = 1 := by
  have he : exp (-(z / 2)) ^ 2 * exp z = 1 := by
    rw [← exp_natCast_mul, ← exp_add, ← exp_zero]
    congr 1
    push_cast
    ring
  have hp : (z ^ (1 / 2 + μ)) ^ 2 * z ^ (-(1 + 2 * μ)) = 1 := by
    rw [← cpow_nat_mul, ← cpow_add _ _ hz, ← cpow_zero z]
    congr 1
    push_cast
    ring
  linear_combination (z ^ (1 / 2 + μ)) ^ 2 * z ^ (-(1 + 2 * μ)) * he + hp

/-- The sine shift `sin(π(1 + 2μ)) = −sin(2πμ)`. -/
private theorem sin_pi_mul_one_add_two_mul (μ : ℂ) :
    sin (π * (1 + 2 * μ)) = -sin (π * (2 * μ)) := by
  rw [show (π : ℂ) * (1 + 2 * μ) = π * (2 * μ) + π by ring, sin_add_pi]

/-- **The Wronskian of `𝐌_{κ,μ}` and `𝐌_{κ,−μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,μ} 𝐌_{κ,−μ}′ − 𝐌_{κ,μ}′ 𝐌_{κ,−μ} = −sin(2πμ)/π`. -/
theorem wronskian_regularizedWhittakerM_neg (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (regularizedWhittakerM κ (-μ)) z -
        deriv (regularizedWhittakerM κ μ) z * regularizedWhittakerM κ (-μ) z =
      -sin (2 * π * μ) / π := by
  have hu : DifferentiableAt ℂ (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z :=
    differentiable_regularizedHGFun_of_card_le (by simp) z
  have hv := (differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  rw [regularizedWhittakerM_neg_eq_fun, regularizedWhittakerM_eq_fun,
    wronskian_exp_mul_cpow_mul hu hv hz, wronskian_regularizedHGFun_singleton_cpow_mul _ _ hz,
    sin_pi_mul_one_add_two_mul, show (2 : ℂ) * π * μ = π * (2 * μ) by ring]
  linear_combination
    -sin (π * (2 * μ)) / π * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- **The Wronskian of `𝐌_{κ,μ}` and `W_{κ,μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,μ} W_{κ,μ}′ − 𝐌_{κ,μ}′ W_{κ,μ} = −1/Γ(½ + μ − κ)`. -/
theorem wronskian_regularizedWhittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 / 2 + μ - κ))⁻¹ := by
  have hu : DifferentiableAt ℂ (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z :=
    differentiable_regularizedHGFun_of_card_le (by simp) z
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt
  rw [regularizedWhittakerM_eq_fun, whittakerW_eq_fun, wronskian_exp_mul_cpow_mul hu hU hz,
    wronskian_regularizedHGFun_singleton_kummerU _ _ hz]
  linear_combination
    -(Gamma (1 / 2 + μ - κ))⁻¹ * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- **The Wronskian of `𝐌_{κ,−μ}` and `W_{κ,μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,−μ} W_{κ,μ}′ − 𝐌_{κ,−μ}′ W_{κ,μ} = −1/Γ(½ − μ − κ)`. -/
theorem wronskian_regularizedWhittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 / 2 - μ - κ))⁻¹ := by
  have hv := (differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt
  rw [regularizedWhittakerM_neg_eq_fun, whittakerW_eq_fun,
    wronskian_exp_mul_cpow_mul hv hU hz,
    wronskian_cpow_mul_regularizedHGFun_singleton_kummerU _ _ hz,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  linear_combination
    -(Gamma (1 / 2 - μ - κ))⁻¹ * whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)

/-- `M_{κ,μ}` as the constant multiple `Γ(1 + 2μ) 𝐌_{κ,μ}`, as functions. -/
private theorem whittakerM_eq_fun (κ μ : ℂ) :
    whittakerM κ μ = fun w => Gamma (1 + 2 * μ) * regularizedWhittakerM κ μ w :=
  funext (whittakerM_eq_Gamma_mul_regularizedWhittakerM κ μ)

/-- **The Wronskian of `M_{κ,μ}` and `M_{κ,−μ}`** (DLMF 13.14.25): on the slit plane,
`M_{κ,μ} M_{κ,−μ}′ − M_{κ,μ}′ M_{κ,−μ} = −2μ` when `2μ` is not a nonzero integer. At a nonzero
integer `2μ = n`, the totalized `M_{κ,−|μ|}` is identically `0`, and so is the Wronskian. -/
theorem wronskian_whittakerM_neg (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, n ≠ 0 → 2 * μ ≠ n) {z : ℂ}
    (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerM κ (-μ)) z -
        deriv (whittakerM κ μ) z * whittakerM κ (-μ) z = -2 * μ := by
  have hm : (1 : ℂ) + 2 * -μ = 1 - 2 * μ := by ring
  have ha : (2 : ℂ) * π * μ = π * (2 * μ) := by ring
  have h₁ : Gamma (1 + 2 * μ) ≠ 0 := Gamma_ne_zero fun m h =>
    hμ (-(m + 1)) (by omega) (by push_cast; linear_combination h)
  have h₂ : Gamma (1 - 2 * μ) ≠ 0 := Gamma_ne_zero fun m h =>
    hμ (m + 1) (by omega) (by push_cast; linear_combination -h)
  have hΓ : Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) * (sin (2 * π * μ) / π) = 2 * μ := by
    rw [hm, ha, ← mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub]
    field_simp
  rw [whittakerM_eq_fun, whittakerM_eq_fun, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) *
    wronskian_regularizedWhittakerM_neg κ μ hz - hΓ

/-- **The Wronskian of `M_{κ,μ}` and `W_{κ,μ}`** (DLMF 13.14.26): on the slit plane, for all
complex `κ` and `μ`, `M_{κ,μ} W_{κ,μ}′ − M_{κ,μ}′ W_{κ,μ} = −Γ(1 + 2μ)/Γ(½ + μ − κ)`. With Lean's
convention `Γ(−n) = 0`, both sides are `0` at a pole of `Γ(1 + 2μ)`, where DLMF's right-hand side
is infinite. -/
theorem wronskian_whittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z - deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -Gamma (1 + 2 * μ) / Gamma (1 / 2 + μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * wronskian_regularizedWhittakerM_whittakerW κ μ hz

/-- **The Wronskian of `M_{κ,−μ}` and `W_{κ,μ}`** (DLMF 13.14.28): on the slit plane, for all
complex `κ` and `μ`, `M_{κ,−μ} W_{κ,μ}′ − M_{κ,−μ}′ W_{κ,μ} = −Γ(1 − 2μ)/Γ(½ − μ − κ)`. With Lean's
convention `Γ(−n) = 0`, both sides are `0` at a pole of `Γ(1 − 2μ)`, where DLMF's right-hand side
is infinite. -/
theorem wronskian_whittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ (-μ)) z * whittakerW κ μ z =
      -Gamma (1 - 2 * μ) / Gamma (1 / 2 - μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field', show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring]
  linear_combination Gamma (1 - 2 * μ) * wronskian_regularizedWhittakerM_neg_whittakerW κ μ hz

/-! ### The connection formulas -/

/-- **The connection formula** DLMF 13.14.32 on the logarithmic plane `z = e^w`, both signs, for
all `κ`, `μ` and `w`:
`𝐌_{κ,μ}(e^w) = e^{∓(½+μ−κ)πi} W_{κ,μ}(e^w) / Γ(½ + μ + κ) +
e^{±κπi} W_{−κ,μ}(e^{w±πi}) / Γ(½ + μ − κ)`. It is Kummer's connection formula DLMF 13.2.41 at
`a = ½ + μ − κ`, `b = 1 + 2μ`. -/
theorem regularizedWhittakerMLog_eq_whittakerWLog_add (κ μ w : ℂ) :
    regularizedWhittakerMLog κ μ w =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerWLog (-κ) μ (w + π * I) ∧
      regularizedWhittakerMLog κ μ w =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerWLog κ μ w +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (w - π * I) := by
  -- DLMF 13.2.41 at `a = ½ + μ − κ`, `b = 1 + 2μ`, where `b − a = ½ + μ − (−κ)`
  obtain ⟨h₁, h₂⟩ := regularizedHGFun_exp_eq_kummerULog_add (1 / 2 + μ - κ) (1 + 2 * μ) w
  have hc : 1 + 2 * μ - (1 / 2 + μ - κ) = 1 / 2 + μ - -κ := by ring
  have hΓ : Gamma (1 / 2 + μ - -κ) = Gamma (1 / 2 + μ + κ) := by rw [sub_neg_eq_add]
  rw [hc, hΓ] at h₁ h₂
  -- the prefactors: `e^{w±πi} = −e^w`
  have hp : cexp (w + π * I) = -cexp w := by rw [Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  have hm : cexp (w - π * I) = -cexp w := by
    rw [Complex.exp_sub, exp_pi_mul_I, div_neg, div_one]
  have hE₁ : cexp (κ * π * I) * (cexp (-cexp (w + π * I) / 2) * cexp ((1 / 2 + μ) * (w + π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp ((1 / 2 + μ - -κ) * π * I) * cexp (cexp w)) := by
    simp only [hp, ← Complex.exp_add]
    congr 1
    ring
  have hE₂ : cexp (-(κ * π * I)) *
      (cexp (-cexp (w - π * I) / 2) * cexp ((1 / 2 + μ) * (w - π * I))) =
      cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
        (cexp (-((1 / 2 + μ - -κ) * π * I)) * cexp (cexp w)) := by
    simp only [hm, ← Complex.exp_add]
    congr 1
    ring
  simp only [regularizedWhittakerMLog_def, whittakerWLog_def]
  constructor
  · rw [h₁]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w + π * I))) * hE₁
  · rw [h₂]
    linear_combination (-((Gamma (1 / 2 + μ - κ))⁻¹ *
      kummerULog (1 / 2 + μ - -κ) (1 + 2 * μ) (w - π * I))) * hE₂

/-- **The connection formula** DLMF 13.14.32, both signs, for all `κ`, `μ` and every `z ≠ 0`:
`𝐌_{κ,μ}(z) = e^{∓(½+μ−κ)πi} W_{κ,μ}(z) / Γ(½ + μ + κ) +
e^{±κπi} W_{−κ,μ}(e^{±πi} z) / Γ(½ + μ − κ)`, where `W_{−κ,μ}(e^{±πi} z)` is Whittaker's
function on the logarithmic plane at `log z ± πi`. -/
theorem regularizedWhittakerM_eq_whittakerW_add (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    regularizedWhittakerM κ μ z =
        cexp (-((1 / 2 + μ - κ) * π * I)) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (κ * π * I) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z + π * I) ∧
      regularizedWhittakerM κ μ z =
        cexp ((1 / 2 + μ - κ) * π * I) * (Gamma (1 / 2 + μ + κ))⁻¹ * whittakerW κ μ z +
          cexp (-(κ * π * I)) * (Gamma (1 / 2 + μ - κ))⁻¹ *
            whittakerWLog (-κ) μ (log z - π * I) := by
  simpa only [regularizedWhittakerMLog_log _ _ hz, whittakerWLog_log _ _ hz] using
    regularizedWhittakerMLog_eq_whittakerWLog_add κ μ (log z)

/-- `𝐌_{κ,−μ}(e^w)` is the Whittaker prefactor of `𝐌_{κ,μ}(e^w)` times the second solution
`e^{(1−b)w} 𝐌(a − b + 1, 2 − b, e^w)` of Kummer's equation at `a = ½ + μ − κ`, `b = 1 + 2μ`. -/
private theorem regularizedWhittakerMLog_neg_eq (κ μ w : ℂ) :
    regularizedWhittakerMLog κ (-μ) w = cexp (-cexp w / 2) * cexp ((1 / 2 + μ) * w) *
      (cexp ((1 - (1 + 2 * μ)) * w) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} (cexp w)) := by
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ := by ring
  have hb : 2 - (1 + 2 * μ) = 1 + 2 * -μ := by ring
  have he : cexp ((1 / 2 + μ) * w) * cexp ((1 - (1 + 2 * μ)) * w) = cexp ((1 / 2 + -μ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [regularizedWhittakerMLog_def, ha, hb, ← he]
  ring

/-- **DLMF 13.14.33** in regularized form on the logarithmic plane: for `2μ ∉ ℤ` and every `w`,
`W_{κ,μ}(e^w) = (π / sin 2πμ) (𝐌_{κ,−μ}(e^w) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(e^w) / Γ(½ − μ − κ))`. -/
theorem whittakerWLog_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (w : ℂ) :
    whittakerWLog κ μ w = π / sin (2 * π * μ) *
      (regularizedWhittakerMLog κ (-μ) w / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerMLog κ μ w / Gamma (1 / 2 - μ - κ)) := by
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n h => hμ (n - 1) (by
    push_cast
    linear_combination h)
  have ha : 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ := by ring
  rw [whittakerWLog_def, kummerULog_eq_div_sin _ hb, kummerUBracket_def,
    sin_pi_mul_one_add_two_mul, show (π : ℂ) * (2 * μ) = 2 * π * μ by ring,
    regularizedWhittakerMLog_neg_eq, regularizedWhittakerMLog_def, ha, div_neg]
  ring

/-- **DLMF 13.14.33** in regularized form: for `2μ ∉ ℤ` and every `z`,
`W_{κ,μ}(z) = (π / sin 2πμ) (𝐌_{κ,−μ}(z) / Γ(½ + μ − κ) − 𝐌_{κ,μ}(z) / Γ(½ − μ − κ))`. At
`z = 0` both sides vanish, since `½ + μ ≠ 0`. -/
theorem whittakerW_eq_div_sin (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z = π / sin (2 * π * μ) *
      (regularizedWhittakerM κ (-μ) z / Gamma (1 / 2 + μ - κ) -
        regularizedWhittakerM κ μ z / Gamma (1 / 2 - μ - κ)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hp : 1 / 2 + μ ≠ 0 := fun h => hμ (-1) (by
      push_cast
      linear_combination 2 * h)
    rw [whittakerW_def, zero_cpow hp]
    simp
  rw [← whittakerWLog_log _ _ hz, whittakerWLog_eq_div_sin κ hμ,
    regularizedWhittakerMLog_log _ _ hz, regularizedWhittakerMLog_log _ _ hz]

/-- **The connection formula** DLMF 13.14.33: for `2μ ∉ ℤ` and every `z`,
`W_{κ,μ}(z) = Γ(−2μ)/Γ(½ − μ − κ) M_{κ,μ}(z) + Γ(2μ)/Γ(½ + μ − κ) M_{κ,−μ}(z)`; it is the bracket
formula for Tricomi's `U` (DLMF 13.2.42). At `z = 0` the identity holds only by Lean's convention
`0^s = 0` (all three terms are then `0`); it is not an analytic statement there. -/
theorem whittakerW_eq_whittakerM_add (κ : ℂ) {μ : ℂ} (hμ : ∀ n : ℤ, 2 * μ ≠ n) (z : ℂ) :
    whittakerW κ μ z =
      Gamma (-2 * μ) * (Gamma (1 / 2 - μ - κ))⁻¹ * whittakerM κ μ z +
        Gamma (2 * μ) * (Gamma (1 / 2 + μ - κ))⁻¹ * whittakerM κ (-μ) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have hp : (1 / 2 + μ : ℂ) ≠ 0 := fun h => hμ (-1) (by push_cast; linear_combination 2 * h)
    have hm : (1 / 2 + -μ : ℂ) ≠ 0 := fun h => hμ 1 (by push_cast; linear_combination -2 * h)
    rw [whittakerW_def, whittakerM_def, whittakerM_def, zero_cpow hp, zero_cpow hm]
    simp
  have hb : ∀ n : ℤ, 1 + 2 * μ ≠ n := fun n hn => hμ (n - 1) (by push_cast; linear_combination hn)
  have hs := sin_pi_mul_one_add_two_mul μ
  have h₁ : Gamma (-2 * μ) * Gamma (1 + 2 * μ) = π / sin (π * (1 + 2 * μ)) := by
    have h := Gamma_mul_Gamma_one_sub (-2 * μ)
    rw [show (1 : ℂ) - -2 * μ = 1 + 2 * μ by ring,
      show (π : ℂ) * (-2 * μ) = -(π * (2 * μ)) by ring, sin_neg] at h
    rw [h, hs]
  have h₂ : Gamma (2 * μ) * Gamma (1 - 2 * μ) = -(π / sin (π * (1 + 2 * μ))) := by
    rw [Gamma_mul_Gamma_one_sub, hs, div_neg, neg_neg]
  rw [whittakerW_def, kummerU_eq_div_sin _ hb hz, whittakerM_def, whittakerM_def,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring,
    show 1 / 2 + -μ - κ = 1 / 2 - μ - κ by ring, show (2 : ℂ) - (1 + 2 * μ) = 1 - 2 * μ by ring,
    show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring, cpow_one_half_add_neg μ hz, neg_div]
  linear_combination
    (-(Gamma (1 / 2 - μ - κ))⁻¹ * exp (-(z / 2)) * z ^ (1 / 2 + μ) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z) * h₁ +
    (-(Gamma (1 / 2 + μ - κ))⁻¹ * exp (-(z / 2)) * z ^ (1 / 2 + μ) * z ^ (1 - (1 + 2 * μ)) *
      regularizedHGFun {1 / 2 - μ - κ} {1 - 2 * μ} z) * h₂

end Complex
