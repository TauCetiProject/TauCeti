/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet

/-!
# The pairs of local solutions of the hypergeometric equation at `0` and at `1`

The hypergeometric equation (DLMF 15.10.1)

`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`

has regular singular points at `0`, with exponents `0` and `1 − c`, and at `1`, with exponents `0`
and `c − a − b`. In regularized form, with `𝐅 = Complex.regularizedGaussHGFun` and principal
powers, its local solutions there (DLMF 15.10.2 and 15.10.4) are

* at `0`: `𝐅(a, b; c; z)` and `z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)`, on the slit unit disk
  `slitPlane ∩ Metric.ball 0 1`;
* at `1`: `𝐅(a, b; a + b − c + 1; 1 − z)` and
  `(1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)`, where `1 − z` lies in the slit unit disk.

This file proves, for all complex `a`, `b`, `c`, that these functions are holomorphic and solve
15.10.1 on those sets, and computes the Wronskians of the two pairs:

* `𝒲{𝐅(a, b; c; z), z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)}`
  `= (sin πc / π) z^{−c} (1 − z)^{c−a−b−1}`,
* `𝒲{𝐅(a, b; a + b − c + 1; 1 − z), (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)}`
  `= (sin π(a + b − c) / π) z^{−c} (1 − z)^{c−a−b−1}`,

the regularized forms of DLMF 15.10.3 and 15.10.5. So the pair at `0` is fundamental exactly when
`c ∉ ℤ` and the pair at `1` exactly when `c − a − b ∉ ℤ`, and then every solution of 15.10.1 on a
preconnected open subset of the respective set is a combination of the pair with constant
coefficients. For `ordinaryHypergeometric`, with the third parameters off the poles of `Γ`, the
Wronskians are `(1 − c) z^{−c} (1 − z)^{c−a−b−1}` (DLMF 15.10.3) and
`(a + b − c) z^{−c} (1 − z)^{c−a−b−1}` (DLMF 15.10.5).

By Abel's identity
(`IsOpen.exists_wronskian_eq_mul_cpow_mul_one_sub_cpow_of_hypergeometricEquation`) the Wronskian of
any two solutions is a constant multiple of `z^{−c} (1 − z)^{c−a−b−1}`; the content here is the
value of the constant for these pairs.

## Main results

* `Complex.cpow_mul_regularizedGaussHGFun_ode`: the second solution at `0` (for the first, see
  `Complex.regularizedGaussHGFun_ode`).
* `Complex.wronskian_regularizedGaussHGFun_cpow_mul`,
  `Complex.wronskian_regularizedGaussHGFun_cpow_mul_ne_zero_iff`,
  `Complex.wronskian_ordinaryHypergeometric_cpow_mul`: the Wronskian at `0`.
* `IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_of_hypergeometricEquation`: the pair at `0`
  spans the solutions for `c ∉ ℤ`.
* `TauCeti.hypergeometricEquation_comp_one_sub_iff`: `z ↦ 1 − z` maps the solutions of 15.10.1
  for `(a, b, a + b − c + 1)` to those for `(a, b, c)`.
* `Complex.regularizedGaussHGFun_one_sub_ode`,
  `Complex.one_sub_cpow_mul_regularizedGaussHGFun_one_sub_ode`: the solutions at `1`;
  `Complex.ordinaryHypergeometric_one_sub_ode` is the first one without regularization.
* `Complex.wronskian_regularizedGaussHGFun_one_sub`,
  `Complex.wronskian_regularizedGaussHGFun_one_sub_ne_zero_iff`,
  `Complex.wronskian_ordinaryHypergeometric_one_sub`: the Wronskian at `1`.
* `IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_one_sub_of_hypergeometricEquation`: the pair
  at `1` spans the solutions for `c − a − b ∉ ℤ`.

## Implementation notes

Writing `F = 𝐅(a, b; c; ·)` and `G = 𝐅(a − c + 1, b − c + 1; 2 − c; ·)`, the Wronskian at `0` is
`z^{−c} H(z)` with `H = (1 − c) F G + z (F G′ − F′ G)`, a function holomorphic on the whole unit
disk. The two equations for `F` and `G` give `(1 − z) H′ = (a + b + 1 − c) H`, so
`(1 − z)^{a+b+1−c} H` is constant on the disk, equal to its value
`H(0) = (1 − c) / (Γ(c) Γ(2 − c))` at the origin, and
`(1 − c) / (Γ(c) Γ(2 − c)) = sin πc / π` by the recurrence and the reflection formula of `Γ`
(`Complex.one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub`). This avoids both a limit at the branch
point `0` and the connectedness of the slit disk. The pair at `1` is the pair at `0` for the
parameters `(a, b, a + b − c + 1)`, composed with `z ↦ 1 − z`.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.1–15.10.5,
  <https://dlmf.nist.gov/15.10>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.3.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §5.4.
-/

public section

noncomputable section

open Complex Filter
open scoped Real Topology

namespace TauCeti

/-- **The reflection `z ↦ 1 − z`** of the hypergeometric equation (DLMF 15.10.1): `w(z) = u(1 − z)`
solves 15.10.1 with parameters `(a, b, c)` at `z` exactly when `u` solves it with parameters
`(a, b, a + b − c + 1)` at `1 − z`. -/
theorem hypergeometricEquation_comp_one_sub_iff {a b c z : ℂ} {u : ℂ → ℂ} :
    z * (1 - z) * deriv^[2] (fun w => u (1 - w)) z +
        (c - (a + b + 1) * z) * deriv (fun w => u (1 - w)) z - a * b * u (1 - z) = 0 ↔
      (1 - z) * (1 - (1 - z)) * deriv^[2] u (1 - z) +
        (a + b - c + 1 - (a + b + 1) * (1 - z)) * deriv u (1 - z) - a * b * u (1 - z) = 0 := by
  have h₁ : deriv (fun w => u (1 - w)) = fun w => -deriv u (1 - w) :=
    funext fun w => deriv_comp_const_sub u 1 w
  have h₂ : deriv^[2] (fun w => u (1 - w)) z = deriv^[2] u (1 - z) := by
    rw [Function.iterate_succ_apply, Function.iterate_one, Function.iterate_succ_apply,
      Function.iterate_one, h₁, deriv.fun_neg, deriv_comp_const_sub (deriv u) 1 z, neg_neg]
  rw [h₂, h₁]
  constructor <;> intro h <;> linear_combination h

end TauCeti

namespace Complex

/-- The derivative of the second solution `z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)` on the slit
unit disk. -/
private theorem hasDerivAt_cpow_mul_regularizedGaussHGFun (a b c : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    HasDerivAt (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w)
      ((1 - c) * z ^ (-c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z +
        z ^ (1 - c) * deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) z) z := by
  have hp := (hasDerivAt_id z).cpow_const (c := 1 - c) hz
  have hG := (analyticAt_regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)
    hz₁).differentiableAt.hasDerivAt
  refine (hp.mul hG).congr_deriv ?_
  simp only [id, mul_one, show 1 - c - 1 = -c by ring]

/-- If `F` solves 15.10.1 with parameters `(a, b, c)` and `G` with `(a − c + 1, b − c + 1, 2 − c)`
at a point `w` of the open unit disk, then `(1 − z)^{a+b+1−c} H(z)`, with
`H = (1 − c) F G + z (F G′ − F′ G)`, has derivative `0` at `w`. -/
private theorem hasDerivAt_one_sub_cpow_mul_wronskianFactor {a b c w : ℂ} {F G : ℂ → ℂ}
    (hw : ‖w‖ < 1) (hF : DifferentiableAt ℂ F w) (hF' : DifferentiableAt ℂ (deriv F) w)
    (hG : DifferentiableAt ℂ G w) (hG' : DifferentiableAt ℂ (deriv G) w)
    (hoF : w * (1 - w) * deriv (deriv F) w + (c - (a + b + 1) * w) * deriv F w -
      a * b * F w = 0)
    (hoG : w * (1 - w) * deriv (deriv G) w +
      (2 - c - ((a - c + 1) + (b - c + 1) + 1) * w) * deriv G w -
        (a - c + 1) * (b - c + 1) * G w = 0) :
    HasDerivAt (fun z => (1 - z) ^ (a + b + 1 - c) *
      ((1 - c) * F z * G z + z * (F z * deriv G z - deriv F z * G z))) 0 w := by
  have hw₁ := one_sub_mem_slitPlane_of_norm_lt_one hw
  have hp := ((hasDerivAt_id' w).const_sub 1).cpow_const (c := a + b + 1 - c) hw₁
  have hH := ((hF.hasDerivAt.const_mul (1 - c)).mul hG.hasDerivAt).add
    ((hasDerivAt_id' w).mul ((hF.hasDerivAt.mul hG'.hasDerivAt).sub
      (hF'.hasDerivAt.mul hG.hasDerivAt)))
  -- `(1 − w)^s = (1 − w)^{s−1} (1 − w)`, and then the derivative is `(1 − w)^{s−1}` times
  -- `F` times the equation for `G` minus `G` times the equation for `F`.
  have hps : (1 - w) ^ (a + b + 1 - c) = (1 - w) ^ (a + b + 1 - c - 1) * (1 - w) := by
    simpa using TauCeti.cpow_add_one_of_ne_zero (slitPlane_ne_zero hw₁) (a + b + 1 - c - 1)
  refine (hp.mul hH).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  rw [hps]
  linear_combination (1 - w) ^ (a + b + 1 - c - 1) * (F w * hoG - G w * hoF)

/-- The function `H = (1 − c) F G + z (F G′ − F′ G)`, with `F = 𝐅(a, b; c; ·)` and
`G = 𝐅(a − c + 1, b − c + 1; 2 − c; ·)`, is `(1 − c) (Γ(c) Γ(2 − c))⁻¹ (1 − z)^{c−a−b−1}` on the
open unit disk. The Wronskian of the pair at `0` is `z^{−c} H(z)`. -/
private theorem wronskianFactor_eq (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - c) * regularizedGaussHGFun a b c z *
          regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z +
        z * (regularizedGaussHGFun a b c z *
            deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) z -
          deriv (regularizedGaussHGFun a b c) z *
            regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z) =
      (1 - c) * (Gamma c)⁻¹ * (Gamma (2 - c))⁻¹ * (1 - z) ^ (c - a - b - 1) := by
  let K : ℂ → ℂ := fun z => (1 - z) ^ (a + b + 1 - c) *
    ((1 - c) * regularizedGaussHGFun a b c z *
          regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z +
        z * (regularizedGaussHGFun a b c z *
            deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) z -
          deriv (regularizedGaussHGFun a b c) z *
            regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z))
  have hK (w : ℂ) (hw : ‖w‖ < 1) : HasDerivAt K 0 w := by
    have hFa := analyticAt_regularizedGaussHGFun a b c hw
    have hGa := analyticAt_regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) hw
    have hoF := regularizedGaussHGFun_ode a b c hw
    have hoG := regularizedGaussHGFun_ode (a - c + 1) (b - c + 1) (2 - c) hw
    rw [Function.iterate_succ_apply, Function.iterate_one] at hoF hoG
    exact hasDerivAt_one_sub_cpow_mul_wronskianFactor hw hFa.differentiableAt
      hFa.deriv.differentiableAt hGa.differentiableAt hGa.deriv.differentiableAt hoF
      (by linear_combination hoG)
  have hconst : K z = K 0 := by
    refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw => ?_) (fun w hw => ?_) (by simpa using hz) (Metric.mem_ball_self zero_lt_one)
    · exact (hK w (by simpa using hw)).differentiableAt.differentiableWithinAt
    · exact (hK w (by simpa using hw)).deriv
  have hK₀ : K 0 = (1 - c) * (Gamma c)⁻¹ * (Gamma (2 - c))⁻¹ := by
    simp only [K, sub_zero, one_cpow, regularizedGaussHGFun_zero, zero_mul, add_zero, one_mul]
  have hne : (1 - z) ^ (a + b + 1 - c) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)))
  rw [show c - a - b - 1 = -(a + b + 1 - c) by ring, cpow_neg, ← hK₀, ← hconst,
    eq_mul_inv_iff_mul_eq₀ hne]
  simp only [K]
  ring

/-! ### The second solution at `0` -/

/-- The second solution at `0`, `z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)`, is holomorphic on the
slit unit disk. -/
theorem differentiableOn_cpow_mul_regularizedGaussHGFun (a b c : ℂ) :
    DifferentiableOn ℂ
      (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w)
      (slitPlane ∩ Metric.ball 0 1) := fun _ hz =>
  (hasDerivAt_cpow_mul_regularizedGaussHGFun a b c hz.1
    (mem_ball_zero_iff.mp hz.2)).differentiableAt.differentiableWithinAt

/-- **The second solution at `0`** (DLMF 15.10.2): on the slit unit disk,
`w = z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)` satisfies the hypergeometric equation
`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`, for all complex `a`, `b`, `c`. -/
theorem cpow_mul_regularizedGaussHGFun_ode (a b c : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hz₁ : ‖z‖ < 1) :
    z * (1 - z) * deriv^[2]
        (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w) z +
      (c - (a + b + 1) * z) *
        deriv (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w) z -
      a * b * (z ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z) = 0 := by
  have hGa := analyticAt_regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) hz₁
  -- the derivative of the second solution, on a neighbourhood of `z`
  have hev : deriv (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w)
      =ᶠ[𝓝 z] fun w =>
        (1 - c) * w ^ (-c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w +
          w ^ (1 - c) * deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) w := by
    filter_upwards [(isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
      ⟨hz, mem_ball_zero_iff.mpr hz₁⟩] with w hw
    exact (hasDerivAt_cpow_mul_regularizedGaussHGFun a b c hw.1 (mem_ball_zero_iff.mp hw.2)).deriv
  have h2 : HasDerivAt
      (fun w => (1 - c) * w ^ (-c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w +
        w ^ (1 - c) * deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) w)
      ((1 - c) * (-c * z ^ (-c - 1)) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z +
        2 * (1 - c) * z ^ (-c) * deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c)) z +
        z ^ (1 - c) * deriv (deriv (regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c))) z)
      z := by
    have hp₁ := (hasDerivAt_id' z).cpow_const (c := -c) hz
    have hp₂ := (hasDerivAt_id' z).cpow_const (c := 1 - c) hz
    refine (((hp₁.const_mul (1 - c)).mul hGa.differentiableAt.hasDerivAt).add
      (hp₂.mul hGa.deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
    rw [show 1 - c - 1 = -c by ring]
    ring
  have hoG := regularizedGaussHGFun_ode (a - c + 1) (b - c + 1) (2 - c) hz₁
  rw [Function.iterate_succ_apply, Function.iterate_one] at hoG
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, h2.deriv,
    (hasDerivAt_cpow_mul_regularizedGaussHGFun a b c hz hz₁).deriv]
  have hz₀ := slitPlane_ne_zero hz
  have hpow := mul_cpow_sub_one hz₀ (-c)
  rw [← mul_cpow_sub_one hz₀ (1 - c), sub_sub_cancel_left]
  linear_combination z * z ^ (-c) * hoG -
    (1 - z) * (1 - c) * c * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z * hpow

/-! ### The Wronskian -/

/-- **The Wronskian of the regularized pair at `0`** (DLMF 15.10.3 in regularized form): on the
slit unit disk, for all complex `a`, `b`, `c`,
`𝒲{𝐅(a, b; c; z), z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)}`
`= (sin πc / π) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_regularizedGaussHGFun_cpow_mul (a b c : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (hz₁ : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z *
          deriv (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (regularizedGaussHGFun a b c) z *
          (z ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z) =
      sin (π * c) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  rw [(hasDerivAt_cpow_mul_regularizedGaussHGFun a b c hz hz₁).deriv,
    ← one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub,
    ← mul_cpow_sub_one (slitPlane_ne_zero hz) (1 - c), sub_sub_cancel_left]
  linear_combination z ^ (-c) * wronskianFactor_eq a b c hz₁

/-- The Wronskian of the regularized pair at `0` does not vanish at a point of the slit unit disk
exactly when `c ∉ ℤ`. -/
theorem wronskian_regularizedGaussHGFun_cpow_mul_ne_zero_iff (a b : ℂ) {c z : ℂ}
    (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    regularizedGaussHGFun a b c z *
          deriv (fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (regularizedGaussHGFun a b c) z *
          (z ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z) ≠ 0 ↔
      ∀ n : ℤ, c ≠ n := by
  rw [wronskian_regularizedGaussHGFun_cpow_mul a b c hz hz₁]
  rw [mul_ne_zero_iff_right (cpow_ne_zero_iff.2 (.inl
      (slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz₁)))),
    mul_ne_zero_iff_right (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz))),
    sin_pi_mul_div_pi_ne_zero_iff]

/-- **The Wronskian of the pair at `0`** (DLMF 15.10.3): if neither `c` nor `2 − c` is a
nonpositive integer, then on the slit unit disk
`𝒲{F(a, b; c; z), z^{1−c} F(a − c + 1, b − c + 1; 2 − c; z)} = (1 − c) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_ordinaryHypergeometric_cpow_mul (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc₂ : ∀ k : ℕ, 2 - c ≠ -k) (hz : z ∈ slitPlane) (hz₁ : ‖z‖ < 1) :
    ordinaryHypergeometric a b c z *
          deriv (fun w => w ^ (1 - c) *
            ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (ordinaryHypergeometric a b c) z *
          (z ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hΓ := Gamma_ne_zero hc
  have hΓ₂ := Gamma_ne_zero hc₂
  have hF : ordinaryHypergeometric a b c = fun w => Gamma c * regularizedGaussHGFun a b c w :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hc, mul_div_cancel₀ _ hΓ]
  have hG : (fun w => w ^ (1 - c) * ordinaryHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) =
      fun w => Gamma (2 - c) *
        (w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w) :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hc₂]; field_simp
  have hW := wronskian_regularizedGaussHGFun_cpow_mul a b c hz hz₁
  rw [← one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub] at hW
  have hGz := congrFun hG z
  rw [hG, hF, deriv_const_mul_field', deriv_const_mul_field']
  have hΓΓ : Gamma c * Gamma (2 - c) * ((1 - c) * (Gamma c)⁻¹ * (Gamma (2 - c))⁻¹) = 1 - c := by
    field_simp
  linear_combination Gamma c * Gamma (2 - c) * hW +
    z ^ (-c) * (1 - z) ^ (c - a - b - 1) * hΓΓ -
    Gamma c * deriv (regularizedGaussHGFun a b c) z * hGz

/-! ### The solution space -/

/-- **The regularized pair at `0` spans the solutions** for `c ∉ ℤ`: on a preconnected open subset
`U` of the slit unit disk, every holomorphic solution `w` of the hypergeometric equation
(DLMF 15.10.1) is `A 𝐅(a, b; c; z) + B z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)` with constants
`A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_of_hypergeometricEquation
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane ∩ Metric.ball 0 1) (hc : ∀ n : ℤ, c ≠ n) (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * regularizedGaussHGFun a b c z +
      B * (z ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) z) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  have hU₁ (z : ℂ) (hz : z ∈ U) : ‖z‖ < 1 := mem_ball_zero_iff.mp (hUs hz).2
  refine hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    (fun z hz => (analyticAt_regularizedGaussHGFun a b c
      (hU₁ z hz)).differentiableAt.differentiableWithinAt)
    ((differentiableOn_cpow_mul_regularizedGaussHGFun a b c).mono hUs) hw
    (fun z hz => ?_) (fun z hz => ?_) hw' hz₀
    ((wronskian_regularizedGaussHGFun_cpow_mul_ne_zero_iff a b (hUs hz₀).1 (hU₁ z₀ hz₀)).mpr hc)
  · have h := regularizedGaussHGFun_ode a b c (hU₁ z hz)
    rwa [Function.iterate_succ_apply, Function.iterate_one] at h
  · have h := cpow_mul_regularizedGaussHGFun_ode a b c (hUs hz).1 (hU₁ z hz)
    rwa [Function.iterate_succ_apply, Function.iterate_one] at h

/-! ### The pair at `1` -/

/-- For a symmetric kernel `F`, substituting `a + b − c + 1` for the lower parameter
in the second-solution expression at `0` rewrites it as
`w^{c−a−b} F(c − a, c − b; c − a − b + 1; w)`. -/
theorem cpow_mul_hypergeometric_reflect {F : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hs : ∀ a b c, F a b c = F b a c) (a b c : ℂ) :
    (fun w => w ^ (1 - (a + b - c + 1)) * F (a - (a + b - c + 1) + 1)
        (b - (a + b - c + 1) + 1) (2 - (a + b - c + 1)) w) =
      fun w => w ^ (c - a - b) * F (c - a) (c - b) (c - a - b + 1) w := by
  rw [show 1 - (a + b - c + 1) = c - a - b by ring, show a - (a + b - c + 1) + 1 = c - b by ring,
    show b - (a + b - c + 1) + 1 = c - a by ring, show 2 - (a + b - c + 1) = c - a - b + 1 by ring,
    hs (c - b)]

/-- Reflection through `z ↦ 1 - z` transfers the Wronskian formula at zero to the one at
one for any kernel symmetric in its first two parameters. -/
theorem wronskian_hypergeometric_reflect {F : ℂ → ℂ → ℂ → ℂ → ℂ}
    (hs : ∀ a b c, F a b c = F b a c) (a b c z : ℂ)
    (h : let d := a + b - c + 1
         F a b d (1 - z) *
             deriv (fun w => w ^ (1 - d) * F (a - d + 1) (b - d + 1) (2 - d) w) (1 - z) -
           deriv (F a b d) (1 - z) *
             ((1 - z) ^ (1 - d) * F (a - d + 1) (b - d + 1) (2 - d) (1 - z)) =
           sin (π * d) / π * (1 - z) ^ (-d) * (1 - (1 - z)) ^ (d - a - b - 1)) :
    F a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            F (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => F a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) * F (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      sin (π * (a + b - c)) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  dsimp only at h
  rw [cpow_mul_hypergeometric_reflect hs,
    congrFun (cpow_mul_hypergeometric_reflect hs a b c) (1 - z), sub_sub_cancel,
    show -(a + b - c + 1) = c - a - b - 1 by ring,
    show a + b - c + 1 - a - b - 1 = -c by ring, mul_add, mul_one, sin_add_pi] at h
  rw [deriv_comp_const_sub (fun w => w ^ (c - a - b) *
      F (c - a) (c - b) (c - a - b + 1) w) 1 z,
    deriv_comp_const_sub (F a b (a + b - c + 1)) 1 z]
  linear_combination -h

/-- **The first solution at `1`** (DLMF 15.10.4): where `‖1 − z‖ < 1`,
`w = 𝐅(a, b; a + b − c + 1; 1 − z)` satisfies the hypergeometric equation, for all complex `a`,
`b`, `c`. -/
theorem regularizedGaussHGFun_one_sub_ode (a b c : ℂ) {z : ℂ} (hz : ‖1 - z‖ < 1) :
    z * (1 - z) * deriv^[2] (fun w => regularizedGaussHGFun a b (a + b - c + 1) (1 - w)) z +
      (c - (a + b + 1) * z) *
        deriv (fun w => regularizedGaussHGFun a b (a + b - c + 1) (1 - w)) z -
      a * b * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) = 0 :=
  TauCeti.hypergeometricEquation_comp_one_sub_iff.mpr (regularizedGaussHGFun_ode a b _ hz)

/-- The first solution at `1` without regularization: where `‖1 − z‖ < 1` and `a + b − c + 1` is
not a nonpositive integer, `w = ₂F₁(a, b; a + b − c + 1; 1 − z)` satisfies the hypergeometric
equation for `(a, b, c)`. -/
theorem ordinaryHypergeometric_one_sub_ode (a b c : ℂ) (hc : ∀ k : ℕ, a + b - c + 1 ≠ -k) {z : ℂ}
    (hz : ‖1 - z‖ < 1) :
    z * (1 - z) * deriv^[2] (fun w => ordinaryHypergeometric a b (a + b - c + 1) (1 - w)) z +
      (c - (a + b + 1) * z) *
        deriv (fun w => ordinaryHypergeometric a b (a + b - c + 1) (1 - w)) z -
      a * b * ordinaryHypergeometric a b (a + b - c + 1) (1 - z) = 0 := by
  have hw : (fun w => ordinaryHypergeometric a b (a + b - c + 1) (1 - w)) =
      fun w => Gamma (a + b - c + 1) * regularizedGaussHGFun a b (a + b - c + 1) (1 - w) :=
    funext fun w => (Gamma_mul_regularizedGaussHGFun hc).symm
  have h := regularizedGaussHGFun_one_sub_ode a b c hz
  rw [Function.iterate_succ_apply, Function.iterate_one] at h ⊢
  rw [hw, ← Gamma_mul_regularizedGaussHGFun hc, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination Gamma (a + b - c + 1) * h

/-- The second solution at `1`, `(1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)`, is
holomorphic where `1 − z` lies in the slit unit disk. -/
theorem differentiableOn_one_sub_cpow_mul_regularizedGaussHGFun_one_sub (a b c : ℂ) :
    DifferentiableOn ℂ (fun w => (1 - w) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w))
      {z | 1 - z ∈ slitPlane ∧ ‖1 - z‖ < 1} := by
  have h := differentiableOn_cpow_mul_regularizedGaussHGFun a b (a + b - c + 1)
  rw [cpow_mul_hypergeometric_reflect regularizedGaussHGFun_symm] at h
  exact h.comp (differentiableOn_const 1 |>.sub differentiableOn_id) fun z hz =>
    ⟨hz.1, mem_ball_zero_iff.mpr hz.2⟩

/-- **The second solution at `1`** (DLMF 15.10.4): where `1 − z` lies in the slit unit disk,
`w = (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)` satisfies the hypergeometric equation,
for all complex `a`, `b`, `c`. -/
theorem one_sub_cpow_mul_regularizedGaussHGFun_one_sub_ode (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) (hz₁ : ‖1 - z‖ < 1) :
    z * (1 - z) * deriv^[2] (fun w => (1 - w) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w)) z +
      (c - (a + b + 1) * z) * deriv (fun w => (1 - w) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
      a * b * ((1 - z) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) = 0 := by
  have h := cpow_mul_regularizedGaussHGFun_ode a b (a + b - c + 1) hz hz₁
  rw [cpow_mul_hypergeometric_reflect regularizedGaussHGFun_symm,
    congrFun (cpow_mul_hypergeometric_reflect regularizedGaussHGFun_symm a b c)
      (1 - z)] at h
  exact TauCeti.hypergeometricEquation_comp_one_sub_iff
    (u := fun w => w ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) w).mpr h

/-- **The Wronskian of the regularized pair at `1`** (DLMF 15.10.5 in regularized form): where
`1 − z` lies in the slit unit disk, for all complex `a`, `b`, `c`,
`𝒲{𝐅(a, b; a + b − c + 1; 1 − z), (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)}`
`= (sin π(a + b − c) / π) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_regularizedGaussHGFun_one_sub (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane)
    (hz₁ : ‖1 - z‖ < 1) :
    regularizedGaussHGFun a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => regularizedGaussHGFun a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      sin (π * (a + b - c)) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  exact wronskian_hypergeometric_reflect regularizedGaussHGFun_symm a b c z
    (wronskian_regularizedGaussHGFun_cpow_mul a b (a + b - c + 1) hz hz₁)

/-- The Wronskian of the regularized pair at `1` does not vanish at a point `z` with `1 − z` in the
slit unit disk exactly when `c − a − b ∉ ℤ`. -/
theorem wronskian_regularizedGaussHGFun_one_sub_ne_zero_iff (a b : ℂ) {c z : ℂ}
    (hz : 1 - z ∈ slitPlane) (hz₁ : ‖1 - z‖ < 1) :
    regularizedGaussHGFun a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => regularizedGaussHGFun a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) ≠
        0 ↔
      ∀ n : ℤ, c - a - b ≠ n := by
  have hz₀ : z ≠ 0 := by
    rintro rfl
    simp at hz₁
  rw [wronskian_regularizedGaussHGFun_one_sub a b c hz hz₁]
  rw [mul_ne_zero_iff_right (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz))),
    mul_ne_zero_iff_right (cpow_ne_zero_iff.2 (.inl hz₀)),
    sin_pi_mul_div_pi_ne_zero_iff]
  exact ⟨fun h n hn => h (-n) (by push_cast; linear_combination -hn),
    fun h n hn => h (-n) (by push_cast; linear_combination -hn)⟩

/-- **The Wronskian of the pair at `1`** (DLMF 15.10.5): if neither `a + b − c + 1` nor
`c − a − b + 1` is a nonpositive integer, then where `1 − z` lies in the slit unit disk
`𝒲{F(a, b; a + b − c + 1; 1 − z), (1 − z)^{c−a−b} F(c − a, c − b; c − a − b + 1; 1 − z)}`
`= (a + b − c) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_ordinaryHypergeometric_one_sub {a b c z : ℂ}
    (hc : ∀ k : ℕ, a + b - c + 1 ≠ -k) (hc₂ : ∀ k : ℕ, c - a - b + 1 ≠ -k)
    (hz : 1 - z ∈ slitPlane) (hz₁ : ‖1 - z‖ < 1) :
    ordinaryHypergeometric a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => ordinaryHypergeometric a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) * ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      (a + b - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hΓ := Gamma_ne_zero hc
  have hΓ₂ := Gamma_ne_zero hc₂
  have hF : (fun w => ordinaryHypergeometric a b (a + b - c + 1) (1 - w)) =
      fun w => Gamma (a + b - c + 1) * regularizedGaussHGFun a b (a + b - c + 1) (1 - w) :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hc]; field_simp
  have hG : (fun w => (1 - w) ^ (c - a - b) *
      ordinaryHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) =
      fun w => Gamma (c - a - b + 1) * ((1 - w) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - w)) :=
    funext fun w => by rw [← ordinaryHypergeometric_div_Gamma_eq hc₂]; field_simp
  have hFz := congrFun hF z
  have hGz := congrFun hG z
  have hW := wronskian_regularizedGaussHGFun_one_sub a b c hz hz₁
  have hΓΓ := Gamma_mul_Gamma_mul_sin_pi_mul_div_pi (s := a + b - c) hc
    (by simpa only [neg_sub, sub_sub] using hc₂)
  rw [neg_sub, ← sub_sub] at hΓΓ
  rw [hF, hG, deriv_const_mul_field', deriv_const_mul_field']
  rw [hFz, hGz]
  linear_combination Gamma (a + b - c + 1) * Gamma (c - a - b + 1) * hW +
    z ^ (-c) * (1 - z) ^ (c - a - b - 1) * hΓΓ

/-- **The regularized pair at `1` spans the solutions** for `c − a − b ∉ ℤ`: on a preconnected open
set `U` of points `z` with `1 − z` in the slit unit disk, every holomorphic solution `w` of the
hypergeometric equation (DLMF 15.10.1) is
`A 𝐅(a, b; a + b − c + 1; 1 − z) + B (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)` with
constants `A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHGFun_one_sub_of_hypergeometricEquation
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ {z | 1 - z ∈ slitPlane ∧ ‖1 - z‖ < 1}) (hc : ∀ n : ℤ, c - a - b ≠ n)
    (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) +
      B * ((1 - z) ^ (c - a - b) *
        regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  refine hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    (fun z hz => ((analyticAt_regularizedGaussHGFun a b (a + b - c + 1) (hUs hz).2).comp
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => 1 - w) z)).differentiableAt.differentiableWithinAt)
    ((differentiableOn_one_sub_cpow_mul_regularizedGaussHGFun_one_sub a b c).mono hUs) hw
    (fun z hz => ?_) (fun z hz => ?_) hw' hz₀
    ((wronskian_regularizedGaussHGFun_one_sub_ne_zero_iff a b (hUs hz₀).1 (hUs hz₀).2).mpr hc)
  · have h := regularizedGaussHGFun_one_sub_ode a b c (hUs hz).2
    rwa [Function.iterate_succ_apply, Function.iterate_one] at h
  · have h := one_sub_cpow_mul_regularizedGaussHGFun_one_sub_ode a b c (hUs hz).1 (hUs hz).2
    rwa [Function.iterate_succ_apply, Function.iterate_one] at h

end Complex
