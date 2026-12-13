/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Wronskian

/-!
# Wronskians, symmetry and connection of Whittaker's functions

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
`𝒲{M_{κ,±μ}, W_{κ,μ}} = −Γ(1 ± 2μ)/Γ(½ ± μ − κ)` for every `μ` (at a pole of `Γ(1 ± 2μ)` both
sides are `0`).

Kummer's second transformation `U(a, b, z) = z^{1−b} U(a − b + 1, 2 − b, z)` (DLMF 13.2.40) gives
the symmetry `W_{κ,−μ} = W_{κ,μ}` (DLMF 13.14.31) for every `μ`, and the bracket formula for `U`
(DLMF 13.2.42) gives the connection formula DLMF 13.14.33,
`W_{κ,μ} = Γ(−2μ)/Γ(½ − μ − κ) M_{κ,μ} + Γ(2μ)/Γ(½ + μ − κ) M_{κ,−μ}` for `2μ ∉ ℤ`.

## Main results

* `Complex.wronskian_regularizedWhittakerM_neg`,
  `Complex.wronskian_regularizedWhittakerM_whittakerW`,
  `Complex.wronskian_regularizedWhittakerM_neg_whittakerW`: the regularized Wronskians.
* `Complex.wronskian_whittakerM_neg` (DLMF 13.14.25), `Complex.wronskian_whittakerM_whittakerW`
  (DLMF 13.14.26), `Complex.wronskian_whittakerM_neg_whittakerW` (DLMF 13.14.28).
* `Complex.whittakerW_neg`: `W_{κ,−μ} = W_{κ,μ}` (DLMF 13.14.31).
* `Complex.whittakerW_eq_whittakerM_add`: the connection formula DLMF 13.14.33.

## References

* NIST *Digital Library of Mathematical Functions*, §13.14(v) and §13.14(vi),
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

/-- Near a point of the slit plane, `𝐌_{κ,−μ}` is the prefactor of `𝐌_{κ,μ}` times the shifted
Kummer solution `w^{1−b} 𝐌(a − b + 1, 2 − b, w)`, with `a = ½ + μ − κ` and `b = 1 + 2μ`. -/
private theorem regularizedWhittakerM_neg_eventuallyEq (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ (-μ) =ᶠ[𝓝 z] fun w => exp (-(w / 2)) * w ^ (1 / 2 + μ) *
      (w ^ (1 - (1 + 2 * μ)) *
        regularizedHGFun {1 / 2 + μ - κ - (1 + 2 * μ) + 1} {2 - (1 + 2 * μ)} w) := by
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
  have hp : w ^ (1 / 2 + -μ) = w ^ (1 / 2 + μ) * w ^ (1 - (1 + 2 * μ)) := by
    rw [← cpow_add _ _ (slitPlane_ne_zero hw)]
    ring_nf
  rw [regularizedWhittakerM_def, neg_div, hp,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 + -μ - κ by ring,
    show (2 : ℂ) - (1 + 2 * μ) = 1 + 2 * -μ by ring]
  ring

/-- The square of the Whittaker prefactor cancels `z^{−(1+2μ)} e^z`. -/
private theorem whittaker_prefactor_sq_mul {μ z : ℂ} (hz : z ≠ 0) :
    (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * (exp z * z ^ (-(1 + 2 * μ))) = 1 := by
  rw [mul_pow, sq, sq, ← exp_add, ← cpow_add _ _ hz, mul_mul_mul_comm, ← exp_add,
    ← cpow_add _ _ hz, show -(z / 2) + -(z / 2) + z = 0 by ring,
    show 1 / 2 + μ + (1 / 2 + μ) + -(1 + 2 * μ) = 0 by ring, exp_zero, cpow_zero, one_mul]

/-- **The Wronskian of `𝐌_{κ,μ}` and `𝐌_{κ,−μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,μ} 𝐌_{κ,−μ}′ − 𝐌_{κ,μ}′ 𝐌_{κ,−μ} = −sin(2πμ)/π`. -/
theorem wronskian_regularizedWhittakerM_neg (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (regularizedWhittakerM κ (-μ)) z -
        deriv (regularizedWhittakerM κ μ) z * regularizedWhittakerM κ (-μ) z =
      -sin (2 * π * μ) / π := by
  have hE := (regularizedWhittakerM_neg_eventuallyEq κ μ hz)
  have hu : HasDerivAt (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ})
      (deriv (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z) z :=
    (differentiable_regularizedHGFun_of_card_le (by simp) z).hasDerivAt
  have hv := ((differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have hW := wronskian_regularizedHGFun_singleton_cpow_mul (1 / 2 + μ - κ) (1 + 2 * μ) hz
  have hs : sin (π * (1 + 2 * μ)) = -sin (2 * π * μ) := by
    rw [show (π : ℂ) * (1 + 2 * μ) = 2 * π * μ + π by ring, sin_add_pi]
  have hP := whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)
  rw [hE.deriv_eq, hE.eq_of_nhds, regularizedWhittakerM_eq_fun,
    (hasDerivAt_exp_mul_cpow_mul hu hz).deriv, (hasDerivAt_exp_mul_cpow_mul hv hz).deriv]
  rw [hs] at hW
  linear_combination (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * hW -
    sin (2 * π * μ) / π * hP

/-- **The Wronskian of `𝐌_{κ,μ}` and `W_{κ,μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,μ} W_{κ,μ}′ − 𝐌_{κ,μ}′ W_{κ,μ} = −1/Γ(½ + μ − κ)`. -/
theorem wronskian_regularizedWhittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ μ z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ μ) z * whittakerW κ μ z =
      -(Gamma (1 / 2 + μ - κ))⁻¹ := by
  have hu : HasDerivAt (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ})
      (deriv (regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ}) z) z :=
    (differentiable_regularizedHGFun_of_card_le (by simp) z).hasDerivAt
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt.hasDerivAt
  have hW := wronskian_regularizedHGFun_singleton_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) hz
  have hP := whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)
  rw [regularizedWhittakerM_eq_fun, whittakerW_eq_fun, (hasDerivAt_exp_mul_cpow_mul hu hz).deriv,
    (hasDerivAt_exp_mul_cpow_mul hU hz).deriv]
  linear_combination (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * hW -
    (Gamma (1 / 2 + μ - κ))⁻¹ * hP

/-- **The Wronskian of `𝐌_{κ,−μ}` and `W_{κ,μ}`**: on the slit plane, for all complex `κ` and
`μ`, `𝐌_{κ,−μ} W_{κ,μ}′ − 𝐌_{κ,−μ}′ W_{κ,μ} = −1/Γ(½ − μ − κ)`. -/
theorem wronskian_regularizedWhittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedWhittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (regularizedWhittakerM κ (-μ)) z * whittakerW κ μ z =
      -(Gamma (1 / 2 - μ - κ))⁻¹ := by
  have hE := (regularizedWhittakerM_neg_eventuallyEq κ μ hz)
  have hv := ((differentiableOn_cpow_mul_regularizedHGFun_singleton (1 / 2 + μ - κ)
    (1 + 2 * μ)).differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have hU := (analyticOnNhd_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z hz).differentiableAt.hasDerivAt
  have hW := wronskian_cpow_mul_regularizedHGFun_singleton_kummerU (1 / 2 + μ - κ) (1 + 2 * μ) hz
  have hP := whittaker_prefactor_sq_mul (μ := μ) (slitPlane_ne_zero hz)
  rw [hE.deriv_eq, hE.eq_of_nhds, whittakerW_eq_fun, (hasDerivAt_exp_mul_cpow_mul hv hz).deriv,
    (hasDerivAt_exp_mul_cpow_mul hU hz).deriv,
    ← show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  linear_combination (exp (-(z / 2)) * z ^ (1 / 2 + μ)) ^ 2 * hW -
    (Gamma (1 / 2 + μ - κ - (1 + 2 * μ) + 1))⁻¹ * hP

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
  have hΓ : Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) * sin (2 * π * μ) = π * (2 * μ) := by
    obtain h0 | h0 := eq_or_ne (2 * μ) 0
    · rw [show (2 : ℂ) * π * μ = π * (2 * μ) by ring, h0, mul_zero, sin_zero, mul_zero]
    have hc : ∀ n : ℤ, 2 * μ ≠ n := fun n hn => by
      obtain rfl | hn0 := eq_or_ne n 0
      · exact h0 (by simpa using hn)
      · exact hμ n hn0 hn
    have hsin : sin (π * (2 * μ)) ≠ 0 :=
      sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr fun ⟨n, hn⟩ => hc n hn.symm)
    rw [show (1 : ℂ) + 2 * μ = 2 * μ + 1 by ring, Gamma_add_one _ h0,
      show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring, show (2 : ℂ) * π * μ = π * (2 * μ) by ring,
      mul_assoc (2 * μ), Gamma_mul_Gamma_one_sub, mul_assoc, div_mul_cancel₀ _ hsin]
    ring
  rw [whittakerM_eq_fun, whittakerM_eq_fun, deriv_const_mul_field', deriv_const_mul_field']
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΓ' : Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) * (sin (2 * π * μ) / π) = 2 * μ := by
    rw [← mul_div_assoc, hΓ]
    field_simp
  linear_combination Gamma (1 + 2 * μ) * Gamma (1 + 2 * -μ) *
    wronskian_regularizedWhittakerM_neg κ μ hz - hΓ'

/-- **The Wronskian of `M_{κ,μ}` and `W_{κ,μ}`** (DLMF 13.14.26): on the slit plane, for all
complex `κ` and `μ`, `M_{κ,μ} W_{κ,μ}′ − M_{κ,μ}′ W_{κ,μ} = −Γ(1 + 2μ)/Γ(½ + μ − κ)`. At a pole of
`Γ(1 + 2μ)` both sides are `0`. -/
theorem wronskian_whittakerM_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ μ z * deriv (whittakerW κ μ) z - deriv (whittakerM κ μ) z * whittakerW κ μ z =
      -Gamma (1 + 2 * μ) / Gamma (1 / 2 + μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field']
  linear_combination Gamma (1 + 2 * μ) * wronskian_regularizedWhittakerM_whittakerW κ μ hz

/-- **The Wronskian of `M_{κ,−μ}` and `W_{κ,μ}`** (DLMF 13.14.28): on the slit plane, for all
complex `κ` and `μ`, `M_{κ,−μ} W_{κ,μ}′ − M_{κ,−μ}′ W_{κ,μ} = −Γ(1 − 2μ)/Γ(½ − μ − κ)`. At a pole
of `Γ(1 − 2μ)` both sides are `0`. -/
theorem wronskian_whittakerM_neg_whittakerW (κ μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    whittakerM κ (-μ) z * deriv (whittakerW κ μ) z -
        deriv (whittakerM κ (-μ)) z * whittakerW κ μ z =
      -Gamma (1 - 2 * μ) / Gamma (1 / 2 - μ - κ) := by
  rw [whittakerM_eq_fun, deriv_const_mul_field', show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring]
  linear_combination Gamma (1 - 2 * μ) * wronskian_regularizedWhittakerM_neg_whittakerW κ μ hz

/-- **The symmetry of Whittaker's `W` in `μ`** (DLMF 13.14.31): `W_{κ,−μ}(z) = W_{κ,μ}(z)` for all
complex `κ`, `μ` and every `z ≠ 0`; it is Kummer's second transformation (DLMF 13.2.40). -/
theorem whittakerW_neg (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) : whittakerW κ (-μ) z = whittakerW κ μ z := by
  have hp : z ^ (1 / 2 + -μ) * z ^ (1 - (1 + 2 * -μ)) = z ^ (1 / 2 + μ) := by
    rw [← cpow_add _ _ hz]
    ring_nf
  rw [whittakerW_def, whittakerW_def, kummerU_eq_cpow_mul_kummerU _ _ hz,
    show 1 / 2 + -μ - κ - (1 + 2 * -μ) + 1 = 1 / 2 + μ - κ by ring,
    show (2 : ℂ) - (1 + 2 * -μ) = 1 + 2 * μ by ring]
  linear_combination cexp (-z / 2) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z * hp

/-- **The connection formula** DLMF 13.14.33: for `2μ ∉ ℤ` and every `z`,
`W_{κ,μ}(z) = Γ(−2μ)/Γ(½ − μ − κ) M_{κ,μ}(z) + Γ(2μ)/Γ(½ + μ − κ) M_{κ,−μ}(z)`; it is the bracket
formula for Tricomi's `U` (DLMF 13.2.42). At `z = 0` all three functions vanish. -/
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
  have hZ : z ^ (1 / 2 - μ) = z ^ (1 / 2 + μ) * z ^ (1 - (1 + 2 * μ)) := by
    rw [← cpow_add _ _ hz]
    ring_nf
  have hs : sin (π * (1 + 2 * μ)) = -sin (π * (2 * μ)) := by
    rw [show (π : ℂ) * (1 + 2 * μ) = π * (2 * μ) + π by ring, sin_add_pi]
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
    show (1 : ℂ) + 2 * -μ = 1 - 2 * μ by ring, show (1 / 2 : ℂ) + -μ = 1 / 2 - μ by ring, hZ,
    neg_div]
  linear_combination
    (-(Gamma (1 / 2 - μ - κ))⁻¹ * exp (-(z / 2)) * z ^ (1 / 2 + μ) *
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z) * h₁ +
    (-(Gamma (1 / 2 + μ - κ))⁻¹ * exp (-(z / 2)) * z ^ (1 / 2 + μ) * z ^ (1 - (1 + 2 * μ)) *
      regularizedHGFun {1 / 2 - μ - κ} {1 - 2 * μ} z) * h₂

end Complex
