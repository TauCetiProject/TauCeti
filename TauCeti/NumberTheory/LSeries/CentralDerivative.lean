/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import TauCeti.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean

/-!
# The derivative of a completed L-function at a zero

Let `L : ℂ → ℂ` be any function and `N` a complex number. The completion
`λ(s) = N^(s/2) Γ_ℂ(s) L(s)` uses Mathlib's archimedean factor
`Complex.Gammaℂ s = 2 (2π)^(-s) Γ(s)`. At a zero `s₀` of `L` where `L` is differentiable and
`Γ_ℂ(s₀) ≠ 0`, the product rule gives `λ'(s₀) = N^(s₀/2) Γ_ℂ(s₀) L'(s₀)`: the derivative of the
completion factor is multiplied by `L(s₀) = 0`, so only continuity of that factor is used.

A weight-two motivic L-function has its centre at `s = 1`. There `Γ_ℂ(1) = 1/π`, so for a real
`N ≥ 0` a central zero gives `λ'(1) = √N L'(1) / π`. A unitary L-function has its centre at
`s = 1/2` and is moved to the motivic variable by `L_mot(s) = L_unit(s - 1/2)`, which does not
change derivatives; hence `λ'(1) = √N L_unit'(1/2) / π` for the completion of the shifted
function.

The factor `2` in `Γ_ℂ` is a convention: a completion built from `(2π)^(-s) Γ(s) = Γ_ℂ(s)/2`
instead has half these derivatives.

## Main results

* `TauCeti.hasDerivAt_cpow_mul_Gammaℂ_mul_of_eq_zero` and
  `TauCeti.deriv_cpow_mul_Gammaℂ_mul_of_eq_zero`: the derivative of the completion at a zero
  `s₀` of `L` with `Γ_ℂ(s₀) ≠ 0` (the `deriv` form needs no differentiability of `L`).
* `TauCeti.hasDerivAt_cpow_mul_Gammaℂ_mul_at_one_of_eq_zero` and
  `TauCeti.deriv_cpow_mul_Gammaℂ_mul_at_one_of_eq_zero`: at a zero of `L` at `s = 1`, the
  completion has derivative `√N L'(1) / π`.
* `TauCeti.hasDerivAt_cpow_mul_Gammaℂ_mul_comp_sub_half_at_one_of_eq_zero`: the same constant for
  the completion of the motivic shift `s ↦ L(s - 1/2)` of a function vanishing at `1/2`.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number Theory
  8 (2014), §1.2.
-/

public section

open Complex Filter Topology

namespace TauCeti

variable {L : ℂ → ℂ} {L' : ℂ}

/-- **The derivative of a completed L-function at a zero.** If `L` has derivative `L'` at a zero
`s₀` where `Γ_ℂ(s₀) ≠ 0`, then `λ(s) = N^(s/2) Γ_ℂ(s) L(s)` has derivative
`N^(s₀/2) Γ_ℂ(s₀) L'` at `s₀`, for every complex `N`. -/
theorem hasDerivAt_cpow_mul_Gammaℂ_mul_of_eq_zero {N s₀ : ℂ} (hΓ : Gammaℂ s₀ ≠ 0)
    (hL : HasDerivAt L L' s₀) (hL0 : L s₀ = 0) :
    HasDerivAt (fun s ↦ N ^ (s / 2) * Gammaℂ s * L s) (N ^ (s₀ / 2) * Gammaℂ s₀ * L') s₀ := by
  -- `Γ_ℂ 0 = 0`, so `s₀ ≠ 0` and `s ↦ N ^ (s / 2)` is continuous at `s₀` even when `N = 0`.
  have hs₀ : s₀ / 2 ≠ 0 := div_ne_zero (fun h ↦ hΓ (by simp [h, Gammaℂ_def])) two_ne_zero
  have hcpow : ContinuousAt (fun s : ℂ ↦ N ^ (s / 2)) s₀ :=
    ContinuousAt.comp (f := fun s : ℂ ↦ s / 2) (continuousAt_const_cpow' hs₀)
      (continuousAt_id.div_const 2)
  have h := hL.smul_of_eq_zero (hcpow.mul (Complex.continuousAt_Gammaℂ hΓ)) hL0
  simp only [smul_eq_mul, Pi.mul_apply] at h
  convert h using 1
  · funext s
    ring
  · ring

/-- **The completed L-function at a central zero `s = 1`.** For a real `N ≥ 0` and a function `L`
with derivative `L'` at a zero `s = 1`, the completion `λ(s) = N^(s/2) Γ_ℂ(s) L(s)` has
derivative `√N L' / π` at `1`. -/
theorem hasDerivAt_cpow_mul_Gammaℂ_mul_at_one_of_eq_zero {N : ℝ} (hN : 0 ≤ N)
    (hL : HasDerivAt L L' 1) (hL1 : L 1 = 0) :
    HasDerivAt (fun s ↦ (N : ℂ) ^ (s / 2) * Gammaℂ s * L s) (Real.sqrt N * L' / Real.pi) 1 := by
  have hΓ : Gammaℂ 1 ≠ 0 := by simp [Gammaℂ_one, Real.pi_ne_zero]
  convert hasDerivAt_cpow_mul_Gammaℂ_mul_of_eq_zero (N := N) hΓ hL hL1 using 1
  rw [← Complex.ofReal_sqrt_eq_cpow hN, Gammaℂ_one]
  ring

/-- **The derivative of a completed L-function at a zero**, as a value of `deriv`: at a zero
`s₀` of `L` with `Γ_ℂ(s₀) ≠ 0`, `λ'(s₀) = N^(s₀/2) Γ_ℂ(s₀) L'(s₀)` for every complex `N`. No
differentiability of `L` is needed: if `L` is not differentiable at `s₀`, neither is `λ` (for
`N ≠ 0`), and both sides are `0`. -/
theorem deriv_cpow_mul_Gammaℂ_mul_of_eq_zero {N s₀ : ℂ} (hΓ : Gammaℂ s₀ ≠ 0) (hL0 : L s₀ = 0) :
    deriv (fun s ↦ N ^ (s / 2) * Gammaℂ s * L s) s₀ = N ^ (s₀ / 2) * Gammaℂ s₀ * deriv L s₀ := by
  by_cases hL : DifferentiableAt ℂ L s₀
  · exact (hasDerivAt_cpow_mul_Gammaℂ_mul_of_eq_zero hΓ hL.hasDerivAt hL0).deriv
  rw [deriv_zero_of_not_differentiableAt hL, mul_zero]
  -- `Γ_ℂ 0 = 0`, so `s₀ ≠ 0`.
  have hs₀ : s₀ ≠ 0 := fun h ↦ hΓ (by simp [h, Gammaℂ_def])
  by_cases hN0 : N = 0
  · -- For `N = 0` the completion vanishes near `s₀`.
    subst hN0
    have h0 : (fun s : ℂ ↦ (0 : ℂ) ^ (s / 2) * Gammaℂ s * L s) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
      filter_upwards [eventually_ne_nhds hs₀] with s hs
      simp [zero_cpow (div_ne_zero hs two_ne_zero)]
    rw [h0.deriv_eq, deriv_const]
  -- For `N ≠ 0` the completion factor is differentiable and nonzero at `s₀`, so dividing it out
  -- would make `L` differentiable at `s₀`.
  refine deriv_zero_of_not_differentiableAt fun h ↦ hL ?_
  have hg : DifferentiableAt ℂ (fun s : ℂ ↦ N ^ (s / 2) * Gammaℂ s) s₀ :=
    ((differentiableAt_id.div_const 2).const_cpow (.inl hN0)).mul
      (Complex.differentiableAt_Gammaℂ hΓ)
  refine (h.div hg (by simp [hN0, hΓ])).congr_of_eventuallyEq ?_
  filter_upwards [(Complex.continuousAt_Gammaℂ hΓ).eventually_ne hΓ] with s hs
  have hc : N ^ (s / 2) ≠ 0 := by simp [cpow_eq_zero_iff, hN0]
  simp only [Pi.div_apply]
  field_simp

/-- **The completed L-function at a central zero `s = 1`**, as a value of `deriv`: for a real
`N ≥ 0` and a zero `s = 1` of `L`, `λ'(1) = √N L'(1) / π`. No differentiability of `L` is
needed. -/
theorem deriv_cpow_mul_Gammaℂ_mul_at_one_of_eq_zero {N : ℝ} (hN : 0 ≤ N) (hL1 : L 1 = 0) :
    deriv (fun s ↦ (N : ℂ) ^ (s / 2) * Gammaℂ s * L s) 1 =
      Real.sqrt N * deriv L 1 / Real.pi := by
  rw [deriv_cpow_mul_Gammaℂ_mul_of_eq_zero (by simp [Gammaℂ_one, Real.pi_ne_zero]) hL1,
    ← Complex.ofReal_sqrt_eq_cpow hN, Gammaℂ_one]
  ring

/-- **From the unitary centre to the motivic centre.** If `L` has derivative `L'` at a zero
`s = 1/2`, then the completion of its motivic shift, `N^(s/2) Γ_ℂ(s) L(s - 1/2)`, has derivative
`√N L' / π` at `1`, for a real `N ≥ 0`. -/
theorem hasDerivAt_cpow_mul_Gammaℂ_mul_comp_sub_half_at_one_of_eq_zero {N : ℝ} (hN : 0 ≤ N)
    (hL : HasDerivAt L L' (1 / 2)) (hL0 : L (1 / 2) = 0) :
    HasDerivAt (fun s ↦ (N : ℂ) ^ (s / 2) * Gammaℂ s * L (s - 1 / 2))
      (Real.sqrt N * L' / Real.pi) 1 := by
  have hhalf : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  refine hasDerivAt_cpow_mul_Gammaℂ_mul_at_one_of_eq_zero (L := fun s ↦ L (s - 1 / 2)) hN ?_ ?_
  · exact HasDerivAt.comp_sub_const 1 (1 / 2) (by rwa [hhalf])
  · rwa [hhalf]

end TauCeti
