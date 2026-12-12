/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Power transformations of Bessel's equation

A power change of variable followed by multiplication by a principal power sends a solution of
Bessel's equation to another explicit second-order equation. These formulas include the square-root
rescaling that removes the first derivative, giving the equation used in Sturm comparison for
the positive zeros of cylinder functions.

## References

* NIST Digital Library of Mathematical Functions, equations 10.13.1–10.13.5,
  <https://dlmf.nist.gov/10.13>.
-/

public section

open Filter
open scoped Topology

namespace Complex

/-- For `w(z) = z^r f(λ z^q)`, the power transformation of Bessel's equation (DLMF 10.13.5).
The equation for `f` is required only at the image of the differentiation point. -/
theorem cpow_mul_comp_cpow_bessel_ode {f : ℂ → ℂ} {ν k r q z : ℂ}
    (hz : z ∈ slitPlane) (hf : ContDiffAt ℂ 2 f (k * z ^ q))
    (heq : (k * z ^ q) ^ 2 * iteratedDeriv 2 f (k * z ^ q) +
      (k * z ^ q) * deriv f (k * z ^ q) + ((k * z ^ q) ^ 2 - ν ^ 2) * f (k * z ^ q) = 0) :
    let w := fun t : ℂ ↦ t ^ r * f (k * t ^ q)
    z ^ 2 * iteratedDeriv 2 w z + (1 - 2 * r) * z * deriv w z +
      (k ^ 2 * q ^ 2 * z ^ (2 * q) + r ^ 2 - ν ^ 2 * q ^ 2) * w z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have hz₂ : z ^ (2 : ℂ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using cpow_natCast z 2
  have hpow (a : ℂ) : ContDiffAt ℂ 2 (fun t : ℂ ↦ t ^ a) z :=
    (analyticAt_id.cpow (analyticAt_const (v := a)) hz).contDiffAt
  have hpow₁ (a : ℂ) : deriv (fun t : ℂ ↦ t ^ a) z = a * z ^ a / z := by
    rw [deriv_cpow_const hz, cpow_sub _ _ hz₀, cpow_one, mul_div_assoc]
  have hpow₂ (a : ℂ) :
      iteratedDeriv 2 (fun t : ℂ ↦ t ^ a) z = a * (a - 1) * z ^ a / z ^ 2 := by
    have hnear : deriv (fun t : ℂ ↦ t ^ a) =ᶠ[𝓝 z] fun t ↦ a * t ^ (a - 1) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht using deriv_cpow_const ht
    have hd := (hasStrictDerivAt_cpow_const (c := a - 1) hz).hasDerivAt.const_mul a
    rw [iteratedDeriv_succ, iteratedDeriv_one, hnear.deriv_eq, hd.deriv,
      sub_sub, one_add_one_eq_two, cpow_sub _ _ hz₀, hz₂]
    ring
  let g := fun t : ℂ ↦ k * t ^ q
  have hg : ContDiffAt ℂ 2 g z := contDiffAt_const.mul (hpow q)
  have hg₁ : deriv g z = k * q * z ^ q / z := by
    dsimp only [g]
    rw [deriv_const_mul _ ((hpow q).differentiableAt (by norm_num)), hpow₁]
    ring
  have hg₂ : iteratedDeriv 2 g z = k * q * (q - 1) * z ^ q / z ^ 2 := by
    dsimp only [g]
    rw [iteratedDeriv_const_mul_field, hpow₂]
    ring
  have hdg := hg.differentiableAt (by norm_num)
  have hdf := hf.differentiableAt (by norm_num)
  have hcomp := hf.comp z hg
  have hcomp₁ := deriv_comp z hdf hdg
  have hcomp₂ := iteratedDeriv_comp_two (f := g) (x := z) hf hg
  have hw₁ := deriv_fun_mul ((hpow r).differentiableAt (by norm_num))
    (hcomp.differentiableAt (by norm_num))
  have hw₂ : iteratedDeriv 2 (fun t : ℂ ↦ t ^ r * f (g t)) z =
      z ^ r * iteratedDeriv 2 (f ∘ g) z +
        2 * deriv (fun t : ℂ ↦ t ^ r) z * deriv (f ∘ g) z +
        iteratedDeriv 2 (fun t : ℂ ↦ t ^ r) z * f (g z) := by
    simpa [Finset.sum_range_succ, iteratedDeriv_one] using iteratedDeriv_fun_mul (hpow r) hcomp
  rw [hcomp₁, hpow₁, hg₁] at hw₁
  rw [hcomp₂, hcomp₁, hpow₁, hpow₂, hg₁, hg₂] at hw₂
  dsimp only [Function.comp_apply, g] at hw₁ hw₂
  dsimp only
  rw [hw₁, hw₂, two_mul q, cpow_add _ _ hz₀]
  linear_combination (norm := (field_simp; ring)) z ^ r * q ^ 2 * heq

/-- The substitution `w(z) = z^(1/2) f(λz)` removes the first derivative from Bessel's
equation (DLMF 10.13.1). -/
theorem cpow_half_mul_comp_mul_bessel_ode {f : ℂ → ℂ} {ν k z : ℂ}
    (hz : z ∈ slitPlane) (hf : ContDiffAt ℂ 2 f (k * z))
    (heq : (k * z) ^ 2 * iteratedDeriv 2 f (k * z) + (k * z) * deriv f (k * z) +
      ((k * z) ^ 2 - ν ^ 2) * f (k * z) = 0) :
    let w := fun t : ℂ ↦ t ^ (1 / 2 : ℂ) * f (k * t)
    iteratedDeriv 2 w z + (k ^ 2 - (ν ^ 2 - 1 / 4) / z ^ 2) * w z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have h := cpow_mul_comp_cpow_bessel_ode (ν := ν) (k := k) (r := 1 / 2) (q := 1)
    hz (by simpa only [cpow_one] using hf) (by simpa only [cpow_one] using heq)
  dsimp only at h ⊢
  have hz₂ : z ^ (2 : ℂ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using cpow_natCast z 2
  simp only [cpow_one, mul_one, one_pow, hz₂] at h
  linear_combination (norm := (field_simp; ring)) h / z ^ 2

/-- The substitution `w(z) = z^(1/2) f(λ z^(1/2))` gives the inverse-linear and inverse-square
potential of DLMF 10.13.2. -/
theorem cpow_half_mul_comp_cpow_half_bessel_ode {f : ℂ → ℂ} {ν k z : ℂ}
    (hz : z ∈ slitPlane) (hf : ContDiffAt ℂ 2 f (k * z ^ (1 / 2 : ℂ)))
    (heq : (k * z ^ (1 / 2 : ℂ)) ^ 2 * iteratedDeriv 2 f (k * z ^ (1 / 2 : ℂ)) +
      (k * z ^ (1 / 2 : ℂ)) * deriv f (k * z ^ (1 / 2 : ℂ)) +
      ((k * z ^ (1 / 2 : ℂ)) ^ 2 - ν ^ 2) * f (k * z ^ (1 / 2 : ℂ)) = 0) :
    let w := fun t : ℂ ↦ t ^ (1 / 2 : ℂ) * f (k * t ^ (1 / 2 : ℂ))
    iteratedDeriv 2 w z + (k ^ 2 / (4 * z) - (ν ^ 2 - 1) / (4 * z ^ 2)) * w z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have h := cpow_mul_comp_cpow_bessel_ode (r := 1 / 2) hz hf heq
  dsimp only at h ⊢
  have hq : (2 : ℂ) * (1 / 2) = 1 := by norm_num
  rw [hq, cpow_one] at h
  generalize (fun t : ℂ ↦ t ^ (1 / 2 : ℂ) * f (k * t ^ (1 / 2 : ℂ))) = w at h ⊢
  linear_combination (norm := (field_simp; ring)) h / z ^ 2

/-- At order `1/p`, the substitution `w(z) = z^(1/2) f((2λ/p) z^(p/2))` gives
`w″ + λ² z^(p-2) w = 0` (DLMF 10.13.3). -/
theorem cpow_half_mul_comp_cpow_bessel_ode {f : ℂ → ℂ} {k p z : ℂ}
    (hz : z ∈ slitPlane) (hp : p ≠ 0) (hf : ContDiffAt ℂ 2 f (2 * k / p * z ^ (p / 2)))
    (heq : let y := 2 * k / p * z ^ (p / 2)
      y ^ 2 * iteratedDeriv 2 f y + y * deriv f y + (y ^ 2 - (1 / p) ^ 2) * f y = 0) :
    let w := fun t : ℂ ↦ t ^ (1 / 2 : ℂ) * f (2 * k / p * t ^ (p / 2))
    iteratedDeriv 2 w z + k ^ 2 * z ^ (p - 2) * w z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have h := cpow_mul_comp_cpow_bessel_ode (r := 1 / 2) hz hf heq
  dsimp only at h ⊢
  have hq : 2 * (p / 2) = p := by ring
  rw [hq] at h
  have hz₂ : z ^ (2 : ℂ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using cpow_natCast z 2
  rw [cpow_sub _ _ hz₀, hz₂]
  linear_combination (norm := (field_simp; ring)) h / z ^ 2

/-- Multiplication by `z^r`, where `r = ν` or `r = -ν`, after a linear argument change gives
the two sign choices of DLMF 10.13.4. -/
theorem cpow_mul_comp_mul_bessel_ode {f : ℂ → ℂ} {ν k r z : ℂ}
    (hz : z ∈ slitPlane) (hr : r ^ 2 = ν ^ 2) (hf : ContDiffAt ℂ 2 f (k * z))
    (heq : (k * z) ^ 2 * iteratedDeriv 2 f (k * z) + (k * z) * deriv f (k * z) +
      ((k * z) ^ 2 - ν ^ 2) * f (k * z) = 0) :
    let w := fun t : ℂ ↦ t ^ r * f (k * t)
    iteratedDeriv 2 w z + (1 - 2 * r) / z * deriv w z + k ^ 2 * w z = 0 := by
  have hz₀ := slitPlane_ne_zero hz
  have h := cpow_mul_comp_cpow_bessel_ode (ν := ν) (k := k) (r := r) (q := 1)
    hz (by simpa only [cpow_one] using hf) (by simpa only [cpow_one] using heq)
  dsimp only at h ⊢
  simp only [cpow_one, mul_one, one_pow, hr, add_sub_cancel_right] at h
  have hz₂ : z ^ (2 : ℂ) = z ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using cpow_natCast z 2
  rw [hz₂] at h
  linear_combination (norm := (field_simp; ring)) h / z ^ 2

end Complex
