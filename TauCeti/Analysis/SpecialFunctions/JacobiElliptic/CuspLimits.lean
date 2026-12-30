/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Epsilon
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformation
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Limits
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product

/-!
# Limits of the Jacobian elliptic functions at the cusps

The modulus `k = θ₂²(0|τ)/θ₃²(0|τ)` tends to `0` as `im τ → ∞`. In this limit the Jacobian elliptic
functions `sn(u|τ)`, `cn(u|τ)`, `dn(u|τ)` tend to `sin u`, `cos u`, `1`, and the quarter period
`K(τ)` and the complete integral `E(τ)` tend to `π/2`. As `im (-1/τ) → ∞`, that is, as `τ`
approaches the cusp `0` inside horoballs, `k` tends to `1`, and `sn(u|τ)`, `cn(u|τ)`, `dn(u|τ)`
tend to `tanh u`, `1/cosh u`, `1/cosh u` for every `u` with `cosh u ≠ 0`; this follows from the
first limit by Jacobi's imaginary transformation. At a zero of `cosh u` the function `tanh` has a
pole.

The limits hold locally uniformly in `u`. This is expressed by letting `u` and `τ` vary together
along an arbitrary filter `l`; a constant function `u` gives the limit at a fixed argument.

## Main results

* `TauCeti.tendsto_jacobiGlaisherTau`: a quotient `pq` tends to the quotient of the limits of `θ_p`
  and `θ_q` if the latter is nonzero.
* `TauCeti.tendsto_nevilleTheta_s_comap_im_atTop`, `TauCeti.tendsto_nevilleTheta_c_comap_im_atTop`,
  `TauCeti.tendsto_nevilleTheta_d_comap_im_atTop`, `TauCeti.tendsto_nevilleTheta_n_comap_im_atTop`:
  the Neville thetas `θ_s`, `θ_c`, `θ_d`, `θ_n` tend to `sin`, `cos`, `1`, `1` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiSnTau_comap_im_atTop`, `TauCeti.tendsto_jacobiCnTau_comap_im_atTop`,
  `TauCeti.tendsto_jacobiDnTau_comap_im_atTop`: the limits of `sn`, `cn`, `dn` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiK_comap_im_atTop`, `TauCeti.tendsto_jacobiETau_comap_im_atTop`:
  `K(τ) → π/2` and `E(τ) → π/2` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiSnTau_of_neg_inv`, `TauCeti.tendsto_jacobiCnTau_of_neg_inv`,
  `TauCeti.tendsto_jacobiDnTau_of_neg_inv`: the limits of `sn`, `cn`, `dn` as `im (-1/τ) → ∞`.

## Attribution

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/JacobiElliptic/SpecialValues/ModulusLimits.lean` (`tendsto_jacobiLetterTheta_limit`,
`tendsto_jacobiSn_zero`, `tendsto_jacobiSn_one` and their companions), where the functions take a
real modulus in place of `τ`.

## References

* D. F. Lawden, *Elliptic Functions and Applications*, Springer, 1989, (2.1.14)–(2.1.20), p. 26,
  and (2.6.16)–(2.6.17), p. 39.
* NIST *Digital Library of Mathematical Functions*, Tables 22.5.3 and 22.5.4.
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

variable {α : Type*} {l : Filter α} {u τ : α → ℂ} {u₀ : ℂ}

/-- If the Neville thetas `θ_p` and `θ_q` tend to `a` and `b ≠ 0` along a filter, then the Glaisher
quotient `pq` tends to `a/b`. -/
theorem tendsto_jacobiGlaisherTau {p q : JacobiLetter} {a b : ℂ}
    (hp : Tendsto (fun x ↦ nevilleTheta p (τ x) (u x)) l (𝓝 a))
    (hq : Tendsto (fun x ↦ nevilleTheta q (τ x) (u x)) l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun x ↦ jacobiGlaisherTau p q (τ x) (u x)) l (𝓝 (a / b)) :=
  (hp.div hq hb).congr fun x ↦ by rw [Pi.div_apply, jacobiGlaisherTau_def]

/-! ### The Neville thetas as `im τ → ∞` -/

/-- The theta argument `ζ = u/θ₃²(0|τ)` tends to `u₀` as `im τ → ∞` and `u → u₀`. -/
private theorem tendsto_thetaArg (hu : Tendsto u l (𝓝 u₀)) (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ u x / jacobiThetaThree 0 (τ x) ^ 2) l (𝓝 u₀) := by
  simpa [Pi.div_def] using
    hu.div ((tendsto_jacobiThetaThree_zero_comap_im_atTop.comp hτ).pow 2) (by simp)

/-- `θ_s(u|τ) → sin u₀` as `im τ → ∞` and `u → u₀`. -/
theorem tendsto_nevilleTheta_s_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ nevilleTheta .s (τ x) (u x)) l (𝓝 (sin u₀)) := by
  have h3 := tendsto_jacobiThetaThree_zero_comap_im_atTop.comp hτ
  have h4 := tendsto_jacobiThetaFour_zero_comap_im_atTop.comp hτ
  have h1 := tendsto_jacobiThetaOne_div_jacobiThetaTwo_zero_comap_im_atTop
    (tendsto_thetaArg hu hτ) hτ
  have h := ((h3.pow 2).div (h3.mul h4) (by simp)).mul h1
  rw [one_pow, mul_one, div_one, one_mul] at h
  refine h.congr fun x ↦ ?_
  simp only [Pi.div_apply, Function.comp_apply]
  rw [nevilleTheta_s, deriv_jacobiThetaOne_zero, div_mul_div_comm]
  congr 1
  ring

/-- `θ_c(u|τ) → cos u₀` as `im τ → ∞` and `u → u₀`. -/
theorem tendsto_nevilleTheta_c_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ nevilleTheta .c (τ x) (u x)) l (𝓝 (cos u₀)) := by
  simp only [nevilleTheta_c]
  exact tendsto_jacobiThetaTwo_div_jacobiThetaTwo_zero_comap_im_atTop (tendsto_thetaArg hu hτ) hτ

/-- `θ_d(u|τ) → 1` as `im τ → ∞` and `u → u₀`. -/
theorem tendsto_nevilleTheta_d_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ nevilleTheta .d (τ x) (u x)) l (𝓝 1) := by
  simpa [nevilleTheta_d, Pi.div_def] using
    (tendsto_jacobiThetaThree_comap_im_atTop (tendsto_thetaArg hu hτ) hτ).div
      (tendsto_jacobiThetaThree_zero_comap_im_atTop.comp hτ) one_ne_zero

/-- `θ_n(u|τ) → 1` as `im τ → ∞` and `u → u₀`. -/
theorem tendsto_nevilleTheta_n_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ nevilleTheta .n (τ x) (u x)) l (𝓝 1) := by
  simpa [nevilleTheta_n, Pi.div_def] using
    (tendsto_jacobiThetaFour_comap_im_atTop (tendsto_thetaArg hu hτ) hτ).div
      (tendsto_jacobiThetaFour_zero_comap_im_atTop.comp hτ) one_ne_zero

/-! ### The Jacobian elliptic functions as `im τ → ∞` -/

/-- **The limit `k → 0` of `sn`** (DLMF Table 22.5.3): `sn(u|τ) → sin u₀` as `im τ → ∞` and
`u → u₀`. -/
theorem tendsto_jacobiSnTau_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiSnTau (τ x) (u x)) l (𝓝 (sin u₀)) := by
  simpa using tendsto_jacobiGlaisherTau (tendsto_nevilleTheta_s_comap_im_atTop hu hτ)
    (tendsto_nevilleTheta_n_comap_im_atTop hu hτ) one_ne_zero

/-- **The limit `k → 0` of `cn`** (DLMF Table 22.5.3): `cn(u|τ) → cos u₀` as `im τ → ∞` and
`u → u₀`. -/
theorem tendsto_jacobiCnTau_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiCnTau (τ x) (u x)) l (𝓝 (cos u₀)) := by
  simpa using tendsto_jacobiGlaisherTau (tendsto_nevilleTheta_c_comap_im_atTop hu hτ)
    (tendsto_nevilleTheta_n_comap_im_atTop hu hτ) one_ne_zero

/-- **The limit `k → 0` of `dn`** (DLMF Table 22.5.3): `dn(u|τ) → 1` as `im τ → ∞` and
`u → u₀`. -/
theorem tendsto_jacobiDnTau_comap_im_atTop (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto τ l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiDnTau (τ x) (u x)) l (𝓝 1) := by
  simpa using tendsto_jacobiGlaisherTau (tendsto_nevilleTheta_d_comap_im_atTop hu hτ)
    (tendsto_nevilleTheta_n_comap_im_atTop hu hτ) one_ne_zero

/-- The quarter period `K(τ)` tends to `π/2` as `im τ → ∞`. -/
theorem tendsto_jacobiK_comap_im_atTop : Tendsto jacobiK (comap im atTop) (𝓝 (π / 2)) := by
  rw [funext jacobiK_def]
  simpa using
    (tendsto_jacobiThetaThree_zero_comap_im_atTop.pow 2).const_mul (π / 2 : ℂ)

/-- The complete integral of the second kind `E(τ)` tends to `π/2` as `im τ → ∞`. -/
theorem tendsto_jacobiETau_comap_im_atTop : Tendsto jacobiETau (comap im atTop) (𝓝 (π / 2)) := by
  have h : Tendsto (fun τ ↦ deriv (jacobiZetaTau τ) 0) (comap im atTop) (𝓝 0) := by
    simpa [deriv_jacobiZetaTau_zero, Pi.div_def] using
      (tendsto_deriv_deriv_jacobiThetaFour_comap_im_atTop 0).div
        ((tendsto_jacobiThetaThree_zero_comap_im_atTop.pow 4).mul
          tendsto_jacobiThetaFour_zero_comap_im_atTop) (by simp)
  rw [funext jacobiETau_eq_jacobiK_mul]
  simpa using tendsto_jacobiK_comap_im_atTop.mul (h.const_sub 1)

/-! ### The Jacobian elliptic functions as `im (-1/τ) → ∞` -/

/-- `θ_c(-iu|-1/τ) → cosh u₀` as `im (-1/τ) → ∞` and `u → u₀`. -/
private theorem tendsto_nevilleTheta_c_neg_inv (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto (fun x ↦ -1 / τ x) l (comap im atTop)) :
    Tendsto (fun x ↦ nevilleTheta .c (-1 / τ x) (-I * u x)) l (𝓝 (cosh u₀)) := by
  have h := tendsto_nevilleTheta_c_comap_im_atTop (hu.const_mul (-I)) hτ
  rwa [neg_mul, cos_neg, mul_comm, cos_mul_I] at h

/-- Jacobi's imaginary transformation at the argument `-iu`, for `sn`, `cn`, `dn` at `u`. -/
private theorem jacobiSnTau_eq_neg_inv (τ u : ℂ) :
    jacobiSnTau τ u = I * jacobiGlaisherTau .s .c (-1 / τ) (-I * u) ∧
      jacobiCnTau τ u = jacobiGlaisherTau .n .c (-1 / τ) (-I * u) ∧
      jacobiDnTau τ u = jacobiGlaisherTau .d .c (-1 / τ) (-I * u) := by
  have h := jacobiSnTau_I_mul τ (-I * u)
  rwa [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul] at h

/-- **The limit `k → 1` of `sn`** (DLMF Table 22.5.4): `sn(u|τ) → tanh u₀` as `im (-1/τ) → ∞` and
`u → u₀`, if `cosh u₀ ≠ 0`. -/
theorem tendsto_jacobiSnTau_of_neg_inv (hu₀ : cosh u₀ ≠ 0) (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto (fun x ↦ -1 / τ x) l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiSnTau (τ x) (u x)) l (𝓝 (tanh u₀)) := by
  have h := (tendsto_jacobiGlaisherTau
    (tendsto_nevilleTheta_s_comap_im_atTop (hu.const_mul (-I)) hτ)
    (tendsto_nevilleTheta_c_neg_inv hu hτ) hu₀).const_mul I
  have hlim : I * (sin (-I * u₀) / cosh u₀) = tanh u₀ := by
    rw [neg_mul, sin_neg, mul_comm I u₀, sin_mul_I, tanh_eq_sinh_div_cosh]
    linear_combination -(sinh u₀ / cosh u₀) * I_sq
  rw [hlim] at h
  exact h.congr fun x ↦ (jacobiSnTau_eq_neg_inv _ _).1.symm

/-- **The limit `k → 1` of `cn`** (DLMF Table 22.5.4): `cn(u|τ) → 1/cosh u₀` as `im (-1/τ) → ∞` and
`u → u₀`, if `cosh u₀ ≠ 0`. -/
theorem tendsto_jacobiCnTau_of_neg_inv (hu₀ : cosh u₀ ≠ 0) (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto (fun x ↦ -1 / τ x) l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiCnTau (τ x) (u x)) l (𝓝 (cosh u₀)⁻¹) := by
  rw [← one_div]
  exact (tendsto_jacobiGlaisherTau (tendsto_nevilleTheta_n_comap_im_atTop (hu.const_mul (-I)) hτ)
    (tendsto_nevilleTheta_c_neg_inv hu hτ) hu₀).congr fun x ↦
      (jacobiSnTau_eq_neg_inv _ _).2.1.symm

/-- **The limit `k → 1` of `dn`** (DLMF Table 22.5.4): `dn(u|τ) → 1/cosh u₀` as `im (-1/τ) → ∞` and
`u → u₀`, if `cosh u₀ ≠ 0`. -/
theorem tendsto_jacobiDnTau_of_neg_inv (hu₀ : cosh u₀ ≠ 0) (hu : Tendsto u l (𝓝 u₀))
    (hτ : Tendsto (fun x ↦ -1 / τ x) l (comap im atTop)) :
    Tendsto (fun x ↦ jacobiDnTau (τ x) (u x)) l (𝓝 (cosh u₀)⁻¹) := by
  rw [← one_div]
  exact (tendsto_jacobiGlaisherTau (tendsto_nevilleTheta_d_comap_im_atTop (hu.const_mul (-I)) hτ)
    (tendsto_nevilleTheta_c_neg_inv hu hτ) hu₀).congr fun x ↦
      (jacobiSnTau_eq_neg_inv _ _).2.2.symm

end TauCeti
