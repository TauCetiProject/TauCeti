/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The normal form of a second-order linear equation

Multiplying the unknown of a second-order linear equation by a nowhere-vanishing factor `φ` with
logarithmic derivative `L` changes the coefficients of the equation: if `φ' = L φ`, then

`(φ W)'' = φ (W'' + 2 L W' + (L² + L') W)`.

For `L = -f / 2` this removes the first-derivative term of `w'' + f w' + g w = 0`: on an open
set of `ℂ` on which `φ` vanishes nowhere, `w = φ W` solves `w'' + f w' + g w = 0` if and only if
`W'' = (f' / 2 + f² / 4 - g) W`. This is the *normal form* of the equation (DLMF 31.2.2 for
Heun's equation, 31.14.3 for the general Fuchsian equation). The factor `φ` is any function with
logarithmic derivative `-f / 2` on the set, for instance a product of principal powers.

## Main results

* `TauCeti.deriv_deriv_mul_of_hasDerivAt_mul`: the second derivative of `φ W` when `φ' = L φ`
  near the point.
* `TauCeti.secondOrder_normalForm_iff`: the normal form of `w'' + f w' + g w = 0` on an open
  subset of `ℂ`.

## References

* *NIST Digital Library of Mathematical Functions*, equations 31.2.2 and 31.14.3.
* E. L. Ince, *Ordinary Differential Equations*, Longmans, Green and Co., 1926, §5.32.

The proofs of `deriv_deriv_mul_of_hasDerivAt_mul` and `secondOrder_normalForm_iff` are adapted
from `DLMF.Heun.isLinearODE2On_gauge_mul` in `DLMF/Heun/Basic/Equation.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter
open scoped Topology

namespace TauCeti

/-- If `φ' = L φ` near `z`, `L` has derivative `L'` at `z`, `W` is differentiable near `z` and
`W'` is differentiable at `z`, then `(φ W)''(z) = φ(z) (W''(z) + 2 L(z) W'(z) + (L(z)² + L') W(z))`.
-/
theorem deriv_deriv_mul_of_hasDerivAt_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {A : Type*} [NormedCommRing A] [NormedAlgebra 𝕜 A]
    {φ W L : 𝕜 → A} {L' : A} {z : 𝕜} (hφ : ∀ᶠ y in 𝓝 z, HasDerivAt φ (L y * φ y) y)
    (hL : HasDerivAt L L' z) (hW : ∀ᶠ y in 𝓝 z, DifferentiableAt 𝕜 W y)
    (hW' : DifferentiableAt 𝕜 (deriv W) z) :
    deriv (deriv fun y ↦ φ y * W y) z =
      φ z * (deriv (deriv W) z + 2 * L z * deriv W z + (L z ^ 2 + L') * W z) := by
  have hev : deriv (fun y ↦ φ y * W y) =ᶠ[𝓝 z] fun y ↦ L y * φ y * W y + φ y * deriv W y := by
    filter_upwards [hφ, hW] with y hy hWy
    exact (hy.fun_mul hWy.hasDerivAt).deriv
  rw [hev.deriv_eq, (((hL.fun_mul hφ.self_of_nhds).fun_mul hW.self_of_nhds.hasDerivAt).fun_add
    (hφ.self_of_nhds.fun_mul hW'.hasDerivAt)).deriv]
  ring

/-- **The normal form of a second-order linear equation.** Let `U ⊆ ℂ` be open, `f` have
derivative `f'` on `U`, and `φ` be differentiable and nowhere zero on `U` with logarithmic
derivative `-f / 2` there. Then `w = φ W` solves `w'' + f w' + g w = 0` on `U` if and only if `W`
solves `W'' = (f' / 2 + f² / 4 - g) W` there, both functions being asked to be differentiable on
`U`. -/
theorem secondOrder_normalForm_iff {U : Set ℂ} (hU : IsOpen U) {φ f f' g W : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hφ₀ : ∀ z ∈ U, φ z ≠ 0)
    (hφf : ∀ z ∈ U, logDeriv φ z = -(f z / 2)) (hf : ∀ z ∈ U, HasDerivAt f (f' z) z) :
    (DifferentiableOn ℂ (fun z ↦ φ z * W z) U ∧ ∀ z ∈ U,
        deriv (deriv fun y ↦ φ y * W y) z + f z * deriv (fun y ↦ φ y * W y) z
          + g z * (φ z * W z) = 0) ↔
      DifferentiableOn ℂ W U ∧ ∀ z ∈ U,
        deriv (deriv W) z = (f' z / 2 + f z ^ 2 / 4 - g z) * W z := by
  have hφd : ∀ z ∈ U, HasDerivAt φ (-(f z / 2) * φ z) z := fun z hz ↦ by
    have h := (hφ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    rwa [← hφf z hz, logDeriv_apply, div_mul_cancel₀ _ (hφ₀ z hz)]
  have hdiff : DifferentiableOn ℂ (fun z ↦ φ z * W z) U ↔ DifferentiableOn ℂ W U := by
    refine ⟨fun h ↦ (h.fun_div hφ hφ₀).congr fun z hz ↦ ?_, hφ.mul⟩
    rw [mul_div_cancel_left₀ _ (hφ₀ z hz)]
  rw [hdiff]
  refine and_congr_right fun hW ↦ forall₂_congr fun z hz ↦ ?_
  have hWn : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ W y :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ hW.differentiableAt (hU.mem_nhds hy)
  have hW' : DifferentiableAt ℂ (deriv W) z :=
    (hW.analyticAt (hU.mem_nhds hz)).deriv.differentiableAt
  have hφn : ∀ᶠ y in 𝓝 z, HasDerivAt φ (-(f y / 2) * φ y) y :=
    eventually_of_mem (hU.mem_nhds hz) hφd
  have hL : HasDerivAt (fun y ↦ -(f y / 2)) (-(f' z / 2)) z := ((hf z hz).div_const 2).neg
  rw [deriv_deriv_mul_of_hasDerivAt_mul hφn hL hWn hW',
    ((hφd z hz).fun_mul hWn.self_of_nhds.hasDerivAt).deriv]
  constructor <;> intro h
  · have h' : φ z * (deriv (deriv W) z - (f' z / 2 + f z ^ 2 / 4 - g z) * W z) = 0 := by
      linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (hφ₀ z hz))
  · rw [h]
    ring

end TauCeti
