/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Analysis.ODE.SecondOrder.NormalForm
import TauCeti.Analysis.SpecialFunctions.Pow.LogDeriv

/-!
# The normal form of Heun's equation and of the general Fuchsian equation

The substitution `w = z^{-γ/2} (z - 1)^{-δ/2} (z - a)^{-ε/2} W` removes the first-derivative term
of Heun's equation (DLMF 31.2.2): `w` solves Heun's equation if and only if

`W'' = (A/z + B/(z - 1) + C/(z - a) + D/z² + E/(z - 1)² + F/(z - a)²) W`

with the coefficients of DLMF 31.2.4, and `A + B + C = 0` (DLMF 31.2.3). The same substitution
`w = ∏ (z - a_j)^{-γ_j/2} W` brings the general Fuchsian equation with finite singular points
`a_j` (DLMF 31.14.1)

`w'' + (∑ γ_j/(z - a_j)) w' + (∑ q_j/(z - a_j)) w = 0`

to the normal form `W'' = ∑ (Γ_j/(z - a_j)² + Q_j/(z - a_j)) W` with `Γ_j = (γ_j/2)(γ_j/2 - 1)`
and `Q_j = -q_j + ½ ∑_{k ≠ j} γ_j γ_k/(a_j - a_k)` (DLMF 31.14.4–31.14.5, where `Γ_j` and `Q_j`
are written `γ_j` and `q_j` with a tilde), and `∑ Q_j = -∑ q_j`, which vanishes when
`∑ q_j = 0` (the condition in DLMF 31.14.1 that `∞` be a regular singular point).

The powers are principal (`Complex.cpow`); each statement asks that every base `z - a_j` lie in
`Complex.slitPlane` on the open set `U`. Other branches differ by constant factors.

## Main results

* `TauCeti.heun_normal_form`: the normal form of Heun's equation, DLMF 31.2.2–31.2.4, with
  `A + B + C = 0`.
* `TauCeti.fuchsian_normal_form`: the normal form of the general Fuchsian equation with distinct
  finite singular points, DLMF 31.14.3–31.14.5.
* `TauCeti.sum_fuchsian_normal_accessory`: `∑ Q_j = -∑ q_j` (DLMF 31.14.4).

## References

* *NIST Digital Library of Mathematical Functions*, equations 31.2.2–31.2.4 and 31.14.1–31.14.5.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A, §2.3,
  p. 19.

The proofs are adapted from `DLMF.Heun.heun_normalForm`, `DLMF.Heun.heunNormal_A_add_B_add_C`
(file `DLMF/Heun/Basic/Equation.lean`) and `DLMF.Heun.fuchsian_normalForm`,
`DLMF.Heun.fuchsianNormalQ_sum`, `fuchsianCoeffR_eq_normalForm` (file `DLMF/Heun/Fuchsian.lean`)
of B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex Finset

namespace TauCeti

/-- **The normal form of Heun's equation** (DLMF 31.2.2–31.2.4; Ronveaux Part A, §2.3). Let
`a ∉ {0, 1}` and let `U` be an open set on which `z`, `z - 1` and `z - a` lie in the slit plane.
For `W` differentiable on `U`, the function `z^{-γ/2} (z - 1)^{-δ/2} (z - a)^{-ε/2} W(z)` solves
Heun's equation on `U` if and only if
`W'' = (A/z + B/(z - 1) + C/(z - a) + D/z² + E/(z - 1)² + F/(z - a)²) W` on `U`, where
`A = -γδ/2 - γε/(2a) + q/a`, `B = γδ/2 - δε/(2(a - 1)) - (q - αβ)/(a - 1)`,
`C = γε/(2a) + δε/(2(a - 1)) - (aαβ - q)/(a(a - 1))`, `D = (γ/2)(γ/2 - 1)`, `E = (δ/2)(δ/2 - 1)`
and `F = (ε/2)(ε/2 - 1)`; moreover `A + B + C = 0`. -/
theorem heun_normal_form {a q α β γ δ : ℂ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) {U : Set ℂ}
    (hU : IsOpen U) (hU' : ∀ z ∈ U, z ∈ slitPlane ∧ z - 1 ∈ slitPlane ∧ z - a ∈ slitPlane)
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W U) :
    let ε := heunEps α β γ δ
    let cA := -(γ * δ) / 2 - γ * ε / (2 * a) + q / a
    let cB := γ * δ / 2 - δ * ε / (2 * (a - 1)) - (q - α * β) / (a - 1)
    let cC := γ * ε / (2 * a) + δ * ε / (2 * (a - 1)) - (a * α * β - q) / (a * (a - 1))
    (IsHeunSolutionOn a q α β γ δ
        (fun z => z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2) * W z) U ↔
      ∀ z ∈ U, deriv (deriv W) z = (cA / z + cB / (z - 1) + cC / (z - a)
        + γ / 2 * (γ / 2 - 1) / z ^ 2 + δ / 2 * (δ / 2 - 1) / (z - 1) ^ 2
        + ε / 2 * (ε / 2 - 1) / (z - a) ^ 2) * W z) ∧ cA + cB + cC = 0 := by
  intro ε cA cB cC
  have ha₁' : a - 1 ≠ 0 := sub_ne_zero.2 ha₁
  refine ⟨?_, by simp only [cA, cB, cC]; field_simp; ring⟩
  have hne : ∀ z ∈ U, z ≠ 0 ∧ z - 1 ≠ 0 ∧ z - a ≠ 0 := fun z hz ↦
    ⟨slitPlane_ne_zero (hU' z hz).1, slitPlane_ne_zero (hU' z hz).2.1,
      slitPlane_ne_zero (hU' z hz).2.2⟩
  -- The three power factors, each differentiable and nonzero on `U`.
  have hd : ∀ c s : ℂ, (∀ z ∈ U, z - c ∈ slitPlane) →
      DifferentiableOn ℂ (fun y ↦ (y - c) ^ s) U ∧ ∀ z ∈ U, (z - c) ^ s ≠ 0 :=
    fun c s hc ↦ ⟨fun z hz ↦ ((differentiableAt_id.sub_const c).cpow_const
      (hc z hz)).differentiableWithinAt, fun z hz ↦
        cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (hc z hz)))⟩
  obtain ⟨h₀d, h₀n⟩ := hd 0 (-γ / 2) fun z hz ↦ by simpa using (hU' z hz).1
  obtain ⟨h₁d, h₁n⟩ := hd 1 (-δ / 2) fun z hz ↦ (hU' z hz).2.1
  obtain ⟨had, han⟩ := hd a (-ε / 2) fun z hz ↦ (hU' z hz).2.2
  simp only [sub_zero] at h₀d h₀n
  have h := secondOrder_normalForm_iff (W := W)
    (φ := fun z ↦ z ^ (-γ / 2) * (z - 1) ^ (-δ / 2) * (z - a) ^ (-ε / 2))
    (f := fun z ↦ γ / z + δ / (z - 1) + ε / (z - a)) (g := fun z ↦ (α * β * z - q) /
      (z * (z - 1) * (z - a))) (f' := fun z ↦ -(γ / z ^ 2) - δ / (z - 1) ^ 2 - ε / (z - a) ^ 2)
    hU ((h₀d.mul h₁d).mul had) (fun z hz ↦ mul_ne_zero (mul_ne_zero (h₀n z hz) (h₁n z hz))
      (han z hz)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [isHeunSolutionOn_iff]
    refine h.trans (and_iff_right hW |>.trans (forall₂_congr fun z hz ↦ ?_))
    obtain ⟨h0, h1, h2⟩ := hne z hz
    refine Iff.of_eq (congrArg (fun c ↦ deriv (deriv W) z = c * W z) ?_)
    simp only [cA, cB, cC, ε, heunEps]
    field_simp
    ring
  · have hz' := hU.mem_nhds hz
    have e0 : logDeriv (fun y ↦ y ^ (-γ / 2)) z = -γ / 2 / z := by
      simpa using logDeriv_sub_cpow (c := 0) (by simpa using (hU' z hz).1) (-γ / 2)
    rw [logDeriv_fun_mul (f := fun y ↦ y ^ (-γ / 2) * (y - 1) ^ (-δ / 2)) z
        (mul_ne_zero (h₀n z hz) (h₁n z hz)) (han z hz)
        ((h₀d.fun_mul h₁d).differentiableAt hz') (had.differentiableAt hz'),
      logDeriv_fun_mul (f := fun y ↦ y ^ (-γ / 2)) z (h₀n z hz) (h₁n z hz)
        (h₀d.differentiableAt hz') (h₁d.differentiableAt hz'), e0,
      logDeriv_sub_cpow (hU' z hz).2.1, logDeriv_sub_cpow (hU' z hz).2.2]
    ring
  · obtain ⟨h0, h1, h2⟩ := hne z hz
    have e := ((((hasDerivAt_id z).inv h0).const_mul γ).add
      ((((hasDerivAt_id z).sub_const 1).inv h1).const_mul δ)).add
      ((((hasDerivAt_id z).sub_const a).inv h2).const_mul ε)
    convert e using 1
    · ext y
      simp only [Pi.add_apply, Pi.inv_apply, id, div_eq_mul_inv]
    · simp only [id, div_eq_mul_inv]
      ring

/-- The accessory parameters `Q_j = -q_j + ½ ∑_{k ≠ j} γ_j γ_k / (a_j - a_k)` of the normal form of
the general Fuchsian equation (DLMF 31.14.5) sum to `-∑ q_j` (DLMF 31.14.4); in particular they sum
to `0` when `∑ q_j = 0`. This holds in any field and needs no distinctness of the `a_j`. -/
theorem sum_fuchsian_normal_accessory {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (a γ q : ι → K) :
    ∑ j, (-q j + (∑ k ∈ univ.erase j, γ j * γ k / (a j - a k)) / 2) = -∑ j, q j := by
  rw [sum_add_distrib, sum_neg_distrib, ← sum_div,
    sum_sum_erase_div_sub_eq_zero _ a fun j _ k _ ↦ mul_comm (γ j) (γ k), zero_div, add_zero]

/-- **The normal form of the general Fuchsian equation** (DLMF 31.14.1, 31.14.3–31.14.5). Let the
finite singular points `a_j` be distinct and let `U` be an open set on which every `z - a_j` lies in
the slit plane. Then `w = ∏ (z - a_j)^{-γ_j/2} W` solves
`w'' + (∑ γ_j/(z - a_j)) w' + (∑ q_j/(z - a_j)) w = 0` on `U` if and only if `W` solves
`W'' = ∑ (Γ_j/(z - a_j)² + Q_j/(z - a_j)) W` there, with `Γ_j = (γ_j/2)(γ_j/2 - 1)` and
`Q_j = -q_j + ½ ∑_{k ≠ j} γ_j γ_k/(a_j - a_k)`, both functions being asked to be differentiable
on `U`. The accessory parameters `Q_j` sum to `-∑ q_j` (`TauCeti.sum_fuchsian_normal_accessory`).
-/
theorem fuchsian_normal_form {ι : Type*} [Fintype ι] [DecidableEq ι] {a γ q : ι → ℂ}
    (ha : Function.Injective a) {U : Set ℂ} (hU : IsOpen U)
    (hUa : ∀ z ∈ U, ∀ j, z - a j ∈ slitPlane) {W : ℂ → ℂ} :
    (DifferentiableOn ℂ (fun z ↦ (∏ j, (z - a j) ^ (-γ j / 2)) * W z) U ∧ ∀ z ∈ U,
        deriv (deriv fun y ↦ (∏ j, (y - a j) ^ (-γ j / 2)) * W y) z
          + (∑ j, γ j / (z - a j)) * deriv (fun y ↦ (∏ j, (y - a j) ^ (-γ j / 2)) * W y) z
          + (∑ j, q j / (z - a j)) * ((∏ j, (z - a j) ^ (-γ j / 2)) * W z) = 0) ↔
      DifferentiableOn ℂ W U ∧ ∀ z ∈ U, deriv (deriv W) z =
        (∑ j, (γ j / 2 * (γ j / 2 - 1) / (z - a j) ^ 2
          + (-q j + (∑ k ∈ univ.erase j, γ j * γ k / (a j - a k)) / 2) / (z - a j))) * W z := by
  have hne : ∀ z ∈ U, ∀ j, z - a j ≠ 0 := fun z hz j ↦ slitPlane_ne_zero (hUa z hz j)
  have hd : ∀ j, DifferentiableOn ℂ (fun y ↦ (y - a j) ^ (-γ j / 2)) U := fun j z hz ↦
    ((differentiableAt_id.sub_const (a j)).cpow_const (hUa z hz j)).differentiableWithinAt
  have hn : ∀ z ∈ U, ∀ j, (z - a j) ^ (-γ j / 2) ≠ 0 := fun z hz j ↦
    cpow_ne_zero_iff.2 (Or.inl (hne z hz j))
  refine (secondOrder_normalForm_iff (W := W) (φ := fun z ↦ ∏ j, (z - a j) ^ (-γ j / 2))
    (f := fun z ↦ ∑ j, γ j / (z - a j)) (g := fun z ↦ ∑ j, q j / (z - a j))
    (f' := fun z ↦ -∑ j, γ j / (z - a j) ^ 2) hU (DifferentiableOn.fun_finsetProd fun j _ ↦ hd j)
    (fun z hz ↦ prod_ne_zero_iff.2 fun j _ ↦ hn z hz j) (fun z hz ↦ ?_) (fun z hz ↦ ?_)).trans
    (and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_)
  · rw [logDeriv_fun_prod (fun j _ ↦ hn z hz j)
      (fun j _ ↦ (hd j).differentiableAt (hU.mem_nhds hz)), sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [logDeriv_sub_cpow (hUa z hz j)]
    ring
  · have h := HasDerivAt.fun_sum (u := univ) fun j _ ↦
      (((hasDerivAt_id z).sub_const (a j)).inv (hne z hz j)).const_mul (γ j)
    convert h using 1
    · ext y
      simp only [Pi.inv_apply, id, div_eq_mul_inv]
    · rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [id]
      field_simp
  · refine Iff.of_eq (congrArg (fun c ↦ deriv (deriv W) z = c * W z) ?_)
    -- Square the coefficient of `w'` with `Finset.sq_sum_div_sub`, then compare termwise.
    have h2 : (∑ j, γ j / (z - a j)) ^ 2 / 4 = (∑ j, γ j / 2 / (z - a j)) ^ 2 := by
      rw [show ∑ j, γ j / 2 / (z - a j) = (∑ j, γ j / (z - a j)) / 2 by
        rw [sum_div]; exact sum_congr rfl fun j _ ↦ div_right_comm _ _ _]
      ring
    have hj : ∀ j, γ j / 2 * (γ j / 2 - 1) / (z - a j) ^ 2
        + (-q j + (∑ k ∈ univ.erase j, γ j * γ k / (a j - a k)) / 2) / (z - a j) =
        -(γ j / (z - a j) ^ 2) / 2 + ((γ j / 2) ^ 2 / (z - a j) ^ 2
          + 2 * (∑ k ∈ univ.erase j, γ j / 2 * (γ k / 2) / (a j - a k)) / (z - a j))
          - q j / (z - a j) := fun j ↦ by
      rw [show ∑ k ∈ univ.erase j, γ j / 2 * (γ k / 2) / (a j - a k) =
        (∑ k ∈ univ.erase j, γ j * γ k / (a j - a k)) / 4 by
          rw [sum_div]; exact sum_congr rfl fun k _ ↦ by ring]
      ring
    rw [h2, sq_sum_div_sub univ ha.injOn _ fun j _ ↦ hne z hz j, sum_congr rfl fun j _ ↦ hj j]
    simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, neg_div, sum_div]

end TauCeti
