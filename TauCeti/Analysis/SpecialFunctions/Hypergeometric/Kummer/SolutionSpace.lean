/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous

/-!
# The solution space of Kummer's equation

Kummer's equation `z w'' + (b − z) w' − a w = 0` (DLMF 13.2.1) has a regular singular point at
`0`, with exponents `0` and `1 − b`. With Olver's regularized function
`𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z`, its two Frobenius solutions at `0` are
`𝐌(a, b, z)` and `z^{1−b} 𝐌(a − b + 1, 2 − b, z)`, the latter on the slit plane. This file
proves:

* the second function solves Kummer's equation on the slit plane, for all `a` and `b`;
* a solution on a preconnected open set is determined by its value and derivative at one nonzero
  point of the set;
* the Wronskian (DLMF 13.2.33)
  `𝒲{𝐌(a, b, z), z^{1−b} 𝐌(a − b + 1, 2 − b, z)} = sin(πb) z^{−b} e^z / π` on the slit plane, for
  all `a` and `b`;
* for `b ∉ ℤ`, every solution on a preconnected open subset of the slit plane is
  `c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)`.

At an integer `b` the Wronskian vanishes; at `b = 1` the two functions coincide.

## Main results

* `Complex.cpow_mul_regularizedHGFun_singleton_ode`: the second Frobenius solution.
* `Complex.eqOn_of_kummerEquation`: uniqueness from the value and derivative at a point.
* `Complex.wronskian_regularizedHGFun_singleton_cpow_mul`: the Wronskian (DLMF 13.2.33).
* `Complex.exists_eq_mul_add_mul_of_kummerEquation`: the pair spans the solutions for `b ∉ ℤ`.

## Implementation notes

The Wronskian is `z^{−b} E(z)` with the entire function
`E(z) = (1 − b) 𝐌₁ 𝐌₂ + z (𝐌₁ 𝐌₂′ − 𝐌₁′ 𝐌₂)`, where `𝐌₁ = 𝐌(a, b, ·)` and
`𝐌₂ = 𝐌(a − b + 1, 2 − b, ·)`. The two Kummer equations give `E′ = E`, so `E(z) = E(0) e^z`, and
`E(0) = (1 − b) / (Γ(b) Γ(2 − b)) = 1 / (Γ(b) Γ(1 − b)) = sin(πb)/π` by the reflection formula.
This holds for every `b`, the integers included.

The Wronskian computation is adapted from `kummer_pair_wronskian_core` and
`wronskian_regularizedHGFun` in `DLMF/Confluent/BasicProperties/Wronskians.lean`, and the second
solution from `kummerM_shifted_frobenius_ode` in `DLMF/Confluent/FrobeniusPair.lean`, of
B. Braams' lean-DLMF (Apache-2.0). There the Wronskian is computed for the unregularized `M` and
needs `b ∉ ℤ`.

## References

* NIST *Digital Library of Mathematical Functions*, 13.2.1 and 13.2.33,
  <https://dlmf.nist.gov/13.2>.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (7.6) and (7.10).
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- The derivative of the second Frobenius solution `z^{1−b} 𝐌(a − b + 1, 2 − b, z)` of Kummer's
equation, on the slit plane. -/
private theorem hasDerivAt_cpow_mul_regularizedHGFun_singleton (a b : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w)
      ((1 - b) * z ^ (1 - b - 1) * regularizedHGFun {a - b + 1} {2 - b} z +
        z ^ (1 - b) * deriv (regularizedHGFun {a - b + 1} {2 - b}) z) z := by
  have h := ((hasDerivAt_id' z).cpow_const (c := 1 - b) hz).mul
    (hasDerivAt_regularizedHGFun_singleton (a - b + 1) (2 - b) z)
  rw [deriv_regularizedHGFun_singleton]
  exact h.congr_deriv (by ring)

/-- The second Frobenius solution: `w = z^{1−b} 𝐌(a − b + 1, 2 − b, z)` satisfies Kummer's
equation `z w'' + (b − z) w' − a w = 0` on the slit plane, for all `a` and `b` (DLMF 13.2.1). -/
theorem cpow_mul_regularizedHGFun_singleton_ode (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * deriv^[2] (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z +
        (b - z) * deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z -
      a * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) = 0 := by
  set v := regularizedHGFun {a - b + 1} {2 - b}
  have hv (w : ℂ) : HasDerivAt v (deriv v w) w :=
    (hasDerivAt_regularizedHGFun_singleton _ _ w).differentiableAt.hasDerivAt
  have hv' (w : ℂ) : HasDerivAt (deriv v) (deriv (deriv v) w) w := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [deriv_regularizedHGFun_singleton]
    exact ((hasDerivAt_regularizedHGFun_singleton _ _ w).differentiableAt.const_mul _)
  -- The derivative of the second solution near `z`, and its derivative at `z`.
  have hD : HasDerivAt (fun w => (1 - b) * w ^ (1 - b - 1) * v w + w ^ (1 - b) * deriv v w) _ z :=
    (((hasDerivAt_id' z).cpow_const (c := 1 - b - 1) hz).const_mul (1 - b)).mul (hv z)
      |>.add (((hasDerivAt_id' z).cpow_const (c := 1 - b) hz).mul (hv' z))
  have heq : deriv (fun w => w ^ (1 - b) * v w) =ᶠ[𝓝 z]
      fun w => (1 - b) * w ^ (1 - b - 1) * v w + w ^ (1 - b) * deriv v w :=
    eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      (hasDerivAt_cpow_mul_regularizedHGFun_singleton a b hw).deriv
  have hode := regularizedHGFun_singleton_ode (a - b + 1) (2 - b) z
  have hz0 := slitPlane_ne_zero hz
  have e (s : ℂ) : z ^ s = z ^ (s - 1) * z := by
    conv_lhs => rw [← sub_add_cancel s 1]
    rw [cpow_add _ _ hz0, cpow_one]
  rw [Function.iterate_succ_apply, Function.iterate_one] at hode ⊢
  rw [heq.deriv_eq, hD.deriv, heq.eq_of_nhds, e (1 - b), e (1 - b - 1)]
  linear_combination z ^ (1 - b - 1 - 1) * z ^ 2 * hode

/-- **Uniqueness for Kummer's equation.** On a preconnected open set `U`, two holomorphic solutions
of `z w'' + (b − z) w' − a w = 0` with the same value and derivative at a point `z₀ ≠ 0` of `U`
agree on `U`. -/
theorem eqOn_of_kummerEquation {a b z₀ : ℂ} {U : Set ℂ} {w₁ w₂ : ℂ → ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hz₀ : z₀ ∈ U) (hz₀' : z₀ ≠ 0) (hw₁ : DifferentiableOn ℂ w₁ U)
    (hw₂ : DifferentiableOn ℂ w₂ U)
    (hw₁e : ∀ z ∈ U, z * deriv^[2] w₁ z + (b - z) * deriv w₁ z - a * w₁ z = 0)
    (hw₂e : ∀ z ∈ U, z * deriv^[2] w₂ z + (b - z) * deriv w₂ z - a * w₂ z = 0)
    (h₀ : w₁ z₀ = w₂ z₀) (h₁ : deriv w₁ z₀ = deriv w₂ z₀) : EqOn w₁ w₂ U := by
  refine TauCeti.eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq (f := fun z => (b - z) / z)
    (g := fun z => -a / z) hU hUc hz₀ (by fun_prop (disch := exact hz₀'))
    (by fun_prop (disch := exact hz₀')) hw₁ hw₂ ?_ h₀ h₁
  filter_upwards [hU.mem_nhds hz₀, eventually_ne_nhds hz₀'] with z hz hz0
  have e₁ := hw₁e z hz
  have e₂ := hw₂e z hz
  rw [Function.iterate_succ_apply, Function.iterate_one] at e₁ e₂
  field_simp
  linear_combination e₁ - e₂

/-- The entire part of the Wronskian of `𝐌(a, b, z)` and `z^{1−b} 𝐌(a − b + 1, 2 − b, z)`:
`(1 − b) 𝐌₁ 𝐌₂ + z (𝐌₁ 𝐌₂′ − 𝐌₁′ 𝐌₂) = sin(πb) e^z / π` for all `a`, `b` and `z`. -/
private theorem wronskian_core (a b z : ℂ) :
    (1 - b) * regularizedHGFun {a} {b} z * regularizedHGFun {a - b + 1} {2 - b} z +
        z * (regularizedHGFun {a} {b} z * deriv (regularizedHGFun {a - b + 1} {2 - b}) z -
          deriv (regularizedHGFun {a} {b}) z * regularizedHGFun {a - b + 1} {2 - b} z) =
      sin (π * b) / π * exp z := by
  set u := regularizedHGFun {a} {b}
  set v := regularizedHGFun {a - b + 1} {2 - b}
  have hd (c d w : ℂ) : HasDerivAt (regularizedHGFun {c} {d})
      (deriv (regularizedHGFun {c} {d}) w) w :=
    (hasDerivAt_regularizedHGFun_singleton c d w).differentiableAt.hasDerivAt
  have hd' (c d w : ℂ) : HasDerivAt (deriv (regularizedHGFun {c} {d}))
      (deriv (deriv (regularizedHGFun {c} {d})) w) w := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [deriv_regularizedHGFun_singleton]
    exact ((hasDerivAt_regularizedHGFun_singleton _ _ w).differentiableAt.const_mul _)
  set F := fun w => (1 - b) * u w * v w + w * (u w * deriv v w - deriv u w * v w)
  -- `F' = F` by the Kummer equations of `u` and `v`.
  have hF (w : ℂ) : HasDerivAt F (F w) w := by
    have hU := regularizedHGFun_singleton_ode a b w
    have hV := regularizedHGFun_singleton_ode (a - b + 1) (2 - b) w
    rw [Function.iterate_succ_apply, Function.iterate_one] at hU hV
    refine ((((hd a b w).const_mul (1 - b)).mul (hd _ _ w)).add ((hasDerivAt_id' w).mul
      (((hd a b w).mul (hd' _ _ w)).sub ((hd' a b w).mul (hd _ _ w))))).congr_deriv ?_
    simp only [F, Pi.mul_apply, Pi.sub_apply]
    linear_combination u w * hV - v w * hU
  have hG (w : ℂ) : HasDerivAt (fun w => exp (-w) * F w) 0 w := by
    refine (((hasDerivAt_id' w).neg.cexp).mul (hF w)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun w => (hG w).differentiableAt) (fun w => (hG w).deriv)
    z 0
  have hF0 : F 0 = sin (π * b) / π := by
    simp only [F, u, v, regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero, zero_mul,
      add_zero]
    rw [show (2 : ℂ) - b = 1 - b + 1 by ring, mul_assoc, mul_left_comm,
      ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, ← mul_inv, Gamma_mul_Gamma_one_sub,
      inv_div]
  simp only [neg_zero, exp_zero, one_mul, hF0] at hc
  have hez : exp z * exp (-z) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  change F z = _
  linear_combination exp z * hc - F z * hez

/-- **The Wronskian of the Frobenius pair of Kummer's equation** (DLMF 13.2.33): on the slit plane,
for all `a` and `b`,
`𝒲{𝐌(a, b, z), z^{1−b} 𝐌(a − b + 1, 2 − b, z)} = sin(πb) z^{−b} e^z / π`. -/
theorem wronskian_regularizedHGFun_singleton_cpow_mul (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    regularizedHGFun {a} {b} z *
          deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z -
        deriv (regularizedHGFun {a} {b}) z *
          (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) =
      sin (π * b) * z ^ (-b) * exp z / π := by
  have hcore := wronskian_core a b z
  rw [(hasDerivAt_cpow_mul_regularizedHGFun_singleton a b hz).deriv,
    show 1 - b - 1 = -b by ring, show z ^ (1 - b) = z ^ (-b) * z by
      rw [show 1 - b = -b + 1 by ring, cpow_add _ _ (slitPlane_ne_zero hz), cpow_one]]
  linear_combination z ^ (-b) * hcore

/-- **The Frobenius pair spans the solutions of Kummer's equation** for `b ∉ ℤ`: on a preconnected
open subset `U` of the slit plane, every holomorphic solution of `z w'' + (b − z) w' − a w = 0` is
`c₁ 𝐌(a, b, z) + c₂ z^{1−b} 𝐌(a − b + 1, 2 − b, z)` with constants `c₁`, `c₂`. -/
theorem exists_eq_mul_add_mul_of_kummerEquation {a b : ℂ} (hb : ∀ n : ℤ, b ≠ n) {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ slitPlane) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w U)
    (hwe : ∀ z ∈ U, z * deriv^[2] w z + (b - z) * deriv w z - a * w z = 0) :
    ∃ c₁ c₂ : ℂ, ∀ z ∈ U, w z = c₁ * regularizedHGFun {a} {b} z +
      c₂ * (z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  have hf₁ : DifferentiableOn ℂ (regularizedHGFun {a} {b}) U := fun z _ =>
    (hasDerivAt_regularizedHGFun_singleton a b z).differentiableAt.differentiableWithinAt
  have hf₂ : DifferentiableOn ℂ (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w)
      U := fun z hz =>
    (hasDerivAt_cpow_mul_regularizedHGFun_singleton a b (hUs hz)).differentiableAt
      |>.differentiableWithinAt
  have hW : regularizedHGFun {a} {b} z₀ *
        deriv (fun w => w ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} w) z₀ -
      deriv (regularizedHGFun {a} {b}) z₀ *
        (z₀ ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z₀) ≠ 0 := by
    rw [wronskian_regularizedHGFun_singleton_cpow_mul a b (hUs hz₀)]
    have hsin : sin (π * b) ≠ 0 := fun h => by
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 h
      exact hb k (mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hk]; ring))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hsin
      (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero (hUs hz₀))))) (exp_ne_zero _))
      (ofReal_ne_zero.2 Real.pi_ne_zero)
  have hode {f : ℂ → ℂ} (hf : ∀ z ∈ U, z * deriv^[2] f z + (b - z) * deriv f z - a * f z = 0)
      (z : ℂ) (hz : z ∈ U ∩ univ) :
      z * deriv (deriv f) z + (b - z) * deriv f z + -a * f z = 0 := by
    have h := hf z hz.1
    rw [Function.iterate_succ_apply, Function.iterate_one] at h
    linear_combination h
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ (P := fun z => z)
    (Q := fun z => b - z) (R := fun _ => -a) (fun z hz => slitPlane_ne_zero (hUs hz.1)) hf₁ hf₂
    hw (hode fun z _ => regularizedHGFun_singleton_ode a b z)
    (hode fun z hz => cpow_mul_regularizedHGFun_singleton_ode a b (hUs hz)) (hode hwe) hz₀ hW

end Complex
