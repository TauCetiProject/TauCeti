/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.OfScalars

/-!
# The lowering relation of the entire regularized hypergeometric series

When there are at most as many upper as lower parameters, the regularized hypergeometric series
`𝐅(𝐚; 𝐛; z) = Complex.regularizedHGFun a b z` is entire, and a first-order relation lowers each of
its lower parameters:

```text
(z d/dz + u − 1) 𝐅(𝐚; u, 𝐛′; z) = 𝐅(𝐚; u − 1, 𝐛′; z)                (u a lower parameter)
```

This is the regularized form of the contiguous relation
`(z d/dz + b − 1) F = (b − 1) F(b − 1)` for `ₚF_q` (DLMF §16.3(i)); it comes from
`(u − 1 + n) / Γ(u + n) = 1 / Γ(u − 1 + n)`, read as Mathlib's
`Complex.mul_regularizedHGFunCoeff_of_mem_right`, and needs no pole-avoidance hypothesis.

Together with the shift `Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul` of
`TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Shift.lean`, it gives the
second-order equations of the particular solutions of inhomogeneous Bessel equations built from
`𝐅(1; b₁, b₂; −z²/4)`, such as the Struve and Lommel functions.

## Main results

* `Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`: the lowering relation for a
  lower parameter.
* `Complex.hasFPowerSeriesOnBall_regularizedHGFun`: on its open disk of convergence,
  `𝐅(𝐚; 𝐛; ·)` has the power series of its coefficients.
* `Complex.hasSum_mul_deriv_regularizedHGFun`: inside the disk of convergence, `z 𝐅′(𝐚; 𝐛; z)` is
  the series `∑ₙ n cₙ zⁿ`.
* `Complex.iteratedDeriv_regularizedHGFun_of_card_le`, `Complex.hasSum_regularizedHGFun_add`: for
  `𝐚.card ≤ 𝐛.card`, the `n`-th derivative of `𝐅(𝐚; 𝐛; z)` is `∏ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; z)`, which
  gives the Taylor expansion at any centre; `Complex.iteratedDeriv_regularizedHGFun_zero` is the
  case without upper parameters.
* `Complex.hasSum_regularizedHGFun_zero_singleton_add`,
  `Complex.hasSum_neg_pow_mul_regularizedHGFun_zero_singleton`: the Taylor expansion of `₀F₁`,
  `𝐅(; b; x + y) = ∑ⱼ yʲ / j! 𝐅(; b + j; x)`, and its value `1 / Γ(b)` at `y = -x`.
* `Complex.hasDerivAt_regularizedHGFun_neg_rpow_div_sq`: for real `t ≠ 0` and `m`, the
  derivative of `t ↦ 𝐅(; b; −t^m/m²)` is `−(t^{m−1}/m) 𝐅(; b + 1; −t^m/m²)`.
* `Complex.hasDerivAt_deriv_regularizedHGFun_neg_rpow_div_sq`,
  `Complex.hasDerivAt_ofReal_mul_regularizedHGFun_neg_rpow_div_sq`,
  `Complex.hasDerivAt_deriv_ofReal_mul_regularizedHGFun_neg_rpow_div_sq` give the remaining
  derivatives for the solutions `𝐅(; 1 − 1/m; −t^m/m²)` and `t 𝐅(; 1 + 1/m; −t^m/m²)` of
  `Y′′ = −t^{m−2} Y` for `m ≠ 0`, `t ≠ 0`.

## References

* *NIST Digital Library of Mathematical Functions*, §16.3, <https://dlmf.nist.gov/16.3>.
* B. Braams, `lean-DLMF`, file `DLMF/Airy/Generalized/OlverSmirnov.lean`,
  <https://github.com/bjbraams/lean-DLMF>: `Complex.hasDerivAt_regularizedHGFun_neg_rpow_div_sq` is
  adapted from `hasDerivAt_smirnovF` there. The two series solutions and their derivatives
  follow the proofs of `smirnovAiryU1_ode` and `smirnovAiryU2_ode` in the same file.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- On the open disk of convergence of Mathlib's series, `regularizedHGFun a b` has the power
series with the coefficients `regularizedHGFunCoeff a b`. -/
theorem hasFPowerSeriesOnBall_regularizedHGFun {a b : Multiset ℂ}
    (hr : 0 < (regularizedHGFunSeries a b).radius) :
    HasFPowerSeriesOnBall (regularizedHGFun a b)
      (FormalMultilinearSeries.ofScalars ℂ (regularizedHGFunCoeff a b)) 0
      (regularizedHGFunSeries a b).radius :=
  TauCeti.hasFPowerSeriesOnBall_of_hasSum_mul_pow hr fun _ hz =>
    hasSum_regularizedHGFun_of_mem_eball hz

/-- Inside the disk of convergence of Mathlib's series `regularizedHGFun a b`, `z` times its
derivative is the sum of the series `∑ₙ n cₙ zⁿ`, where `cₙ` are its coefficients. -/
theorem hasSum_mul_deriv_regularizedHGFun {a b : Multiset ℂ} {z : ℂ}
    (hz : ‖z‖ₑ < (regularizedHGFunSeries a b).radius) :
    HasSum (fun n : ℕ => n * regularizedHGFunCoeff a b n * z ^ n)
      (z * deriv (regularizedHGFun a b) z) :=
  (hasFPowerSeriesOnBall_regularizedHGFun (bot_le.trans_lt hz)).hasSum_mul_deriv_ofScalars hz

/-- The lowering relation for a lower parameter `u` of the entire regularized hypergeometric
series: `(u − 1) 𝐅(𝐚; 𝐛; z) + z 𝐅′(𝐚; 𝐛; z) = 𝐅(𝐚; 𝐛 with u replaced by u − 1; z)`, for all
parameters and every `z`, when there are at most as many upper as lower parameters. -/
theorem sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {u : ℂ} (hu : u ∈ b) (z : ℂ) :
    (u - 1) * regularizedHGFun a b z + z * deriv (regularizedHGFun a b) z =
      regularizedHGFun a ((u - 1) ::ₘ b.erase u) z := by
  have hcard : a.card ≤ ((u - 1) ::ₘ b.erase u).card := by
    rwa [Multiset.card_cons, ← Multiset.card_cons u, Multiset.cons_erase hu]
  refine (((hasSum_regularizedHGFun h z).mul_left (u - 1)).add
    (hasSum_mul_deriv_regularizedHGFun (by simp [radius_regularizedHGFunSeries_eq_top h]))).unique
    ((hasSum_regularizedHGFun hcard z).congr_fun fun n => ?_)
  rw [← mul_regularizedHGFunCoeff_of_mem_right a n hu]
  ring

/-- The iterated derivatives of the entire series: for multisets `𝐚`, `𝐛` of complex parameters
with `𝐚.card ≤ 𝐛.card`, the `n`-th derivative of `𝐅(𝐚; 𝐛; z)` is `∏ᵢ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; z)`,
with every parameter raised by `n` and `(a)ₙ` the rising factorial. -/
theorem iteratedDeriv_regularizedHGFun_of_card_le {a b : Multiset ℂ} (h : a.card ≤ b.card)
    (n : ℕ) :
    iteratedDeriv n (regularizedHGFun a b) = fun z =>
      (a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) z := by
  induction n with
  | zero => funext z; simp
  | succ n ih =>
    funext z
    have hcard : (a.map (· + (n : ℂ))).card ≤ (b.map (· + (n : ℂ))).card := by simpa using h
    rw [iteratedDeriv_succ, ih, ((hasDerivAt_regularizedHGFun
      (by simp [radius_regularizedHGFunSeries_eq_top hcard])).const_mul _).deriv]
    simp only [Multiset.map_map, Function.comp_def, Nat.cast_succ, add_assoc,
      ascPochhammer_succ_eval, Multiset.prod_map_mul, mul_assoc]

/-- The iterated derivatives of `₀F_q`: for every multiset `𝐛` of complex lower parameters, the
`n`-th derivative of `𝐅(; 𝐛; z)` is `𝐅(; 𝐛 + n; z)`, with every lower parameter raised by `n`. -/
theorem iteratedDeriv_regularizedHGFun_zero (b : Multiset ℂ) (n : ℕ) :
    iteratedDeriv n (regularizedHGFun 0 b) = regularizedHGFun 0 (b.map (· + (n : ℂ))) := by
  simp [iteratedDeriv_regularizedHGFun_of_card_le (a := 0) (b := b) (by simp)]

/-- **Taylor expansion of the entire series**: for multisets `𝐚`, `𝐛` of complex parameters with
`𝐚.card ≤ 𝐛.card` and all complex `x`, `y`,
`𝐅(𝐚; 𝐛; x + y) = ∑ₙ yⁿ / n! ∏ᵢ (aᵢ)ₙ 𝐅(𝐚 + n; 𝐛 + n; x)`. -/
theorem hasSum_regularizedHGFun_add {a b : Multiset ℂ} (h : a.card ≤ b.card) (x y : ℂ) :
    HasSum (fun n : ℕ => y ^ n / n ! * ((a.map fun u => (ascPochhammer ℂ n).eval u).prod *
        regularizedHGFun (a.map (· + (n : ℂ))) (b.map (· + (n : ℂ))) x))
      (regularizedHGFun a b (x + y)) := by
  refine (hasSum_taylorSeries_of_entire (differentiable_regularizedHGFun_of_card_le h) x
    (x + y)).congr_fun fun n => ?_
  rw [iteratedDeriv_regularizedHGFun_of_card_le h, add_sub_cancel_left, smul_eq_mul, smul_eq_mul]
  ring

/-- **Taylor expansion of `₀F₁`**: for every complex `b`, `x`, `y`, with
`𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`, `𝐅(b; x + y) = ∑ⱼ yʲ / j! 𝐅(b + j; x)`. -/
theorem hasSum_regularizedHGFun_zero_singleton_add (b x y : ℂ) :
    HasSum (fun j : ℕ => y ^ j / j ! * regularizedHGFun 0 {b + j} x)
      (regularizedHGFun 0 {b} (x + y)) := by
  simpa using hasSum_regularizedHGFun_add (a := 0) (b := {b}) (by simp) x y

/-- For every complex `b` and `x`, with `𝐅(c; w) = ₀F₁(; c; w) / Γ(c)`,
`∑ⱼ (-x)ʲ / j! 𝐅(b + j; x) = 1 / Γ(b)`, where `1 / Γ(b)` is `0` at the poles of `Γ`. -/
theorem hasSum_neg_pow_mul_regularizedHGFun_zero_singleton (b x : ℂ) :
    HasSum (fun j : ℕ => (-x) ^ j / j ! * regularizedHGFun 0 {b + j} x) (Gamma b)⁻¹ := by
  simpa using hasSum_regularizedHGFun_zero_singleton_add b x (-x)

/-- For real `m` and `t ≠ 0`, the derivative of `t ↦ 𝐅(; b; −t^m/m²)`, with the real power `t^m`,
is `−(t^{m−1}/m) 𝐅(; b + 1; −t^m/m²)`; at `m = 0` both the function and the derivative are
constant `𝐅(; b; 0)` and `0` (Lean's `0⁻¹ = 0`). -/
theorem hasDerivAt_regularizedHGFun_neg_rpow_div_sq (m : ℝ) (b : ℂ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => regularizedHGFun 0 {b} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (-((t ^ (m - 1) / m : ℝ) : ℂ) *
        regularizedHGFun 0 {b + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ))) t := by
  have hw : HasDerivAt (fun t : ℝ => t ^ m / m ^ 2) (m * t ^ (m - 1) / m ^ 2) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const _
  refine ((hasDerivAt_regularizedHGFun_zero_singleton b _).comp t
    hw.ofReal_comp.neg).congr_deriv ?_
  dsimp only [Pi.neg_apply]
  rw [mul_comm]
  congr 1
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · push_cast
    field_simp

/-- The first series solution `Y(t) = 𝐅(1 − 1/m; −t^m/m²)` satisfies `Y′′ = −t^{m−2} Y` for
`m ≠ 0` and `t ≠ 0`, in the form of the derivative of `Y′`. -/
theorem hasDerivAt_deriv_regularizedHGFun_neg_rpow_div_sq {m : ℝ} (hm : m ≠ 0)
    {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => -((t ^ (m - 1) / m : ℝ) : ℂ) *
        regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (-((t ^ (m - 2) : ℝ) : ℂ) *
        regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (m - 1) / m) ((m - 1) * t ^ (m - 1 - 1) / m) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const _
  refine (h1.ofReal_comp.neg.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht)).congr_deriv ?_
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 - ((m⁻¹ : ℝ) : ℂ))
    (-((t ^ m / m ^ 2 : ℝ) : ℂ))
  have e : t ^ (m - 1) * t ^ (m - 1) = t ^ (m - 2) * t ^ m := by
    rw [show m - 2 = m - 1 - 1 by ring, Real.rpow_sub_one ht (m - 1), Real.rpow_sub_one ht m]
    field_simp
  have ec : ((t ^ (m - 1) : ℝ) : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) =
      ((t ^ (m - 2) : ℝ) : ℂ) * ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e
  dsimp only [Pi.neg_apply]
  rw [hc, show 1 - ((m⁻¹ : ℝ) : ℂ) + 1 + 1 = 1 - ((m⁻¹ : ℝ) : ℂ) + 2 by ring,
    show m - 1 - 1 = m - 2 by ring]
  generalize regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  generalize regularizedHGFun 0 {1 - ((m⁻¹ : ℝ) : ℂ) + 2} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = B
  push_cast
  field_simp
  linear_combination B * ec

/-- The derivative of the second series solution `Y(t) = t 𝐅(1 + 1/m; −t^m/m²)` at `t ≠ 0`. -/
theorem hasDerivAt_ofReal_mul_regularizedHGFun_neg_rpow_div_sq (m : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => (t : ℂ) *
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) -
        ((t ^ m / m : ℝ) : ℂ) *
          regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ))) t := by
  refine ((hasDerivAt_id t).ofReal_comp.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht)).congr_deriv ?_
  have e : t * t ^ (m - 1) = t ^ m := by
    rw [mul_comm, ← Real.rpow_add_one ht]
    ring_nf
  have ec : (t : ℂ) * ((t ^ (m - 1) : ℝ) : ℂ) = ((t ^ m : ℝ) : ℂ) := by exact_mod_cast e
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  simp only [id]
  push_cast
  linear_combination (-A / m) * ec

/-- The second series solution `Y(t) = t 𝐅(1 + 1/m; −t^m/m²)` satisfies `Y′′ = −t^{m−2} Y` for
`m ≠ 0` and `t ≠ 0`, in the form of the derivative of `Y′`. -/
theorem hasDerivAt_deriv_ofReal_mul_regularizedHGFun_neg_rpow_div_sq {m : ℝ} (hm : m ≠ 0)
    {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ =>
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) -
          ((t ^ m / m : ℝ) : ℂ) *
            regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))
      (-((t ^ (m - 2) : ℝ) : ℂ) * ((t : ℂ) *
        regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ)} (-((t ^ m / m ^ 2 : ℝ) : ℂ)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ m / m) (m * t ^ (m - 1) / m) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht)).div_const _
  refine ((hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht).sub (h1.ofReal_comp.mul
    (hasDerivAt_regularizedHGFun_neg_rpow_div_sq m _ ht))).congr_deriv ?_
  have hc := regularizedHGFun_zero_singleton_eq_mul_add_mul (1 + ((m⁻¹ : ℝ) : ℂ))
    (-((t ^ m / m ^ 2 : ℝ) : ℂ))
  have e : t ^ (m - 2) * t = t ^ (m - 1) := by
    rw [← Real.rpow_add_one ht]
    ring_nf
  have ec : ((t ^ (m - 2) : ℝ) : ℂ) * (t : ℂ) = ((t ^ (m - 1) : ℝ) : ℂ) := by exact_mod_cast e
  rw [hc, show 1 + ((m⁻¹ : ℝ) : ℂ) + 1 + 1 = 1 + ((m⁻¹ : ℝ) : ℂ) + 2 by ring]
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 1} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = A
  generalize regularizedHGFun 0 {1 + ((m⁻¹ : ℝ) : ℂ) + 2} (-((t ^ m / m ^ 2 : ℝ) : ℂ)) = B
  push_cast
  field_simp
  linear_combination ((m : ℂ) * ((m : ℂ) + 1) * A - ((t ^ m : ℝ) : ℂ) * B) * ec

end Complex
