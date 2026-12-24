/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Derivative
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence

/-!
# The differential system of the Appell function `F₄`

For all complex parameters, the regularized Appell function `F = 𝐅₄(α, β; γ, γ′; ·, ·)` satisfies
on its domain of convergence `√‖x‖ + √‖y‖ < 1` the two second-order partial differential equations

```text
x(1 − x) ∂ₓ²F − 2xy ∂ₓ∂ᵧF − y² ∂ᵧ²F + (γ − (α + β + 1)x) ∂ₓF − (α + β + 1) y ∂ᵧF − α β F = 0,
y(1 − y) ∂ᵧ²F − 2xy ∂ₓ∂ᵧF − x² ∂ₓ²F + (γ′ − (α + β + 1)y) ∂ᵧF − (α + β + 1) x ∂ₓF − α β F = 0
```

(DLMF 16.14.4). With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, the first equation reads
`(γ + ϑₓ) ∂ₓF = (β + ϑₓ + ϑᵧ)(α + ϑₓ + ϑᵧ) F`. Both sides are double power series, and the
equality of their coefficients is the recurrence
`(m + 1)(γ + m) c_{m+1,n} = (α + m + n)(β + m + n) c_{m,n}`. In this form there is no division by
`x`, so the points with `x = 0` or `y = 0` need no separate argument. The second equation follows
by exchanging the variables.

The proof follows the pattern of main's `TauCeti.Analysis.SpecialFunctions.Appell.Horn.Systems`:
the termwise Euler operators of `TauCeti.Analysis.Complex.DoublePowerSeries`
(`Complex.eq_tsum_of_eq_affine_mul`, `Complex.summable_norm_of_eq_affine_mul`), which follow
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMFMathlib/Analysis/Complex/BivariateDerivatives.lean`, are applied to the coefficient
recurrence `Complex.appellF4Coeff_recurrence_left`.

The system and the route of its proof (the coefficient recurrence of `F₄` fed into Euler
operators on double power series) are adapted from B. Braams, `lean-DLMF`,
`DLMF/GeneralizedHypergeometric/Appell/Series.lean` (`DLMF.Hypergeometric.appellF4_pde`, with the
recurrence `DLMF.Hypergeometric.appellF4Coeff_recurrence_left`), where they are stated for the
classical `F₄` with both lower parameters regular.

## Main results

* `Complex.regularizedAppellF4_pde_fst`, `Complex.regularizedAppellF4_pde_snd`: the system of
  `𝐅₄`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.4, <https://dlmf.nist.gov/16.14.E4>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Table 3.1, p. 86.
-/

public section

namespace Complex

/-! ### Second derivatives -/

/-- `∂ₓ²𝐅₄(α, β; γ, γ′; x, y)` as a shifted `𝐅₄`. -/
private theorem hasDerivAt_deriv_left_left (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun s => deriv (fun s' => regularizedAppellF4 a b c c' s' y) s)
      (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF4 (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) c' x y)) x := by
  refine ((hasDerivAt_regularizedAppellF4_left (a + 1) (b + 1) (c + 1) c' h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellF4Domain.preimage
    (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds h] with s hs
  exact deriv_regularizedAppellF4_left a b c c' hs

/-- `∂ₓ∂ᵧ𝐅₄(α, β; γ, γ′; x, y)` as a shifted `𝐅₄`. -/
private theorem hasDerivAt_deriv_right_left (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun s => deriv (fun t => regularizedAppellF4 a b c c' s t) y)
      (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF4 (a + 1 + 1) (b + 1 + 1) (c + 1) (c' + 1) x y)) x := by
  refine ((hasDerivAt_regularizedAppellF4_left (a + 1) (b + 1) c (c' + 1) h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellF4Domain.preimage
    (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds h] with s hs
  exact deriv_regularizedAppellF4_right a b c c' hs

/-- `∂ᵧ∂ₓ𝐅₄(α, β; γ, γ′; x, y)` as a shifted `𝐅₄`. -/
private theorem hasDerivAt_deriv_left_right (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun t => deriv (fun s => regularizedAppellF4 a b c c' s t) x)
      (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF4 (a + 1 + 1) (b + 1 + 1) (c + 1) (c' + 1) x y)) y := by
  refine ((hasDerivAt_regularizedAppellF4_right (a + 1) (b + 1) (c + 1) c' h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellF4Domain.preimage
    (by fun_prop : Continuous fun t : ℂ => (x, t))).mem_nhds h] with t ht
  exact deriv_regularizedAppellF4_left a b c c' ht

/-- `∂ᵧ²𝐅₄(α, β; γ, γ′; x, y)` as a shifted `𝐅₄`. -/
private theorem hasDerivAt_deriv_right_right (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun t => deriv (fun t' => regularizedAppellF4 a b c c' x t') t)
      (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF4 (a + 1 + 1) (b + 1 + 1) c (c' + 1 + 1) x y)) y := by
  refine ((hasDerivAt_regularizedAppellF4_right (a + 1) (b + 1) c (c' + 1) h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellF4Domain.preimage
    (by fun_prop : Continuous fun t : ℂ => (x, t))).mem_nhds h] with t ht
  exact deriv_regularizedAppellF4_right a b c c' ht

/-! ### The system -/

/-- The first equation of the system of `𝐅₄` in factored form,
`(γ + ϑₓ) ∂ₓF = (β + ϑₓ + ϑᵧ) L` with `L = (α + ϑₓ + ϑᵧ) F`. -/
private theorem regularizedAppellF4_euler_fst (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    let F := regularizedAppellF4 a b c c'
    let L : ℂ → ℂ → ℂ := fun s t =>
      a * F s t + s * deriv (fun s' => F s' t) s + t * deriv (fun t' => F s t') t
    c * deriv (fun s => F s y) x + x * deriv (fun s => deriv (fun s' => F s' y) s) x =
      b * L x y + x * deriv (fun s => L s y) x + y * deriv (fun t => L x t) y := by
  intro F L
  have hD := isOpen_appellF4Domain
  have hc : ∀ q ∈ appellF4Domain, _ := fun _ hq => summable_norm_appellF4Coeff a b c c' hq
  have hF : ∀ q ∈ appellF4Domain, F q.1 q.2 = _ :=
    fun q _ => regularizedAppellF4_def a b c c' q.1 q.2
  have hL : ∀ q ∈ appellF4Domain, L q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L]; ring) (eq_tsum_of_eq_affine_mul hD hc hF
      (α := a) (β := 1) (γ := 1) (fun _ => rfl) hq))
  have hcL := summable_norm_of_eq_affine_mul hD hc (α := a) (β := 1) (γ := 1) (fun _ => rfl)
  -- the coefficients of `∂ₓF`
  have hcG : ∀ q ∈ appellF4Domain, Summable fun p : ℕ × ℕ =>
      ‖a * b * appellF4Coeff (a + 1) (b + 1) (c + 1) c' p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2‖ :=
    summable_norm_of_eq_affine_mul hD
      (fun _ hq => summable_norm_appellF4Coeff (a + 1) (b + 1) (c + 1) c' hq)
      (α := a * b) (β := 0) (γ := 0) (fun _ => by ring)
  have hG : ∀ q ∈ appellF4Domain, (fun s t => deriv (fun s' => F s' t) s) q.1 q.2 = ∑' p : ℕ × ℕ,
      a * b * appellF4Coeff (a + 1) (b + 1) (c + 1) c' p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2 :=
    fun q hq => (deriv_regularizedAppellF4_left a b c c' hq).trans (by
      rw [regularizedAppellF4_def, ← tsum_mul_left]
      simp only [mul_assoc])
  have h₁ := eq_tsum_of_eq_affine_mul hD hcG
    (f := fun s t => deriv (fun s' => F s' t) s) hG (α := c) (β := 1) (γ := 0) (fun _ => rfl) h
  have h₂ := eq_tsum_of_eq_affine_mul hD hcL hL (α := b) (β := 1) (γ := 1) (fun _ => rfl) h
  simp only [one_mul, zero_mul, add_zero] at h₁ h₂
  rw [h₁, h₂]
  refine tsum_congr fun p => ?_
  rw [← add_one_mul_appellF4Coeff_add_one_left]
  linear_combination x ^ p.1 * y ^ p.2 * appellF4Coeff_recurrence_left a b c c' p.1 p.2

/-- The first equation of the system of `𝐅₄` (DLMF 16.14.4), on `√‖x‖ + √‖y‖ < 1` and for all
parameters:
`x(1 − x) ∂ₓ²F − 2xy ∂ₓ∂ᵧF − y² ∂ᵧ²F + (γ − (α + β + 1)x) ∂ₓF − (α + β + 1) y ∂ᵧF − α β F = 0`. -/
theorem regularizedAppellF4_pde_fst (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    let F := regularizedAppellF4 a b c c'
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x -
        2 * x * y * deriv (fun s => deriv (fun t => F s t) y) x -
        y ^ 2 * deriv (fun t => deriv (fun t' => F x t') t) y +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        (a + b + 1) * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  intro F
  -- the mixed second derivatives agree
  have hc := (hasDerivAt_deriv_left_right a b c c' h).deriv.trans
    (hasDerivAt_deriv_right_left a b c c' h).deriv.symm
  have hxx := (hasDerivAt_deriv_left_left a b c c' h).differentiableAt.hasDerivAt
  have hyx := (hasDerivAt_deriv_right_left a b c c' h).differentiableAt.hasDerivAt
  have hxy := (hasDerivAt_deriv_left_right a b c c' h).differentiableAt.hasDerivAt
  have hyy := (hasDerivAt_deriv_right_right a b c c' h).differentiableAt.hasDerivAt
  have hx := (hasDerivAt_regularizedAppellF4_left a b c c' h).differentiableAt.hasDerivAt
  have hy := (hasDerivAt_regularizedAppellF4_right a b c c' h).differentiableAt.hasDerivAt
  have hLx := ((hx.const_mul a).fun_add ((hasDerivAt_id' x).fun_mul hxx)).fun_add (hyx.const_mul y)
  have hLy := ((hy.const_mul a).fun_add (hxy.const_mul x)).fun_add ((hasDerivAt_id' y).fun_mul hyy)
  have key := regularizedAppellF4_euler_fst a b c c' h
  dsimp only at key
  rw [hLx.deriv, hLy.deriv, hc] at key
  linear_combination key

/-- The second equation of the system of `𝐅₄` (DLMF 16.14.4), on `√‖x‖ + √‖y‖ < 1` and for all
parameters:
`y(1 − y) ∂ᵧ²F − 2xy ∂ₓ∂ᵧF − x² ∂ₓ²F + (γ′ − (α + β + 1)y) ∂ᵧF − (α + β + 1) x ∂ₓF − α β F = 0`. -/
theorem regularizedAppellF4_pde_snd (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    let F := regularizedAppellF4 a b c c'
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y -
        2 * x * y * deriv (fun s => deriv (fun t => F s t) y) x -
        x ^ 2 * deriv (fun s => deriv (fun s' => F s' y) s) x +
        (c' - (a + b + 1) * y) * deriv (fun t => F x t) y -
        (a + b + 1) * x * deriv (fun s => F s y) x - a * b * F x y = 0 := by
  intro F
  have h' : (y, x) ∈ appellF4Domain := by rw [mem_appellF4Domain] at h ⊢; linarith
  have key := regularizedAppellF4_pde_fst a b c' c h'
  simp only [regularizedAppellF4_swap a b c' c] at key
  rw [(hasDerivAt_deriv_left_right a b c c' h).deriv] at key
  rw [(hasDerivAt_deriv_right_left a b c c' h).deriv]
  linear_combination key

end Complex
