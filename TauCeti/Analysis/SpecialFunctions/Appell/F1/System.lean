/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.Derivative
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence

/-!
# The differential system of the Appell function `F₁`

For all complex parameters, the principal branch `F = 𝐅₁(α; β, β′; γ; ·, ·)` of the regularized
Appell function satisfies on its principal domain `Complex.appellDomain1` the three partial
differential equations

```text
x(1 − x) ∂ₓ²F + y(1 − x) ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0,
y(1 − y) ∂ᵧ²F + x(1 − y) ∂ₓ∂ᵧF + (γ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0,
(x − y) ∂ₓ∂ᵧF − β′ ∂ₓF + β ∂ᵧF = 0
```

The first two are DLMF 16.14.1; the third is in Matsumoto, Def. 3.5.1 and Table 3.1. Each
equation is linear and homogeneous, so it holds for `F₁ = Γ(γ) 𝐅₁` as well. The third equation
follows from the first two when `α + 1 − γ ≠ 0`, but not in general (Matsumoto,
Remark 3.5.5(1)), so it is proved separately.

With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, the first equation reads
`(γ + ϑₓ + ϑᵧ) ∂ₓF = (α + ϑₓ + ϑᵧ)(β + ϑₓ) F` and the third `(β + ϑₓ) ∂ᵧF = (β′ + ϑᵧ) ∂ₓF`. On
the bidisc `F` is a double power series, and the equality of the coefficients of both sides is the
recurrence `(m + 1)(γ + m + n) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`
(`Complex.appellF1Coeff_recurrence_left`), respectively
`(n + 1)(β + m) c_{m,n+1} = (m + 1)(β′ + n) c_{m+1,n}`
(`Complex.appellF1Coeff_recurrence_mixed`). The termwise Euler operators of
`TauCeti.Analysis.Complex.DoublePowerSeries` (`Complex.eq_tsum_of_eq_affine_mul`) turn these
into the equations on the bidisc. On `appellDomain1` the derivatives of `F` are shifted copies of
`F` (`Complex.deriv_regularizedAppellF1_left`), so the left side of each equation is an analytic
function on `appellDomain1` that vanishes on the simplex, hence everywhere by uniqueness of
continuation (`Complex.IsAppellContinuation.eqOn_appellDomain1`). The second equation is the first
after exchanging the variables (`Complex.regularizedAppellF1_swap`).

The proof on the bidisc follows the pattern of
`TauCeti.Analysis.SpecialFunctions.Appell.F4.System`. The first two equations, for the classical
series on the bidisc, are also formalized in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), directory `DLMF/GeneralizedHypergeometric/Appell/`.

## Main results

* `Complex.regularizedAppellF1_pde_fst`, `Complex.regularizedAppellF1_pde_snd`,
  `Complex.regularizedAppellF1_pde_mixed`: the system of `𝐅₁` on `appellDomain1`.
* `Complex.appellF1_pde_fst`, `Complex.appellF1_pde_snd`, `Complex.appellF1_pde_mixed`: the system
  of `F₁` on `appellDomain1`.
* `Complex.deriv_deriv_regularizedAppellF1_comm` and `Complex.deriv_deriv_appellF1_comm`
  give equality of the mixed partial derivatives.

Outside `appellDomain1` the functions are zero by convention. Their first and second partial
derivatives vanish there as well, so the equations hold for all arguments.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.1, <https://dlmf.nist.gov/16.14.E1>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Def. 3.5.1 and Table 3.1, pp. 85–86, and
  Remark 3.5.5, p. 87.
-/

public section

namespace Complex

/-! ### Second derivatives -/

/-- `∂ₓ²𝐅₁(α; β, β′; γ; x, y)` as a shifted `𝐅₁`. -/
private theorem hasDerivAt_deriv_left_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun s => deriv (fun s' => regularizedAppellF1 a b b' c s' y) s)
      (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF1 (a + 1 + 1) (b + 1 + 1) b' (c + 1 + 1) x y)) x := by
  refine ((hasDerivAt_regularizedAppellF1_left (a + 1) (b + 1) b' (c + 1) h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellDomain1.preimage
    (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds h] with s hs
  exact deriv_regularizedAppellF1_left a b b' c hs

/-- `∂ₓ∂ᵧ𝐅₁(α; β, β′; γ; x, y)` as a shifted `𝐅₁`. -/
private theorem hasDerivAt_deriv_right_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun s => deriv (fun t => regularizedAppellF1 a b b' c s t) y)
      (a * b' * ((a + 1) * b *
        regularizedAppellF1 (a + 1 + 1) (b + 1) (b' + 1) (c + 1 + 1) x y)) x := by
  refine ((hasDerivAt_regularizedAppellF1_left (a + 1) b (b' + 1) (c + 1) h).const_mul
    (a * b')).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellDomain1.preimage
    (by fun_prop : Continuous fun s : ℂ => (s, y))).mem_nhds h] with s hs
  exact deriv_regularizedAppellF1_right a b b' c hs

/-- `∂ᵧ∂ₓ𝐅₁(α; β, β′; γ; x, y)` as a shifted `𝐅₁`. -/
private theorem hasDerivAt_deriv_left_right (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellDomain1) :
    HasDerivAt (fun t => deriv (fun s => regularizedAppellF1 a b b' c s t) x)
      (a * b * ((a + 1) * b' *
        regularizedAppellF1 (a + 1 + 1) (b + 1) (b' + 1) (c + 1 + 1) x y)) y := by
  refine ((hasDerivAt_regularizedAppellF1_right (a + 1) (b + 1) b' (c + 1) h).const_mul
    (a * b)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_appellDomain1.preimage
    (by fun_prop : Continuous fun t : ℂ => (x, t))).mem_nhds h] with t ht
  exact deriv_regularizedAppellF1_left a b b' c ht

/-- Off `appellDomain1`, `∂ₓ𝐅₁ = 0`. -/
private theorem deriv_left_eq_zero_of_notMem (a b b' c s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun s' => regularizedAppellF1 a b b' c s' t) s = 0 :=
  deriv_fst_eq_zero_of_notMem_appellDomain1
    (fun _ _ => regularizedAppellF1_of_notMem_appellDomain1) s t h

/-- Off `appellDomain1`, `∂ᵧ𝐅₁ = 0`. -/
private theorem deriv_right_eq_zero_of_notMem (a b b' c s t : ℂ) (h : (s, t) ∉ appellDomain1) :
    deriv (fun t' => regularizedAppellF1 a b b' c s t') t = 0 :=
  deriv_snd_eq_zero_of_notMem_appellDomain1
    (fun _ _ => regularizedAppellF1_of_notMem_appellDomain1) s t h

/-- The mixed second derivatives of the principal branch agree: `∂ₓ∂ᵧ𝐅₁ = ∂ᵧ∂ₓ𝐅₁`, for all
parameters and all `x` and `y`. Off `appellDomain1` both are `0`, because `𝐅₁` is `0` there by
convention. -/
theorem deriv_deriv_regularizedAppellF1_comm (a b b' c x y : ℂ) :
    deriv (fun s => deriv (fun t => regularizedAppellF1 a b b' c s t) y) x =
      deriv (fun t => deriv (fun s => regularizedAppellF1 a b b' c s t) x) y := by
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · rw [deriv_fst_eq_zero_of_notMem_appellDomain1 (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_snd_eq_zero_of_notMem_appellDomain1 (deriv_left_eq_zero_of_notMem a b b' c) x y h]
  rw [(hasDerivAt_deriv_left_right a b b' c h).deriv,
    (hasDerivAt_deriv_right_left a b b' c h).deriv]
  ring

/-! ### The equations on the bidisc -/

/-- `𝐅₁` is the sum of its double power series on the bidisc. -/
private theorem regularizedAppellF1_eq_tsum (a b b' c : ℂ) :
    ∀ q ∈ appellBidisc, regularizedAppellF1 a b b' c q.1 q.2 =
      ∑' p : ℕ × ℕ, appellF1Coeff a b b' c p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2 :=
  fun q hq => (regularizedAppellF1_eq_series a b b' c hq).trans
    (regularizedAppellF1Series_def a b b' c q.1 q.2)

/-- On the bidisc, a multiple `k 𝐅₁` with shifted parameters is the sum of its double power series
with coefficients `k c_{m,n}`. -/
private theorem summable_and_eq_tsum_const_mul (k a b b' c : ℂ) :
    (∀ q ∈ appellBidisc, Summable fun p : ℕ × ℕ =>
      ‖k * appellF1Coeff a b b' c p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2‖) ∧
    ∀ q ∈ appellBidisc, k * regularizedAppellF1 a b b' c q.1 q.2 =
      ∑' p : ℕ × ℕ, k * appellF1Coeff a b b' c p.1 p.2 * q.1 ^ p.1 * q.2 ^ p.2 := by
  refine ⟨summable_norm_of_eq_affine_mul isOpen_appellBidisc
    (fun _ hq => summable_norm_appellF1Coeff a b b' c hq) (α := k) (β := 0) (γ := 0)
    (fun _ => by ring), fun q hq => ?_⟩
  rw [regularizedAppellF1_eq_tsum a b b' c q hq, ← tsum_mul_left]
  simp only [mul_assoc]

/-- The first equation of the system of `𝐅₁` on the bidisc, in the factored form
`(γ + ϑₓ + ϑᵧ) ∂ₓF = (α + ϑₓ + ϑᵧ) L` with `L = (β + ϑₓ) F`. -/
private theorem regularizedAppellF1_euler_fst (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    let F := regularizedAppellF1 a b b' c
    let G : ℂ → ℂ → ℂ := fun s t => deriv (fun s' => F s' t) s
    let L : ℂ → ℂ → ℂ := fun s t => b * F s t + s * G s t
    c * G x y + x * deriv (fun s => G s y) x + y * deriv (fun t => G x t) y =
      a * L x y + x * deriv (fun s => L s y) x + y * deriv (fun t => L x t) y := by
  intro F G L
  have hD := isOpen_appellBidisc
  have hc : ∀ q ∈ appellBidisc, _ := fun _ hq => summable_norm_appellF1Coeff a b b' c hq
  have hF := regularizedAppellF1_eq_tsum a b b' c
  have hL : ∀ q ∈ appellBidisc, L q.1 q.2 = _ := fun q hq =>
    (Eq.trans (by simp only [L, G]; ring) (eq_tsum_of_eq_affine_mul hD hc hF
      (α := b) (β := 1) (γ := 0) (fun _ => rfl) hq))
  have hcL := summable_norm_of_eq_affine_mul hD hc (α := b) (β := 1) (γ := 0) (fun _ => rfl)
  obtain ⟨hcG, hG'⟩ := summable_and_eq_tsum_const_mul (a * b) (a + 1) (b + 1) b' (c + 1)
  have hG : ∀ q ∈ appellBidisc, G q.1 q.2 = _ := fun q hq =>
    (deriv_regularizedAppellF1_left a b b' c (appellBidisc_subset_appellDomain1 hq)).trans
      (hG' q hq)
  have h₁ := eq_tsum_of_eq_affine_mul hD hcG hG (α := c) (β := 1) (γ := 1) (fun _ => rfl) h
  have h₂ := eq_tsum_of_eq_affine_mul hD hcL hL (α := a) (β := 1) (γ := 1) (fun _ => rfl) h
  simp only [one_mul] at h₁ h₂
  rw [h₁, h₂]
  refine tsum_congr fun p => ?_
  linear_combination x ^ p.1 * y ^ p.2 * (appellF1Coeff_recurrence_left a b b' c p.1 p.2 -
    (c + p.1 + p.2) * add_one_mul_appellF1Coeff_add_one_left a b b' c p.1 p.2)

/-- The third equation of the system of `𝐅₁` on the bidisc, in the factored form
`(β + ϑₓ) ∂ᵧF = (β′ + ϑᵧ) ∂ₓF`. -/
private theorem regularizedAppellF1_euler_mixed (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    let F := regularizedAppellF1 a b b' c
    let G : ℂ → ℂ → ℂ := fun s t => deriv (fun s' => F s' t) s
    let H : ℂ → ℂ → ℂ := fun s t => deriv (fun t' => F s t') t
    b * H x y + x * deriv (fun s => H s y) x = b' * G x y + y * deriv (fun t => G x t) y := by
  intro F G H
  have hD := isOpen_appellBidisc
  obtain ⟨hcG, hG'⟩ := summable_and_eq_tsum_const_mul (a * b) (a + 1) (b + 1) b' (c + 1)
  have hG : ∀ q ∈ appellBidisc, G q.1 q.2 = _ := fun q hq =>
    (deriv_regularizedAppellF1_left a b b' c (appellBidisc_subset_appellDomain1 hq)).trans
      (hG' q hq)
  obtain ⟨hcH, hH'⟩ := summable_and_eq_tsum_const_mul (a * b') (a + 1) b (b' + 1) (c + 1)
  have hH : ∀ q ∈ appellBidisc, H q.1 q.2 = _ := fun q hq =>
    (deriv_regularizedAppellF1_right a b b' c (appellBidisc_subset_appellDomain1 hq)).trans
      (hH' q hq)
  have h₁ := eq_tsum_of_eq_affine_mul hD hcH hH (α := b) (β := 1) (γ := 0) (fun _ => rfl) h
  have h₂ := eq_tsum_of_eq_affine_mul hD hcG hG (α := b') (β := 0) (γ := 1) (fun _ => rfl) h
  simp only [one_mul, zero_mul, add_zero] at h₁ h₂
  rw [h₁, h₂]
  refine tsum_congr fun p => ?_
  have hl := add_one_mul_appellF1Coeff_add_one_left a b b' c p.1 p.2
  have hr := add_one_mul_appellF1Coeff_add_one_right a b b' c p.1 p.2
  linear_combination x ^ p.1 * y ^ p.2 * (appellF1Coeff_recurrence_mixed a b b' c p.1 p.2 -
    (b + p.1) * hr + (b' + p.2) * hl)

/-! ### Extension to the principal domain -/

/-- A function analytic on `appellDomain1` that vanishes on the simplex vanishes on
`appellDomain1`. -/
private theorem eqOn_zero_appellDomain1 {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f appellDomain1)
    (h : Set.EqOn f 0 appellSimplex) : Set.EqOn f 0 appellDomain1 :=
  IsAppellContinuation.eqOn_appellDomain1 (s := 0) ⟨hf, h⟩ ⟨analyticOnNhd_const, fun _ _ => rfl⟩

attribute [local fun_prop] analyticAt_fst analyticAt_snd

/-! ### The system -/

/-- The first equation of the system of `𝐅₁` (DLMF 16.14.1), for all parameters:
`x(1 − x) ∂ₓ²F + y(1 − x) ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0`.
Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_fst (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * (1 - x) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  intro F
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · simp only [F,
      deriv_fst_eq_zero_of_notMem_appellDomain1 (deriv_left_eq_zero_of_notMem a b b' c) x y h,
      deriv_fst_eq_zero_of_notMem_appellDomain1 (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_left_eq_zero_of_notMem a b b' c x y h, deriv_right_eq_zero_of_notMem a b b' c x y h,
      regularizedAppellF1_of_notMem_appellDomain1 h, mul_zero, sub_zero, add_zero]
  -- The left side, with the derivatives written as shifted copies of `F`.
  let P : ℂ × ℂ → ℂ := fun q =>
    q.1 * (1 - q.1) * (a * b * ((a + 1) * (b + 1) *
        regularizedAppellF1 (a + 1 + 1) (b + 1 + 1) b' (c + 1 + 1) q.1 q.2)) +
      q.2 * (1 - q.1) * (a * b' * ((a + 1) * b *
        regularizedAppellF1 (a + 1 + 1) (b + 1) (b' + 1) (c + 1 + 1) q.1 q.2)) +
      (c - (a + b + 1) * q.1) * (a * b * regularizedAppellF1 (a + 1) (b + 1) b' (c + 1) q.1 q.2) -
      b * q.2 * (a * b' * regularizedAppellF1 (a + 1) b (b' + 1) (c + 1) q.1 q.2) -
      a * b * F q.1 q.2
  have hP : ∀ q ∈ appellDomain1,
      q.1 * (1 - q.1) * deriv (fun s => deriv (fun s' => F s' q.2) s) q.1 +
        q.2 * (1 - q.1) * deriv (fun s => deriv (fun t => F s t) q.2) q.1 +
        (c - (a + b + 1) * q.1) * deriv (fun s => F s q.2) q.1 -
        b * q.2 * deriv (fun t => F q.1 t) q.2 - a * b * F q.1 q.2 = P q := fun q hq => by
    rw [(hasDerivAt_deriv_left_left a b b' c hq).deriv,
      (hasDerivAt_deriv_right_left a b b' c hq).deriv,
      deriv_regularizedAppellF1_left a b b' c hq, deriv_regularizedAppellF1_right a b b' c hq]
  rw [hP (x, y) h]
  refine eqOn_zero_appellDomain1 (f := P) (fun q hq => ?_) (fun q hq => ?_) h
  · have := fun a b b' c => (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd q hq
    fun_prop
  -- On the bidisc, the left side vanishes by the factored form.
  have hq' := appellSimplex_subset_appellBidisc hq
  have hq := appellBidisc_subset_appellDomain1 hq'
  rw [← hP q hq]
  have hxx := (hasDerivAt_deriv_left_left a b b' c hq).differentiableAt.hasDerivAt
  have hyx := (hasDerivAt_deriv_left_right a b b' c hq).differentiableAt.hasDerivAt
  have hx := (hasDerivAt_regularizedAppellF1_left a b b' c hq).differentiableAt.hasDerivAt
  have hy := (hasDerivAt_regularizedAppellF1_right a b b' c hq).differentiableAt.hasDerivAt
  have hLx := (hx.const_mul b).fun_add ((hasDerivAt_id' q.1).fun_mul hxx)
  have hLy := (hy.const_mul b).fun_add (hyx.const_mul q.1)
  have key := regularizedAppellF1_euler_fst a b b' c hq'
  dsimp only at key
  rw [hLx.deriv, hLy.deriv, ← deriv_deriv_regularizedAppellF1_comm a b b' c q.1 q.2] at key
  simp only [Pi.zero_apply]
  linear_combination key

/-- The third equation of the system of `𝐅₁`, for all parameters:
`(x − y) ∂ₓ∂ᵧF − β′ ∂ₓF + β ∂ᵧF = 0`. Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_mixed (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    (x - y) * deriv (fun s => deriv (fun t => F s t) y) x - b' * deriv (fun s => F s y) x +
        b * deriv (fun t => F x t) y = 0 := by
  intro F
  by_cases h : (x, y) ∈ appellDomain1
  swap
  · simp only [F,
      deriv_fst_eq_zero_of_notMem_appellDomain1 (deriv_right_eq_zero_of_notMem a b b' c) x y h,
      deriv_left_eq_zero_of_notMem a b b' c x y h, deriv_right_eq_zero_of_notMem a b b' c x y h,
      mul_zero, sub_zero, add_zero]
  -- The left side, with the derivatives written as shifted copies of `F`.
  let P : ℂ × ℂ → ℂ := fun q =>
    (q.1 - q.2) * (a * b' * ((a + 1) * b *
        regularizedAppellF1 (a + 1 + 1) (b + 1) (b' + 1) (c + 1 + 1) q.1 q.2)) -
      b' * (a * b * regularizedAppellF1 (a + 1) (b + 1) b' (c + 1) q.1 q.2) +
      b * (a * b' * regularizedAppellF1 (a + 1) b (b' + 1) (c + 1) q.1 q.2)
  have hP : ∀ q ∈ appellDomain1,
      (q.1 - q.2) * deriv (fun s => deriv (fun t => F s t) q.2) q.1 -
        b' * deriv (fun s => F s q.2) q.1 + b * deriv (fun t => F q.1 t) q.2 = P q :=
    fun q hq => by
      rw [(hasDerivAt_deriv_right_left a b b' c hq).deriv,
        deriv_regularizedAppellF1_left a b b' c hq, deriv_regularizedAppellF1_right a b b' c hq]
  rw [hP (x, y) h]
  refine eqOn_zero_appellDomain1 (f := P) (fun q hq => ?_) (fun q hq => ?_) h
  · have := fun a b b' c => (isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd q hq
    fun_prop
  -- On the bidisc, the left side vanishes by the factored form.
  have hq' := appellSimplex_subset_appellBidisc hq
  have hq := appellBidisc_subset_appellDomain1 hq'
  rw [← hP q hq]
  have key := regularizedAppellF1_euler_mixed a b b' c hq'
  dsimp only at key
  rw [← deriv_deriv_regularizedAppellF1_comm a b b' c q.1 q.2] at key
  simp only [Pi.zero_apply]
  linear_combination key

/-- The second equation of the system of `𝐅₁` (DLMF 16.14.1), for all parameters:
`y(1 − y) ∂ᵧ²F + x(1 − y) ∂ₓ∂ᵧF + (γ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0`.
Off `appellDomain1` every term is `0` by convention. -/
theorem regularizedAppellF1_pde_snd (a b b' c x y : ℂ) :
    let F := regularizedAppellF1 a b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * (1 - y) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  intro _
  have key := regularizedAppellF1_pde_fst a b' b c y x
  simp only [regularizedAppellF1_swap a b' b c] at key
  rwa [← deriv_deriv_regularizedAppellF1_comm a b b' c x y] at key

/-! ### The classical `F₁` -/

/-- The mixed second derivatives of the classical `F₁` agree for all parameters and arguments. -/
theorem deriv_deriv_appellF1_comm (a b b' c x y : ℂ) :
    deriv (fun s => deriv (fun t => appellF1 a b b' c s t) y) x =
      deriv (fun t => deriv (fun s => appellF1 a b b' c s t) x) y := by
  simp only [appellF1_def, deriv_const_mul_field, deriv_deriv_regularizedAppellF1_comm]

/-- The first equation of the system of the classical `F₁` (DLMF 16.14.1). It is trivial off
`appellDomain1` and for `γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_fst (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * (1 - x) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_fst a b b' c x y

/-- The second equation of the system of the classical `F₁` (DLMF 16.14.1). It is trivial off
`appellDomain1` and for `γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_snd (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * (1 - y) * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_snd a b b' c x y

/-- The third equation of the system of the classical `F₁`:
`(x − y) ∂ₓ∂ᵧF₁ − β′ ∂ₓF₁ + β ∂ᵧF₁ = 0`. It is trivial off `appellDomain1` and for
`γ ∈ {0, −1, −2, …}`, since there `appellF1` is `0` by convention. -/
theorem appellF1_pde_mixed (a b b' c x y : ℂ) :
    let F := appellF1 a b b' c
    (x - y) * deriv (fun s => deriv (fun t => F s t) y) x - b' * deriv (fun s => F s y) x +
        b * deriv (fun t => F x t) y = 0 := by
  simp only [appellF1_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF1_pde_mixed a b b' c x y

end Complex
