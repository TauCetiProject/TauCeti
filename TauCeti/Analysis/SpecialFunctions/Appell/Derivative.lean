/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence

/-!
# Derivatives of the Appell series

On their domains of convergence, and for all complex parameters, the partial derivatives of the
four regularized Appell series are again Appell series, with shifted parameters
(Matsumoto, Thm. 3.8.2, at `k = (1, 0)` and `k = (0, 1)`):

```text
∂ₓ 𝐅₁(α; β, β′; γ; x, y)     = α β 𝐅₁(α + 1; β + 1, β′; γ + 1; x, y)
∂ₓ 𝐅₂(α; β, β′; γ, γ′; x, y) = α β 𝐅₂(α + 1; β + 1, β′; γ + 1, γ′; x, y)
∂ₓ 𝐅₃(α, α′; β, β′; γ; x, y) = α β 𝐅₃(α + 1, α′; β + 1, β′; γ + 1; x, y)
∂ₓ 𝐅₄(α, β; γ, γ′; x, y)     = α β 𝐅₄(α + 1, β + 1; γ + 1, γ′; x, y)
```

and symmetrically in `y`. In regularized form no quotient by `(γ)₁ = γ` appears. The classical
`F₄ = Γ(γ) Γ(γ′) 𝐅₄` satisfies `∂ₓ F₄ = (α β / γ) F₄(α + 1, β + 1; γ + 1, γ′)`, also for all
parameters: at the poles of `Γ` both sides are `0`.

The derivatives in `x` come from termwise differentiation of the absolutely convergent double
series, `Complex.hasDerivAt_tsum_mul_pow_mul_pow_left`, together with the coefficient identities
`Complex.add_one_mul_appellF1Coeff_add_one_left` and their analogues. The derivatives in `y`
follow from them by the exchange of the variables (`Complex.regularizedAppellF1Series_swap` and
its analogues).

## Main results

* `Complex.hasDerivAt_regularizedAppellF1Series_left`,
  `Complex.hasDerivAt_regularizedAppellF1Series_right` and their analogues for `𝐅₂`, `𝐅₃`, `𝐅₄`:
  the derivatives in `x` and in `y` on the domains of convergence.
* `Complex.deriv_regularizedAppellF1Series_left`, `Complex.deriv_regularizedAppellF1Series_right`
  and their analogues: the same formulas for `deriv`.
* `Complex.hasDerivAt_appellF4_left`, `Complex.hasDerivAt_appellF4_right`,
  `Complex.deriv_appellF4_left`, `Complex.deriv_appellF4_right`: the classical form for `F₄`,
  `∂ₓ F₄(α, β; γ, γ′; x, y) = (α β / γ) F₄(α + 1, β + 1; γ + 1, γ′; x, y)`.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.8.2, p. 92.
* NIST *Digital Library of Mathematical Functions*, 16.13.1–16.13.4,
  <https://dlmf.nist.gov/16.13>.
-/

public section

namespace Complex

/-! ### Radii inside the domains -/

/-- A point `(x, y)` of the bidisc stays in it when `x` is replaced by some `z` with
`‖x‖ < ‖z‖`. -/
private theorem exists_norm_lt_mem_appellBidisc {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    ∃ z : ℂ, ‖x‖ < ‖z‖ ∧ (z, y) ∈ appellBidisc := by
  simp only [mem_appellBidisc] at h
  refine ⟨((‖x‖ + 1) / 2 : ℝ), ?_⟩
  rw [mem_appellBidisc, norm_real, Real.norm_of_nonneg (by positivity)]
  exact ⟨by linarith, by linarith, h.2⟩

/-- A point `(x, y)` of the simplex stays in it when `x` is replaced by some `z` with
`‖x‖ < ‖z‖`. -/
private theorem exists_norm_lt_mem_appellSimplex {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    ∃ z : ℂ, ‖x‖ < ‖z‖ ∧ (z, y) ∈ appellSimplex := by
  simp only [mem_appellSimplex] at h
  have hx := norm_nonneg x
  refine ⟨((‖x‖ + 1 - ‖y‖) / 2 : ℝ), ?_⟩
  rw [mem_appellSimplex, norm_real, Real.norm_of_nonneg (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- A point `(x, y)` of `√‖x‖ + √‖y‖ < 1` stays in it when `x` is replaced by some `z` with
`‖x‖ < ‖z‖`. -/
private theorem exists_norm_lt_mem_appellF4Domain {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    ∃ z : ℂ, ‖x‖ < ‖z‖ ∧ (z, y) ∈ appellF4Domain := by
  simp only [mem_appellF4Domain] at h
  have hx := Real.sqrt_nonneg ‖x‖
  set s := (√‖x‖ + 1 - √‖y‖) / 2
  have hs : √‖x‖ < s := by simp only [s]; linarith
  have hs0 : 0 ≤ s := hx.trans hs.le
  refine ⟨(s ^ 2 : ℝ), ?_⟩
  rw [mem_appellF4Domain, norm_real, Real.norm_of_nonneg (by positivity), Real.sqrt_sq hs0]
  refine ⟨?_, by simp only [s]; linarith⟩
  calc ‖x‖ = √‖x‖ ^ 2 := (Real.sq_sqrt (norm_nonneg x)).symm
    _ < s ^ 2 := by gcongr

/-! ### Derivatives in `x` -/

/-- The derivative of the series `𝐅₁` in `x` on the bidisc, for all parameters:
`∂ₓ 𝐅₁(α; β, β′; γ; x, y) = α β 𝐅₁(α + 1; β + 1, β′; γ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF1Series_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasDerivAt (fun s => regularizedAppellF1Series a b b' c s y)
      (a * b * regularizedAppellF1Series (a + 1) (b + 1) b' (c + 1) x y) x := by
  obtain ⟨z, hxz, hz⟩ := exists_norm_lt_mem_appellBidisc h
  have hd := hasDerivAt_tsum_mul_pow_mul_pow_left (summable_norm_appellF1Coeff a b b' c hz) hxz
  simp only [regularizedAppellF1Series_def, ← tsum_mul_left]
  convert hd using 1
  refine tsum_congr fun p => ?_
  rw [add_one_mul_appellF1Coeff_add_one_left]
  ring

/-- The derivative of the series `𝐅₂` in `x` on the simplex, for all parameters:
`∂ₓ 𝐅₂(α; β, β′; γ, γ′; x, y) = α β 𝐅₂(α + 1; β + 1, β′; γ + 1, γ′; x, y)`. -/
theorem hasDerivAt_regularizedAppellF2Series_left (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    HasDerivAt (fun s => regularizedAppellF2Series a b b' c c' s y)
      (a * b * regularizedAppellF2Series (a + 1) (b + 1) b' (c + 1) c' x y) x := by
  obtain ⟨z, hxz, hz⟩ := exists_norm_lt_mem_appellSimplex h
  have hd := hasDerivAt_tsum_mul_pow_mul_pow_left (summable_norm_appellF2Coeff a b b' c c' hz) hxz
  simp only [regularizedAppellF2Series_def, ← tsum_mul_left]
  convert hd using 1
  refine tsum_congr fun p => ?_
  rw [add_one_mul_appellF2Coeff_add_one_left]
  ring

/-- The derivative of the series `𝐅₃` in `x` on the bidisc, for all parameters:
`∂ₓ 𝐅₃(α, α′; β, β′; γ; x, y) = α β 𝐅₃(α + 1, α′; β + 1, β′; γ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF3Series_left (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasDerivAt (fun s => regularizedAppellF3Series a a' b b' c s y)
      (a * b * regularizedAppellF3Series (a + 1) a' (b + 1) b' (c + 1) x y) x := by
  obtain ⟨z, hxz, hz⟩ := exists_norm_lt_mem_appellBidisc h
  have hd := hasDerivAt_tsum_mul_pow_mul_pow_left (summable_norm_appellF3Coeff a a' b b' c hz) hxz
  simp only [regularizedAppellF3Series_def, ← tsum_mul_left]
  convert hd using 1
  refine tsum_congr fun p => ?_
  rw [add_one_mul_appellF3Coeff_add_one_left]
  ring

/-- The derivative of `𝐅₄` in `x` on `√‖x‖ + √‖y‖ < 1`, for all parameters:
`∂ₓ 𝐅₄(α, β; γ, γ′; x, y) = α β 𝐅₄(α + 1, β + 1; γ + 1, γ′; x, y)`. -/
theorem hasDerivAt_regularizedAppellF4_left (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun s => regularizedAppellF4 a b c c' s y)
      (a * b * regularizedAppellF4 (a + 1) (b + 1) (c + 1) c' x y) x := by
  obtain ⟨z, hxz, hz⟩ := exists_norm_lt_mem_appellF4Domain h
  have hd := hasDerivAt_tsum_mul_pow_mul_pow_left (summable_norm_appellF4Coeff a b c c' hz) hxz
  simp only [regularizedAppellF4_def, ← tsum_mul_left]
  convert hd using 1
  refine tsum_congr fun p => ?_
  rw [add_one_mul_appellF4Coeff_add_one_left]
  ring

/-! ### Derivatives in `y` -/

/-- The derivative of the series `𝐅₁` in `y` on the bidisc, for all parameters:
`∂ᵧ 𝐅₁(α; β, β′; γ; x, y) = α β′ 𝐅₁(α + 1; β, β′ + 1; γ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF1Series_right (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasDerivAt (fun t => regularizedAppellF1Series a b b' c x t)
      (a * b' * regularizedAppellF1Series (a + 1) b (b' + 1) (c + 1) x y) y := by
  rw [funext (regularizedAppellF1Series_swap a b b' c x),
    regularizedAppellF1Series_swap (a + 1) b (b' + 1) (c + 1) x y]
  exact hasDerivAt_regularizedAppellF1Series_left a b' b c
    (by rw [mem_appellBidisc] at h ⊢; exact h.symm)

/-- The derivative of the series `𝐅₂` in `y` on the simplex, for all parameters:
`∂ᵧ 𝐅₂(α; β, β′; γ, γ′; x, y) = α β′ 𝐅₂(α + 1; β, β′ + 1; γ, γ′ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF2Series_right (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    HasDerivAt (fun t => regularizedAppellF2Series a b b' c c' x t)
      (a * b' * regularizedAppellF2Series (a + 1) b (b' + 1) c (c' + 1) x y) y := by
  rw [funext (regularizedAppellF2Series_swap a b b' c c' x),
    regularizedAppellF2Series_swap (a + 1) b (b' + 1) c (c' + 1) x y]
  exact hasDerivAt_regularizedAppellF2Series_left a b' b c' c
    (by rw [mem_appellSimplex] at h ⊢; linarith)

/-- The derivative of the series `𝐅₃` in `y` on the bidisc, for all parameters:
`∂ᵧ 𝐅₃(α, α′; β, β′; γ; x, y) = α′ β′ 𝐅₃(α, α′ + 1; β, β′ + 1; γ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF3Series_right (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasDerivAt (fun t => regularizedAppellF3Series a a' b b' c x t)
      (a' * b' * regularizedAppellF3Series a (a' + 1) b (b' + 1) (c + 1) x y) y := by
  rw [funext (regularizedAppellF3Series_swap a a' b b' c x),
    regularizedAppellF3Series_swap a (a' + 1) b (b' + 1) (c + 1) x y]
  exact hasDerivAt_regularizedAppellF3Series_left a' a b' b c
    (by rw [mem_appellBidisc] at h ⊢; exact h.symm)

/-- The derivative of `𝐅₄` in `y` on `√‖x‖ + √‖y‖ < 1`, for all parameters:
`∂ᵧ 𝐅₄(α, β; γ, γ′; x, y) = α β 𝐅₄(α + 1, β + 1; γ, γ′ + 1; x, y)`. -/
theorem hasDerivAt_regularizedAppellF4_right (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun t => regularizedAppellF4 a b c c' x t)
      (a * b * regularizedAppellF4 (a + 1) (b + 1) c (c' + 1) x y) y := by
  rw [funext (regularizedAppellF4_swap a b c c' x),
    regularizedAppellF4_swap (a + 1) (b + 1) c (c' + 1) x y]
  exact hasDerivAt_regularizedAppellF4_left a b c' c
    (by rw [mem_appellF4Domain] at h ⊢; linarith)

/-! ### The formulas for `deriv` -/

/-- `∂ₓ 𝐅₁(α; β, β′; γ; x, y) = α β 𝐅₁(α + 1; β + 1, β′; γ + 1; x, y)` on the bidisc. -/
theorem deriv_regularizedAppellF1Series_left (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    deriv (fun s => regularizedAppellF1Series a b b' c s y) x =
      a * b * regularizedAppellF1Series (a + 1) (b + 1) b' (c + 1) x y :=
  (hasDerivAt_regularizedAppellF1Series_left a b b' c h).deriv

/-- `∂ᵧ 𝐅₁(α; β, β′; γ; x, y) = α β′ 𝐅₁(α + 1; β, β′ + 1; γ + 1; x, y)` on the bidisc. -/
theorem deriv_regularizedAppellF1Series_right (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    deriv (fun t => regularizedAppellF1Series a b b' c x t) y =
      a * b' * regularizedAppellF1Series (a + 1) b (b' + 1) (c + 1) x y :=
  (hasDerivAt_regularizedAppellF1Series_right a b b' c h).deriv

/-- `∂ₓ 𝐅₂(α; β, β′; γ, γ′; x, y) = α β 𝐅₂(α + 1; β + 1, β′; γ + 1, γ′; x, y)` on the
simplex. -/
theorem deriv_regularizedAppellF2Series_left (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    deriv (fun s => regularizedAppellF2Series a b b' c c' s y) x =
      a * b * regularizedAppellF2Series (a + 1) (b + 1) b' (c + 1) c' x y :=
  (hasDerivAt_regularizedAppellF2Series_left a b b' c c' h).deriv

/-- `∂ᵧ 𝐅₂(α; β, β′; γ, γ′; x, y) = α β′ 𝐅₂(α + 1; β, β′ + 1; γ, γ′ + 1; x, y)` on the
simplex. -/
theorem deriv_regularizedAppellF2Series_right (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    deriv (fun t => regularizedAppellF2Series a b b' c c' x t) y =
      a * b' * regularizedAppellF2Series (a + 1) b (b' + 1) c (c' + 1) x y :=
  (hasDerivAt_regularizedAppellF2Series_right a b b' c c' h).deriv

/-- `∂ₓ 𝐅₃(α, α′; β, β′; γ; x, y) = α β 𝐅₃(α + 1, α′; β + 1, β′; γ + 1; x, y)` on the bidisc. -/
theorem deriv_regularizedAppellF3Series_left (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    deriv (fun s => regularizedAppellF3Series a a' b b' c s y) x =
      a * b * regularizedAppellF3Series (a + 1) a' (b + 1) b' (c + 1) x y :=
  (hasDerivAt_regularizedAppellF3Series_left a a' b b' c h).deriv

/-- `∂ᵧ 𝐅₃(α, α′; β, β′; γ; x, y) = α′ β′ 𝐅₃(α, α′ + 1; β, β′ + 1; γ + 1; x, y)` on the
bidisc. -/
theorem deriv_regularizedAppellF3Series_right (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    deriv (fun t => regularizedAppellF3Series a a' b b' c x t) y =
      a' * b' * regularizedAppellF3Series a (a' + 1) b (b' + 1) (c + 1) x y :=
  (hasDerivAt_regularizedAppellF3Series_right a a' b b' c h).deriv

/-- `∂ₓ 𝐅₄(α, β; γ, γ′; x, y) = α β 𝐅₄(α + 1, β + 1; γ + 1, γ′; x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem deriv_regularizedAppellF4_left (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    deriv (fun s => regularizedAppellF4 a b c c' s y) x =
      a * b * regularizedAppellF4 (a + 1) (b + 1) (c + 1) c' x y :=
  (hasDerivAt_regularizedAppellF4_left a b c c' h).deriv

/-- `∂ᵧ 𝐅₄(α, β; γ, γ′; x, y) = α β 𝐅₄(α + 1, β + 1; γ, γ′ + 1; x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem deriv_regularizedAppellF4_right (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    deriv (fun t => regularizedAppellF4 a b c c' x t) y =
      a * b * regularizedAppellF4 (a + 1) (b + 1) c (c' + 1) x y :=
  (hasDerivAt_regularizedAppellF4_right a b c c' h).deriv

/-! ### The classical `F₄` -/

/-- The derivative of the classical `F₄` in `x`, for all parameters:
`∂ₓ F₄(α, β; γ, γ′; x, y) = (α β / γ) F₄(α + 1, β + 1; γ + 1, γ′; x, y)` on
`√‖x‖ + √‖y‖ < 1`. At the poles `γ ∈ {0, −1, −2, …}` of `Γ` both sides are `0`, at `γ = 0`
through `α β / 0 = 0`. -/
theorem hasDerivAt_appellF4_left (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun s => appellF4 a b c c' s y)
      (a * b / c * appellF4 (a + 1) (b + 1) (c + 1) c' x y) x := by
  simp only [appellF4_def]
  convert (hasDerivAt_regularizedAppellF4_left a b c c' h).const_mul (Gamma c * Gamma c') using 1
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Gamma_zero]
  · rw [Gamma_add_one c hc]
    field_simp

/-- The derivative of the classical `F₄` in `y`, for all parameters:
`∂ᵧ F₄(α, β; γ, γ′; x, y) = (α β / γ′) F₄(α + 1, β + 1; γ, γ′ + 1; x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem hasDerivAt_appellF4_right (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    HasDerivAt (fun t => appellF4 a b c c' x t)
      (a * b / c' * appellF4 (a + 1) (b + 1) c (c' + 1) x y) y := by
  simp only [appellF4_def]
  convert (hasDerivAt_regularizedAppellF4_right a b c c' h).const_mul (Gamma c * Gamma c')
    using 1
  rcases eq_or_ne c' 0 with rfl | hc'
  · simp [Gamma_zero]
  · rw [Gamma_add_one c' hc']
    field_simp

/-- `∂ₓ F₄(α, β; γ, γ′; x, y) = (α β / γ) F₄(α + 1, β + 1; γ + 1, γ′; x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem deriv_appellF4_left (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    deriv (fun s => appellF4 a b c c' s y) x =
      a * b / c * appellF4 (a + 1) (b + 1) (c + 1) c' x y :=
  (hasDerivAt_appellF4_left a b c c' h).deriv

/-- `∂ᵧ F₄(α, β; γ, γ′; x, y) = (α β / γ′) F₄(α + 1, β + 1; γ, γ′ + 1; x, y)` on
`√‖x‖ + √‖y‖ < 1`. -/
theorem deriv_appellF4_right (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    deriv (fun t => appellF4 a b c c' x t) y =
      a * b / c' * appellF4 (a + 1) (b + 1) c (c' + 1) x y :=
  (hasDerivAt_appellF4_right a b c c' h).deriv

end Complex
