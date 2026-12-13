/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# The Appell series as series of Gauss functions

On their domains of absolute convergence, the four regularized Appell double series are single
series of regularized Gauss functions of `x`, obtained by summing over `m` with `n` fixed
(DLMF 16.13, Rao–Lakshminarayanan (7.8)–(7.11)):

```text
𝐅₁(α; β, β′; γ; x, y)     = ∑ₙ (α)ₙ (β′)ₙ / n! yⁿ 𝐅(α + n, β; γ + n; x)
𝐅₂(α; β, β′; γ, γ′; x, y) = ∑ₙ (α)ₙ (β′)ₙ / (Γ(γ′ + n) n!) yⁿ 𝐅(α + n, β; γ; x)
𝐅₃(α, α′; β, β′; γ; x, y) = ∑ₙ (α′)ₙ (β′)ₙ / n! yⁿ 𝐅(α, β; γ + n; x)
𝐅₄(α, β; γ, γ′; x, y)     = ∑ₙ (α)ₙ (β)ₙ / (Γ(γ′ + n) n!) yⁿ 𝐅(α + n, β + n; γ; x)
```

for all complex parameters. When all three index pairs are coupled, the double series is a Gauss
function of `x + y`:
`∑_{m,n} (α)_{m+n} (β)_{m+n} / (Γ(γ + m + n) m! n!) xᵐ yⁿ = 𝐅(α, β; γ; x + y)` for
`‖x‖ + ‖y‖ < 1`.

The Gauss function is Mathlib's `Complex.regularizedGaussHGFun`, the sum of the regularized Gauss
series; every Gauss function above is evaluated at a point of the open unit disk, where this is
the principal branch.

## Main results

* `Complex.hasSum_regularizedAppellF1Series_fibre`,
  `Complex.hasSum_regularizedAppellF2Series_fibre`,
  `Complex.hasSum_regularizedAppellF3Series_fibre`, `Complex.hasSum_regularizedAppellF4_fibre`:
  the expansions in Gauss functions of `x`.
* `Complex.hasSum_coupled_regularizedGaussHGFun`: the coupled series is `𝐅(α, β; γ; x + y)`.

## References

* NIST Digital Library of Mathematical Functions, §16.13, <https://dlmf.nist.gov/16.13>.
* K. S. Rao, V. Lakshminarayanan, *Generalized Hypergeometric Functions*, IOP, 2018, (7.8)–(7.11),
  p. 7-4.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- **The expansion of `𝐅₁` in Gauss functions** (DLMF 16.13): on the bidisc `‖x‖, ‖y‖ < 1`, for
all parameters, `𝐅₁(α; β, β′; γ; x, y) = ∑ₙ (α)ₙ (β′)ₙ / n! yⁿ 𝐅(α + n, β; γ + n; x)`. -/
theorem hasSum_regularizedAppellF1Series_fibre (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' / n ! *
        y ^ n * regularizedGaussHGFun (a + n) b (c + n) x)
      (regularizedAppellF1Series a b b' c x y) := by
  -- sum the absolutely convergent double series over `m` with `n` fixed
  rw [regularizedAppellF1Series_def]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2
    (summable_norm_appellF1Coeff a b b' c h).of_norm.hasSum).prod_fiberwise fun n => ?_
  convert ((hasSum_regularizedGaussHGFun (a + n) b (c + n) (mem_appellBidisc.1 h).1).mul_left
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' / n ! * y ^ n)) using 1
  ext m
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF1Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  ring

/-- **The expansion of `𝐅₂` in Gauss functions** (DLMF 16.13): on the simplex `‖x‖ + ‖y‖ < 1`,
for all parameters,
`𝐅₂(α; β, β′; γ, γ′; x, y) = ∑ₙ (α)ₙ (β′)ₙ / (Γ(γ′ + n) n!) yⁿ 𝐅(α + n, β; γ; x)`. -/
theorem hasSum_regularizedAppellF2Series_fibre (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' *
        (Gamma (c' + n))⁻¹ / n ! * y ^ n * regularizedGaussHGFun (a + n) b c x)
      (regularizedAppellF2Series a b b' c c' x y) := by
  -- sum the absolutely convergent double series over `m` with `n` fixed
  rw [regularizedAppellF2Series_def]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2
    (summable_norm_appellF2Coeff a b b' c c' h).of_norm.hasSum).prod_fiberwise fun n => ?_
  have hx : ‖x‖ < 1 := (mem_appellBidisc.1 (appellSimplex_subset_appellBidisc h)).1
  convert ((hasSum_regularizedGaussHGFun (a + n) b c hx).mul_left
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b' * (Gamma (c' + n))⁻¹ / n ! *
      y ^ n)) using 1
  ext m
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF2Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  ring

/-- **The expansion of `𝐅₃` in Gauss functions** (DLMF 16.13): on the bidisc `‖x‖, ‖y‖ < 1`, for
all parameters, `𝐅₃(α, α′; β, β′; γ; x, y) = ∑ₙ (α′)ₙ (β′)ₙ / n! yⁿ 𝐅(α, β; γ + n; x)`. -/
theorem hasSum_regularizedAppellF3Series_fibre (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' / n ! *
        y ^ n * regularizedGaussHGFun a b (c + n) x)
      (regularizedAppellF3Series a a' b b' c x y) := by
  -- sum the absolutely convergent double series over `m` with `n` fixed
  rw [regularizedAppellF3Series_def]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2
    (summable_norm_appellF3Coeff a a' b b' c h).of_norm.hasSum).prod_fiberwise fun n => ?_
  convert ((hasSum_regularizedGaussHGFun a b (c + n) (mem_appellBidisc.1 h).1).mul_left
    ((ascPochhammer ℂ n).eval a' * (ascPochhammer ℂ n).eval b' / n ! * y ^ n)) using 1
  ext m
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF3Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  ring

/-- **The expansion of `𝐅₄` in Gauss functions** (DLMF 16.13): on the domain
`√‖x‖ + √‖y‖ < 1`, for all parameters,
`𝐅₄(α, β; γ, γ′; x, y) = ∑ₙ (α)ₙ (β)ₙ / (Γ(γ′ + n) n!) yⁿ 𝐅(α + n, β + n; γ; x)`. -/
theorem hasSum_regularizedAppellF4_fibre (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Domain) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        (Gamma (c' + n))⁻¹ / n ! * y ^ n * regularizedGaussHGFun (a + n) (b + n) c x)
      (regularizedAppellF4 a b c c' x y) := by
  have hx : ‖x‖ < 1 :=
    (mem_appellBidisc.1
    (appellSimplex_subset_appellBidisc (appellF4Domain_subset_appellSimplex h))).1
  -- sum the absolutely convergent double series over `m` with `n` fixed
  rw [regularizedAppellF4_def]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2
    (summable_norm_appellF4Coeff a b c c' h).of_norm.hasSum).prod_fiberwise fun n => ?_
  convert ((hasSum_regularizedGaussHGFun (a + n) (b + n) c hx).mul_left
    ((ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b * (Gamma (c' + n))⁻¹ / n ! *
      y ^ n)) using 1
  ext m
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [appellF4Coeff_eq_mul_coeff_regularizedGaussHGFunSeries]
  ring

/-- **The coupled series** (Rao–Lakshminarayanan (7.8)–(7.11)): on the simplex `‖x‖ + ‖y‖ < 1`,
for all parameters,
`∑_{m,n} (α)_{m+n} (β)_{m+n} / (Γ(γ + m + n) m! n!) xᵐ yⁿ = 𝐅(α, β; γ; x + y)`. -/
theorem hasSum_coupled_regularizedGaussHGFun (a b c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    HasSum (fun p : ℕ × ℕ => (ascPochhammer ℂ (p.1 + p.2)).eval a *
        (ascPochhammer ℂ (p.1 + p.2)).eval b * (Gamma (c + (p.1 + p.2 : ℕ)))⁻¹ /
          (p.1 ! * p.2 ! : ℂ) * x ^ p.1 * y ^ p.2)
      (regularizedGaussHGFun a b c (x + y)) := by
  convert hasSum_choose_mul_coeff_regularizedGaussHGFunSeries a b c (u := x) (z := y)
    (mem_appellSimplex.1 h) using 1
  ext p
  have hm : (p.1 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.1.factorial_ne_zero
  have hn : (p.2 ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.2.factorial_ne_zero
  rw [coeff_regularizedGaussHGFunSeries, Nat.cast_add_choose, div_eq_mul_inv _ (_ * Gamma _),
    mul_inv]
  -- `Γ(γ + m + n)` may vanish: treat its inverse as an opaque factor
  generalize (Gamma (c + ((p.1 + p.2 : ℕ) : ℂ)))⁻¹ = G
  field_simp

end Complex
