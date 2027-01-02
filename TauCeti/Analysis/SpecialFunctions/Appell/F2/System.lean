/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
import TauCeti.Analysis.Complex.DoublePowerSeries
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence

/-!
# The differential system of the Appell series `F₂`

For all complex parameters, the regularized Appell series `F = 𝐅₂(α; β, β′; γ, γ′; ·, ·)`
satisfies on its domain of convergence `‖x‖ + ‖y‖ < 1` the two second-order partial differential
equations

```text
x(1 − x) ∂ₓ²F − xy ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0,
y(1 − y) ∂ᵧ²F − xy ∂ₓ∂ᵧF + (γ′ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0
```

(DLMF 16.14.2). With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, the first equation reads
`(γ + ϑₓ) ∂ₓF = (α + ϑₓ + ϑᵧ)(β + ϑₓ) F`; on coefficients it is the recurrence
`(m + 1)(γ + m) c_{m+1,n} = (α + m + n)(β + m) c_{m,n}`
(`Complex.appellF2Coeff_recurrence_left`), and
`IsOpen.pde_fst_of_eq_tsum_of_recurrence` turns one into the other. The second equation comes in
the same way from the recurrence in `n`. Each equation is linear and homogeneous, so it holds for
the classical series `Γ(γ) Γ(γ′) 𝐅₂` as well.

The system is also formalized, for the classical series with both lower parameters regular, in
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/GeneralizedHypergeometric/Appell/Series.lean` (`DLMF.Hypergeometric.appellF2_pde`), by the
same route from the coefficient recurrence.

## Main results

* `Complex.regularizedAppellF2Series_pde_fst`, `Complex.regularizedAppellF2Series_pde_snd`: the
  system of the series `𝐅₂` on the simplex.
* `Complex.appellF2Series_pde_fst`, `Complex.appellF2Series_pde_snd`: the classical system.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.2, <https://dlmf.nist.gov/16.14.E2>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Table 3.1, p. 86.
-/

public section

namespace Complex

/-- The first equation of the system of the series `𝐅₂` (DLMF 16.14.2), on the simplex
`‖x‖ + ‖y‖ < 1` and for all parameters:
`x(1 − x) ∂ₓ²F − xy ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − β y ∂ᵧF − α β F = 0`. -/
theorem regularizedAppellF2Series_pde_fst (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    let F := regularizedAppellF2Series a b b' c c'
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x -
        x * y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  intro F
  have key := isOpen_appellSimplex.pde_fst_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF2Coeff a b b' c c' hq)
    (fun q _ => regularizedAppellF2Series_def a b b' c c' q.1 q.2)
    (α₀ := a) (α₁ := 1) (α₂ := 1) (β₀ := b) (β₁ := 1) (β₂ := 0) (γ₀ := c) (γ₁ := 1) (γ₂ := 0)
    (fun m n => by linear_combination appellF2Coeff_recurrence_left a b b' c c' m n) h
  linear_combination key

/-- The second equation of the system of the series `𝐅₂` (DLMF 16.14.2), on the simplex
`‖x‖ + ‖y‖ < 1` and for all parameters:
`y(1 − y) ∂ᵧ²F − xy ∂ₓ∂ᵧF + (γ′ − (α + β′ + 1)y) ∂ᵧF − β′ x ∂ₓF − α β′ F = 0`. -/
theorem regularizedAppellF2Series_pde_snd (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    let F := regularizedAppellF2Series a b b' c c'
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y -
        x * y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c' - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  intro F
  have key := isOpen_appellSimplex.pde_snd_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF2Coeff a b b' c c' hq)
    (fun q _ => regularizedAppellF2Series_def a b b' c c' q.1 q.2)
    (α₀ := a) (α₁ := 1) (α₂ := 1) (β₀ := b') (β₁ := 0) (β₂ := 1) (γ₀ := c') (γ₁ := 0) (γ₂ := 1)
    (fun m n => by linear_combination appellF2Coeff_recurrence_right a b b' c c' m n) h
  linear_combination key

/-- The first equation for the classical Appell series `F₂` (DLMF 16.14.2).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF2Series_pde_fst (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    let F := appellF2Series a b b' c c'
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x -
        x * y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        b * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  simp only [appellF2Series_def, deriv_const_mul_field]
  linear_combination (Gamma c * Gamma c') * regularizedAppellF2Series_pde_fst a b b' c c' h

/-- The second equation for the classical Appell series `F₂` (DLMF 16.14.2).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF2Series_pde_snd (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    let F := appellF2Series a b b' c c'
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y -
        x * y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c' - (a + b' + 1) * y) * deriv (fun t => F x t) y -
        b' * x * deriv (fun s => F s y) x - a * b' * F x y = 0 := by
  simp only [appellF2Series_def, deriv_const_mul_field]
  linear_combination (Gamma c * Gamma c') * regularizedAppellF2Series_pde_snd a b b' c c' h

end Complex
