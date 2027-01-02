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
in the same way from the recurrence in `n`.

The general theorems behind this passage from a coefficient recurrence to a differential equation
are `IsOpen.pde_fst_of_eq_tsum_of_recurrence` and, for the second variable,
`IsOpen.pde_snd_of_eq_tsum_of_recurrence`.

The system and the route of its proof (the coefficient recurrence of `F₄` fed into Euler
operators on double power series) are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/GeneralizedHypergeometric/Appell/Series.lean`
(`DLMF.Hypergeometric.appellF4_pde`, with the recurrence
`DLMF.Hypergeometric.appellF4Coeff_recurrence_left`), where they are stated for the classical
`F₄` with both lower parameters regular.

## Main results

* `Complex.regularizedAppellF4_pde_fst`, `Complex.regularizedAppellF4_pde_snd`: the system of
  `𝐅₄`.
* `Complex.appellF4_pde_fst`, `Complex.appellF4_pde_snd`: the classical system.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.4, <https://dlmf.nist.gov/16.14.E4>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Table 3.1, p. 86.
-/

public section

namespace Complex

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
  have key := isOpen_appellF4Domain.pde_fst_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF4Coeff a b c c' hq)
    (fun q _ => regularizedAppellF4_def a b c c' q.1 q.2)
    (α₀ := a) (α₁ := 1) (α₂ := 1) (β₀ := b) (β₁ := 1) (β₂ := 1) (γ₀ := c) (γ₁ := 1) (γ₂ := 0)
    (fun m n => by linear_combination appellF4Coeff_recurrence_left a b c c' m n) h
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
  have key := isOpen_appellF4Domain.pde_snd_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF4Coeff a b c c' hq)
    (fun q _ => regularizedAppellF4_def a b c c' q.1 q.2)
    (α₀ := a) (α₁ := 1) (α₂ := 1) (β₀ := b) (β₁ := 1) (β₂ := 1) (γ₀ := c') (γ₁ := 0) (γ₂ := 1)
    (fun m n => by linear_combination appellF4Coeff_recurrence_right a b c c' m n) h
  linear_combination key

/-- The first equation for the classical Appell series `F₄` (DLMF 16.14.4).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF4_pde_fst (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    let F := appellF4 a b c c'
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x -
        2 * x * y * deriv (fun s => deriv (fun t => F s t) y) x -
        y ^ 2 * deriv (fun t => deriv (fun t' => F x t') t) y +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x -
        (a + b + 1) * y * deriv (fun t => F x t) y - a * b * F x y = 0 := by
  simp only [appellF4_def, deriv_const_mul_field]
  linear_combination (Gamma c * Gamma c') * regularizedAppellF4_pde_fst a b c c' h

/-- The second equation for the classical Appell series `F₄` (DLMF 16.14.4).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF4_pde_snd (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    let F := appellF4 a b c c'
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y -
        2 * x * y * deriv (fun s => deriv (fun t => F s t) y) x -
        x ^ 2 * deriv (fun s => deriv (fun s' => F s' y) s) x +
        (c' - (a + b + 1) * y) * deriv (fun t => F x t) y -
        (a + b + 1) * x * deriv (fun s => F s y) x - a * b * F x y = 0 := by
  simp only [appellF4_def, deriv_const_mul_field]
  linear_combination (Gamma c * Gamma c') * regularizedAppellF4_pde_snd a b c c' h

end Complex
