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
# The differential system of the Appell series `F₃`

For all complex parameters, the regularized Appell series `F = 𝐅₃(α, α′; β, β′; γ; ·, ·)`
satisfies on its domain of convergence `max(‖x‖, ‖y‖) < 1` the two second-order partial
differential equations

```text
x(1 − x) ∂ₓ²F + y ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − α β F = 0,
y(1 − y) ∂ᵧ²F + x ∂ₓ∂ᵧF + (γ − (α′ + β′ + 1)y) ∂ᵧF − α′ β′ F = 0
```

(DLMF 16.14.3). With the Euler operators `ϑₓ = x ∂ₓ` and `ϑᵧ = y ∂ᵧ`, the first equation reads
`(γ + ϑₓ + ϑᵧ) ∂ₓF = (α + ϑₓ)(β + ϑₓ) F`; on coefficients it is the recurrence
`(m + 1)(γ + m + n) c_{m+1,n} = (α + m)(β + m) c_{m,n}`
(`Complex.appellF3Coeff_recurrence_left`), and
`IsOpen.pde_fst_of_eq_tsum_of_recurrence` turns one into the other. The second equation comes in
the same way from the recurrence in `n`. Each equation is linear and homogeneous, so it holds for
the classical series `Γ(γ) 𝐅₃` as well.

The system is also formalized, for the classical series with a regular lower parameter, in
B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/GeneralizedHypergeometric/Appell/Series.lean` (`DLMF.Hypergeometric.appellF3_pde`), by the
same route from the coefficient recurrence.

## Main results

* `Complex.regularizedAppellF3Series_pde_fst`, `Complex.regularizedAppellF3Series_pde_snd`: the
  system of the series `𝐅₃` on the bidisc.
* `Complex.appellF3Series_pde_fst`, `Complex.appellF3Series_pde_snd`: the classical system.

## References

* NIST *Digital Library of Mathematical Functions*, 16.14.3, <https://dlmf.nist.gov/16.14.E3>.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Table 3.1, p. 86.
-/

public section

namespace Complex

/-- The first equation of the system of the series `𝐅₃` (DLMF 16.14.3), on the bidisc
`max(‖x‖, ‖y‖) < 1` and for all parameters:
`x(1 − x) ∂ₓ²F + y ∂ₓ∂ᵧF + (γ − (α + β + 1)x) ∂ₓF − α β F = 0`. -/
theorem regularizedAppellF3Series_pde_fst (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    let F := regularizedAppellF3Series a a' b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x - a * b * F x y = 0 := by
  intro F
  have key := isOpen_appellBidisc.pde_fst_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF3Coeff a a' b b' c hq)
    (fun q _ => regularizedAppellF3Series_def a a' b b' c q.1 q.2)
    (α₀ := a) (α₁ := 1) (α₂ := 0) (β₀ := b) (β₁ := 1) (β₂ := 0) (γ₀ := c) (γ₁ := 1) (γ₂ := 1)
    (fun m n => by linear_combination appellF3Coeff_recurrence_left a a' b b' c m n) h
  linear_combination key

/-- The second equation of the system of the series `𝐅₃` (DLMF 16.14.3), on the bidisc
`max(‖x‖, ‖y‖) < 1` and for all parameters:
`y(1 − y) ∂ᵧ²F + x ∂ₓ∂ᵧF + (γ − (α′ + β′ + 1)y) ∂ᵧF − α′ β′ F = 0`. -/
theorem regularizedAppellF3Series_pde_snd (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    let F := regularizedAppellF3Series a a' b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a' + b' + 1) * y) * deriv (fun t => F x t) y - a' * b' * F x y = 0 := by
  intro F
  have key := isOpen_appellBidisc.pde_snd_of_eq_tsum_of_recurrence
    (fun _ hq => summable_norm_appellF3Coeff a a' b b' c hq)
    (fun q _ => regularizedAppellF3Series_def a a' b b' c q.1 q.2)
    (α₀ := a') (α₁ := 0) (α₂ := 1) (β₀ := b') (β₁ := 0) (β₂ := 1) (γ₀ := c) (γ₁ := 1) (γ₂ := 1)
    (fun m n => by linear_combination appellF3Coeff_recurrence_right a a' b b' c m n) h
  linear_combination key

/-- The first equation for the classical Appell series `F₃` (DLMF 16.14.3).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF3Series_pde_fst (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    let F := appellF3Series a a' b b' c
    x * (1 - x) * deriv (fun s => deriv (fun s' => F s' y) s) x +
        y * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a + b + 1) * x) * deriv (fun s => F s y) x - a * b * F x y = 0 := by
  simp only [appellF3Series_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF3Series_pde_fst a a' b b' c h

/-- The second equation for the classical Appell series `F₃` (DLMF 16.14.3).
At a pole of a lower Gamma factor the series is zero by convention. -/
theorem appellF3Series_pde_snd (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    let F := appellF3Series a a' b b' c
    y * (1 - y) * deriv (fun t => deriv (fun t' => F x t') t) y +
        x * deriv (fun s => deriv (fun t => F s t) y) x +
        (c - (a' + b' + 1) * y) * deriv (fun t => F x t) y - a' * b' * F x y = 0 := by
  simp only [appellF3Series_def, deriv_const_mul_field]
  linear_combination Gamma c * regularizedAppellF3Series_pde_snd a a' b b' c h

end Complex
