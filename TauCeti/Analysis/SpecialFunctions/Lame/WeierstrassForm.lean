/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# Lamé's equation in Weierstrass form

For a period pair `L` with Weierstrass function `℘`, an order `n` and a parameter `B`, Lamé's
equation in Weierstrass form is `Λ′′ = (n(n + 1)℘ + B)Λ`. This file defines its solutions on a set.

## Main definitions

* `PeriodPair.IsLameWeierstrassSolution`: `Λ` solves Lamé's equation in Weierstrass form on a set.

## Main results

* `PeriodPair.IsLameWeierstrassSolution.mono`: a solution on a set is a solution on every subset.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.4, pp. 554–555.
* NIST Digital Library of Mathematical Functions, (29.2.9).
-/

public section

namespace PeriodPair

variable (L : PeriodPair) (n : ℕ) (B : ℂ)

/-- Lamé's equation in Weierstrass form on `U`: `Λ` is differentiable on `U` and
`Λ′′ = (n(n + 1)℘ + B)Λ` at every point of `U` (Whittaker–Watson §23.4; DLMF 29.2.9 with
`B = -g`). -/
def IsLameWeierstrassSolution (Λ : ℂ → ℂ) (U : Set ℂ) : Prop :=
  DifferentiableOn ℂ Λ U ∧ ∀ u ∈ U, deriv (deriv Λ) u = ((n * (n + 1) : ℂ) * ℘[L] u + B) * Λ u

theorem isLameWeierstrassSolution_def {Λ : ℂ → ℂ} {U : Set ℂ} :
    L.IsLameWeierstrassSolution n B Λ U ↔ DifferentiableOn ℂ Λ U ∧
      ∀ u ∈ U, deriv (deriv Λ) u = ((n * (n + 1) : ℂ) * ℘[L] u + B) * Λ u := Iff.rfl

variable {L n B}

/-- A solution of Lamé's equation on `U` is a solution on every subset of `U`. -/
theorem IsLameWeierstrassSolution.mono {Λ : ℂ → ℂ} {U V : Set ℂ}
    (h : L.IsLameWeierstrassSolution n B Λ U) (hVU : V ⊆ U) :
    L.IsLameWeierstrassSolution n B Λ V :=
  ⟨h.1.mono hVU, fun u hu ↦ h.2 u (hVU hu)⟩

end PeriodPair
