/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# The `q`-expansion coefficients of a finite sum of cusp forms

At a positive strict period `h` of `Γ`, the coefficient `aₙ` is a linear functional on the cusp
forms of weight `k` (`CuspForm.qExpansionCoeffₗ`). So the coefficient `aₙ` of a finite sum of
cusp forms is the sum of their coefficients `aₙ`.

## Main results

* `CuspForm.qExpansion_coeff_sum`: `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §1.2.
-/

public section

open UpperHalfPlane

/-- **The coefficients of a finite sum of cusp forms are the sums of their coefficients**: at a
positive strict period `h`, `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`. -/
theorem CuspForm.qExpansion_coeff_sum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {h : ℝ}
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι)
    (F : ι → CuspForm Γ k) (n : ℕ) :
    (qExpansion h ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion h ⇑(F i)).coeff n := by
  simpa only [CuspForm.qExpansionCoeffₗ_apply] using
    map_sum (CuspForm.qExpansionCoeffₗ hh hΓ k n) F s
