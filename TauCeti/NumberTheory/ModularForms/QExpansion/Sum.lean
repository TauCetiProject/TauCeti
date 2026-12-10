/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The `q`-expansion coefficients of a finite sum of cusp forms

For any subgroup `Γ` of `GL(2, ℝ)` and a positive strict period `h` of `Γ`, the `q`-expansion of
width `h` is additive on the modular forms of weight `k` (`ModularForm.qExpansionAddHom`), and a
cusp form is a modular form. So the coefficient `aₙ` of a finite sum of cusp forms is the sum of
their coefficients `aₙ`. No determinant condition on `Γ` is needed.

## Main results

* `CuspForm.qExpansion_coeff_sum`: `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §1.2.
-/

public section

open UpperHalfPlane

/-- **The coefficients of a finite sum of cusp forms are the sums of their coefficients**: at a
positive strict period `h` of any subgroup `Γ`, `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`. -/
theorem CuspForm.qExpansion_coeff_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k)
    (n : ℕ) :
    (qExpansion h ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion h ⇑(F i)).coeff n :=
  map_sum ((PowerSeries.coeff n).toAddMonoidHom.comp ((ModularForm.qExpansionAddHom hh hΓ k).comp
    (AddMonoidHom.mk' ModularFormClass.modularForm fun _ _ ↦ rfl))) F s
