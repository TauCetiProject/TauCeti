/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# The `q`-expansion of a finite sum of cusp forms

For any subgroup `Γ` of `GL(2, ℝ)` and a positive strict period `h` of `Γ`, the `q`-expansion of
width `h` is additive on the modular forms of weight `k` (`ModularForm.qExpansionAddHom`), and a
cusp form is a modular form, additively. So the `q`-expansion of a finite sum of cusp forms is the
sum of their `q`-expansions, and its coefficient `aₙ` is the sum of their coefficients `aₙ`. No
determinant condition on `Γ` is needed.

## Main results

* `CuspForm.qExpansion_sum`: the `q`-expansion of `∑ᵢ Fᵢ` is `∑ᵢ` of the `q`-expansions of the `Fᵢ`.
* `CuspForm.qExpansion_coeff_sum`: `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §1.2.
-/

public section

open UpperHalfPlane

/-- **The `q`-expansion of a finite sum of cusp forms is the sum of their `q`-expansions**, at a
positive strict period `h` of any subgroup `Γ`. -/
theorem CuspForm.qExpansion_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k) :
    qExpansion h ⇑(∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion h ⇑(F i) := by
  -- a cusp form is a modular form, additively
  let toModularForm : CuspForm Γ k →+ ModularForm Γ k :=
    AddMonoidHom.mk' ModularFormClass.modularForm fun F G ↦ DFunLike.coe_injective <| by
      simp only [ModularFormClass.coe_modularForm, FunLike.coe_add]
  simpa only [AddMonoidHom.comp_apply, ModularForm.qExpansionAddHom_apply, toModularForm,
    AddMonoidHom.mk'_apply, ModularFormClass.coe_modularForm] using
    map_sum ((ModularForm.qExpansionAddHom hh hΓ k).comp toModularForm) F s

/-- **The coefficients of a finite sum of cusp forms are the sums of their coefficients**: at a
positive strict period `h` of any subgroup `Γ`, `aₙ(∑ᵢ Fᵢ) = ∑ᵢ aₙ(Fᵢ)`. -/
theorem CuspForm.qExpansion_coeff_sum {Γ : Subgroup (GL (Fin 2) ℝ)} {h : ℝ} (hh : 0 < h)
    (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} {ι : Type*} (s : Finset ι) (F : ι → CuspForm Γ k)
    (n : ℕ) :
    (qExpansion h ⇑(∑ i ∈ s, F i)).coeff n = ∑ i ∈ s, (qExpansion h ⇑(F i)).coeff n := by
  rw [qExpansion_sum hh hΓ, map_sum]
