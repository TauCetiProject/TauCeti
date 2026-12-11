/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
public import TauCeti.NumberTheory.ModularForms.WeakForm
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.DivisionValues
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted

/-!
# The division values of `℘` and `℘'` are weak forms

For `b ∈ ℤ²`, the division values `z ↦ ℘((b₀ z + b₁) / N; ℤ z + ℤ)` and
`z ↦ ℘'((b₀ z + b₁) / N; ℤ z + ℤ)` are `N²` and `-2 N³` times the Eisenstein series of level `N`
of weight `2` and `3` in the residue class of `b`
(`TauCeti.EisensteinSeries.weightedG2_single_apply`,
`TauCeti.EisensteinSeries.derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries`). Modular
forms are weak forms, so both division values are weak forms for `Γ(N)`. For `℘`, the series is
indexed by the least nonnegative residues of `b`, which give the same division value
(`TauCeti.EisensteinSeries.weierstrassP_periodPair_div_eq_val`).

## Main results

* `TauCeti.EisensteinSeries.isWeakForm_weierstrassP_periodPair_div`: the division values of `℘`
  are weak forms of weight `2` for `Γ(N)`.
* `TauCeti.EisensteinSeries.isWeakForm_derivWeierstrassP_periodPair_div`: the division values of
  `℘'` are weak forms of weight `3` for `Γ(N)`.
-/

public section

open CongruenceSubgroup PeriodPair UpperHalfPlane

namespace TauCeti.EisensteinSeries

variable {N : ℕ}

/-- **The division values of `℘` are weak forms.** For `b ∈ ℤ²`, the function
`z ↦ ℘((b₀ z + b₁) / N; ℤ z + ℤ)` is a weak form of weight `2` for `Γ(N)`: it is `N²` times the
weight-two Eisenstein series of the residue class of `b`. -/
theorem isWeakForm_weierstrassP_periodPair_div (b : Fin 2 → ℤ) :
    IsWeakForm (Gamma N) 2 fun z : ℍ ↦ ℘[z.periodPair] (((b 0 : ℂ) * z + b 1) / N) := by
  obtain rfl | _ := eq_zero_or_neZero N
  · convert isWeakForm_zero (Γ := Gamma 0) (k := 2) using 1
    ext z
    simp [weierstrassP_zero]
  convert (ModularFormClass.isWeakForm (Γ := Gamma N)
    (weightedG2MF (Pi.single (((↑) : ℤ → ZMod N) ∘ b) (1 : ℂ)))).smul ((N : ℂ) ^ 2) using 1
  ext z
  rw [Pi.smul_apply, smul_eq_mul, coe_weightedG2MF, weightedG2_single_apply,
    mul_inv_cancel_left₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))),
    weierstrassP_periodPair_div_eq_val, Function.comp_apply, Function.comp_apply]

/-- **The division values of `℘'` are weak forms.** For `b ∈ ℤ²`, the function
`z ↦ ℘'((b₀ z + b₁) / N; ℤ z + ℤ)` is a weak form of weight `3` for `Γ(N)`: it is `-2 N³` times
the weight-three Eisenstein series of the residue class of `b`. -/
theorem isWeakForm_derivWeierstrassP_periodPair_div (b : Fin 2 → ℤ) :
    IsWeakForm (Gamma N) 3 fun z : ℍ ↦ ℘'[z.periodPair] (((b 0 : ℂ) * z + b 1) / N) := by
  obtain rfl | _ := eq_zero_or_neZero N
  · convert isWeakForm_zero (Γ := Gamma 0) (k := 3) using 1
    ext z
    simp [derivWeierstrassP_zero]
  convert (ModularFormClass.isWeakForm (Γ := Gamma N)
    (weightedEisensteinSeriesMF (Pi.single (((↑) : ℤ → ZMod N) ∘ b) 1)
      (le_refl (3 : ℤ)))).smul (-2 * (N : ℂ) ^ 3) using 1
  ext z
  rw [Pi.smul_apply, smul_eq_mul, coe_weightedEisensteinSeriesMF,
    ← derivWeierstrassP_periodPair_div_eq_weightedEisensteinSeries]

end TauCeti.EisensteinSeries
