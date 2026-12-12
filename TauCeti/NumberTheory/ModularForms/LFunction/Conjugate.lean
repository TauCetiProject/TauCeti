/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.ModularForms.Conjugate
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Conjugation of cusp-form L-functions

The involution defining the conjugate cusp form fixes the positive imaginary axis. The Mellin
integral on this axis therefore conjugates both its value and its argument. The same identity
holds for the uncompleted L-function, since the archimedean factor respects conjugation.

## Main results

* `CuspForm.Λ_conj` gives the identity for the completed L-function.
* `CuspForm.L_conj` gives it for the entire L-function.
-/

public section

open Complex UpperHalfPlane MeasureTheory
open scoped ComplexConjugate MatrixGroups Pointwise

namespace CuspForm

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ}

/-- The completed L-function of the conjugate cusp form at `s` is the conjugate of the
completed L-function at `conj s`. -/
@[simp] theorem Λ_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : CuspForm Γ k)
    (s : ℂ) : ModularForm.Λ hk (CuspForm.conj hJ f) s = conj (ModularForm.Λ hk f (conj s)) := by
  rw [Λ_eq_mellin, Λ_eq_mellin, ← TauCeti.mellin_conj]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hpos : 0 < (I * (t : ℂ)).im := by simpa using ht
  simp [ofComplex_apply_of_im_pos hpos, J_smul]

/-- The entire L-function of the conjugate cusp form at `s` is the conjugate of the
L-function at the reflected point `conj s`. -/
@[simp] theorem L_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : CuspForm Γ k)
    (s : ℂ) : ModularForm.L hk (CuspForm.conj hJ f) s = conj (ModularForm.L hk f (conj s)) := by
  by_cases hs : s = 0
  · subst s
    simp [ModularForm.L_apply_zero, (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero,
      (CuspFormClass.zero_at_infty (CuspForm.conj hJ f)).valueAtInfty_eq_zero]
  · rw [ModularForm.L_apply_of_ne_zero hk _ hs, ModularForm.L_apply_of_ne_zero hk _
      (by simpa using hs), Λ_conj, Gammaℂ_conj]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_conj]

end CuspForm
