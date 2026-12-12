/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.LSeries.AbstractFuncEq.Conjugate
import TauCeti.NumberTheory.ModularForms.ResToImagAxis

/-!
# Conjugation of modular-form L-functions

The restriction of the conjugate form to the positive imaginary axis is the conjugate of the
original restriction (`UpperHalfPlane.resToImagAxis_slash_J`). Mathlib's `CuspForm.Λ_eq_mellin`
identifies the completed cusp-form L-function with its Mellin integral, and `TauCeti.mellin_conj`
conjugates the value and argument of that integral. For general modular forms,
`WeakFEPair.Λ_eq_conj_of_eqOn` applies the same Mellin identity to the modified integrand and
conjugates both polar corrections. In particular the values at zero and the weight are included.

## Main results

* `ModularForm.Λ_conj` and `ModularForm.L_conj` give conjugation of both L-functions.
* `HeckeRing.GL2.Newform.L_conj_central_eq_zero_iff` pairs the zeros at the center.
-/

public section

open Complex UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Pointwise

namespace ModularForm

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ}

/-- Bundling a modular form preserves its weak functional-equation pair. -/
@[simp] theorem weakFEPair_modularForm {F : Type*} [FunLike F ℍ ℂ] [ModularFormClass F Γ k]
    (hk : 0 < k) (f : F) : weakFEPair hk (ModularFormClass.modularForm f) = weakFEPair hk f := by
  unfold weakFEPair
  congr 1

private theorem weakFEPair_conj_eqOn (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ)
    (f : ModularForm Γ k) :
    Set.EqOn (weakFEPair hk (ModularForm.conj hJ f)).f
      (conj ∘ (weakFEPair hk f).f) (Set.Ioi 0) := by
  intro t ht
  have hpos : 0 < (I * (t : ℂ)).im := by simpa using ht
  simpa only [weakFEPair_f, Function.comp_apply, ofComplex_apply_of_im_pos hpos,
    ModularForm.coe_conj, resToImagAxis_of_pos _ ht] using resToImagAxis_slash_J (f : ℍ → ℂ) k t

/-- The completed L-function of the conjugate modular form at `s` is the conjugate of the
completed L-function at `conj s`, including at the possible poles. -/
@[simp] theorem Λ_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : ModularForm Γ k)
    (s : ℂ) : Λ hk (ModularForm.conj hJ f) s = conj (Λ hk f (conj s)) :=
  WeakFEPair.Λ_eq_conj_of_eqOn (P := weakFEPair hk f)
    (Q := weakFEPair hk (ModularForm.conj hJ f)) rfl (weakFEPair_conj_eqOn hk hJ f) s

/-- The ordinary L-function of the conjugate modular form at `s` is the conjugate of the
L-function at the reflected point `conj s`. -/
@[simp] theorem L_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : ModularForm Γ k)
    (s : ℂ) : L hk (ModularForm.conj hJ f) s = conj (L hk f (conj s)) := by
  by_cases hs : s = 0
  · subst s
    have h := WeakFEPair.f₀_eq_conj_of_eventuallyEq
      ((weakFEPair_conj_eqOn hk hJ f).eventuallyEq_of_mem (Filter.Ioi_mem_atTop 0))
    simpa only [map_zero, L_apply_zero, map_neg, neg_inj, weakFEPair_f₀] using h
  · rw [L_apply_of_ne_zero hk _ hs, L_apply_of_ne_zero hk _ (by simpa using hs),
      Λ_conj, Gammaℂ_conj]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_conj]

end ModularForm

namespace CuspForm

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ}

/-- Conjugation of the completed L-function for the native cusp-form argument. -/
@[simp] theorem Λ_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : CuspForm Γ k)
    (s : ℂ) : ModularForm.Λ hk (CuspForm.conj hJ f) s = conj (ModularForm.Λ hk f (conj s)) := by
  simpa only [← coe_conj_toModularForm, ModularForm.Λ, ModularForm.weakFEPair_modularForm] using
    ModularForm.Λ_conj hk hJ (f : ModularForm Γ k) s

/-- Conjugation of the entire L-function for the native cusp-form argument. -/
@[simp] theorem L_conj (hk : 0 < k) (hJ : Γ' ≤ ConjAct.toConjAct J⁻¹ • Γ) (f : CuspForm Γ k)
    (s : ℂ) : ModularForm.L hk (CuspForm.conj hJ f) s = conj (ModularForm.L hk f (conj s)) := by
  simpa only [← coe_conj_toModularForm, ModularForm.L, ModularForm.Λ,
    ModularForm.weakFEPair_modularForm, ModularFormClass.coe_modularForm] using
    ModularForm.L_conj hk hJ (f : ModularForm Γ k) s

end CuspForm

namespace HeckeRing.GL2.Newform

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- A newform's central L-value vanishes exactly when that of its conjugate does. -/
theorem L_conj_central_eq_zero_iff (f : Newform N k) (hk : 0 < k) :
    ModularForm.L hk f.conj.toCuspForm ((k : ℂ) / 2) = 0 ↔
      ModularForm.L hk f.toCuspForm ((k : ℂ) / 2) = 0 := by
  simp [map_ofNat]

end HeckeRing.GL2.Newform
