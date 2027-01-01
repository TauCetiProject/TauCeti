/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Complex.AppellHumbert.Basic
public import TauCeti.Analysis.Complex.LatticeFactor.AlternatingForm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Algebra.GroupAction.TypeTags

/-!
# The alternating form of an Appell–Humbert factor

An Appell–Humbert datum `D = (B, χ)` on a subgroup `L` of a complex normed space `V` has the factor
of automorphy `e l z = χ l * exp (B l z + B l l / 2)` (`TauCeti.AppellHumbertData.factor`) and the
real alternating form `E = TauCeti.AppellHumbertData.riemannForm D`. This file bundles the factor as
an `AutomorphyFactor` and proves that `E` agrees on `L` with the integral form computed from
logarithms of the factor
(`TauCeti.AutomorphicBundles.AutomorphyFactor.alternatingForm`). The form of an arbitrary continuous
factor of automorphy thus extends the definition of the Riemann form, with the same sign.

## Main declarations

* `TauCeti.AppellHumbertData.automorphyFactor`: the factor of automorphy of an Appell–Humbert datum,
  as an automorphy factor with values in `ℂˣ`.

## Main results

* `TauCeti.AppellHumbertData.riemannForm_coe_eq_alternatingForm`: the Riemann form of the datum is
  the alternating form of its factor of automorphy.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, §§2.1, 2.2.
-/

public section

open Complex Multiplicative
open scoped Real

namespace TauCeti.AppellHumbertData

open AutomorphicBundles

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  (D : AppellHumbertData L)

/-- The factor of automorphy of an Appell–Humbert datum, as an automorphy factor for the
translations of `V` by `L` with values in `ℂˣ`. -/
noncomputable def automorphyFactor : AutomorphyFactor (Multiplicative L) V ℂˣ where
  toFun g z := Units.mk0 (D.factor (toAdd g) z) (D.factor_ne_zero _ z)
  map_one' z := by ext; simp
  map_mul' g h z := by
    ext
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, toAdd_mul,
      Submodule.multiplicative_smul_eq_add, add_comm _ z, D.factor_cocycle]

/-- The values of the factor of automorphy of an Appell–Humbert datum. -/
@[simp]
theorem coe_automorphyFactor_apply (g : Multiplicative L) (z : V) :
    (D.automorphyFactor g z : ℂ) = D.factor (toAdd g) z := (rfl)

/-- The factor of automorphy of a sum of data is the product of the factors. -/
@[simp]
theorem automorphyFactor_add (D D' : AppellHumbertData L) :
    (D + D').automorphyFactor = D.automorphyFactor * D'.automorphyFactor := by
  ext g z
  simp [factor_add]

/-- The factor of automorphy of the zero datum is trivial. -/
@[simp]
theorem automorphyFactor_zero : (0 : AppellHumbertData L).automorphyFactor = 1 := by
  ext g z
  simp [factor_def]

/-- The factor of automorphy of the opposite datum is the inverse of the factor. -/
@[simp]
theorem automorphyFactor_neg : (-D).automorphyFactor = D.automorphyFactor⁻¹ := by
  ext g z
  simp [factor_neg]

/-- The factor of automorphy of a difference of data is the quotient of the factors. -/
@[simp]
theorem automorphyFactor_sub (D D' : AppellHumbertData L) :
    (D - D').automorphyFactor = D.automorphyFactor / D'.automorphyFactor := by
  ext g z
  simp [factor_sub]

/-- The factor of automorphy of an Appell–Humbert datum is holomorphic. -/
theorem differentiable_automorphyFactor (g : Multiplicative L) :
    Differentiable ℂ fun z ↦ (D.automorphyFactor g z : ℂ) := by
  simp only [coe_automorphyFactor_apply, factor_def]
  fun_prop

/-- **The Riemann form of an Appell–Humbert datum** is, on the lattice, the integral alternating
form of its factor of automorphy. -/
theorem riemannForm_coe_eq_alternatingForm (l m : L) :
    D.riemannForm l m = D.automorphyFactor.alternatingForm
      (fun g ↦ (D.differentiable_automorphyFactor g).continuous) l m := by
  have hsemi (k : L) : ∃ c : ℂ, exp (2 * π * I * c) = D.semichar k :=
    ⟨(2 * π * I)⁻¹ * log (D.semichar k), by
      rw [mul_inv_cancel_left₀ two_pi_I_ne_zero, exp_log (Circle.coe_ne_zero _)]⟩
  choose c hc using hsemi
  -- Explicit logarithms of the factor.
  let f : L → V → ℂ := fun k z ↦ c k + (2 * π * I)⁻¹ * (D.form k z + D.form k k / 2)
  have hfc (k : L) : Continuous (f k) := by fun_prop
  have hf (k : L) (z : V) : exp (2 * π * I * f k z) = D.automorphyFactor (ofAdd k) z := by
    rw [mul_add, mul_inv_cancel_left₀ two_pi_I_ne_zero, exp_add, hc, coe_automorphyFactor_apply,
      toAdd_ofAdd, factor_def]
  have h := AutomorphyFactor.coe_alternatingForm_eq
    (fun g ↦ (D.differentiable_automorphyFactor g).continuous) (hfc l) (hfc m) (hf l) (hf m) 0
  have h' : ((D.automorphyFactor.alternatingForm
      (fun g ↦ (D.differentiable_automorphyFactor g).continuous) l m : ℤ) : ℂ) =
        D.riemannForm l m := by
    refine mul_left_cancel₀ two_pi_I_ne_zero ?_
    rw [h, ← D.form_sub_form]
    simp only [f, map_add, map_zero]
    field_simp
    ring
  exact_mod_cast h'.symm

end TauCeti.AppellHumbertData
