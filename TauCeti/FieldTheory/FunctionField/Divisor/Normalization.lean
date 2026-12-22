/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
import TauCeti.RingTheory.Valuation.Basic

/-!
# Normalizing a principal divisor at a rational place

At a place outside the support of a principal divisor, any function for the divisor is a local
unit. If the place is rational, dividing by the residue gives a function with value one there.
The normalized function is unique because the ratio of two functions with the same divisor is
algebraic over the constant field.
-/

public section

namespace TauCeti.Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Two functions with the same divisor that both have value one at a place are equal. -/
theorem eq_of_principal_eq_of_valuation_sub_one_lt (hF : IsFunctionField k F) (P : Place k F)
    {f g : Fˣ} (h : principal hF f = principal hF g)
    (hf : P.valuation ((f : F) - 1) < 1) (hg : P.valuation ((g : F) - 1) < 1) : f = g := by
  have hdiv : principal hF (f / g) = 0 := by rw [principal_div, h, sub_self]
  have halg : IsAlgebraic k ((f / g : Fˣ) : F) :=
    mem_algebraicClosure_iff.mp ((principal_eq_zero_iff_mem_algebraicClosure hF _).mp hdiv)
  have hlt : P.valuation (((f / g : Fˣ) : F) - 1) < 1 :=
    Units.val_div_eq_div_val f g ▸ P.valuation.map_div_sub_one_lt_one hf hg
  have heq : ((f / g : Fˣ) : F) - 1 = 0 := by
    by_contra hne
    exact hlt.ne (P.valuation_eq_one_of_isAlgebraic (halg.sub isAlgebraic_one) hne)
  exact div_eq_one.mp (Units.ext (sub_eq_zero.mp heq))

/-- A principal divisor with coefficient zero at a rational place admits a unique function
whose value at that place is one. The valuation condition expresses this residue equality. -/
theorem existsUnique_principal_eq_and_valuation_sub_one_lt (hF : IsFunctionField k F)
    (P : Place k F) (hP : P.degree = 1) {D : Divisor k F} (hD : D.coeff P = 0)
    (hprincipal : ∃ f : Fˣ, principal hF f = D) :
    ∃! f : Fˣ, principal hF f = D ∧ P.valuation ((f : F) - 1) < 1 := by
  obtain ⟨f, hf⟩ := hprincipal
  have hord : P.ord (f : F) = 0 := by rw [← coeff_principal hF, hf, hD]
  have hv : P.valuation (f : F) = 1 := by
    simpa using (P.ord_eq_iff_valuation_eq_exp_neg f.ne_zero).mp hord
  obtain ⟨c, hc⟩ := P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp hP _
    (P.mem_integers_iff.mpr hv.le)
  have hc₀ : c ≠ 0 := by
    rintro rfl
    simp [hv] at hc
  let cF := Units.map (algebraMap k F).toMonoidHom (Units.mk0 c hc₀)
  have hcF : (cF : F) = algebraMap k F c := by simp [cF]
  have hdiv : principal hF (f / cF) = D := by
    rw [principal_div, hf, principal_eq_zero_of_isAlgebraic hF, sub_zero]
    rw [hcF]
    exact isAlgebraic_algebraMap c
  have hone : P.valuation (((f / cF : Fˣ) : F) - 1) < 1 := by
    rw [Units.val_div_eq_div_val, ← div_self cF.ne_zero, ← sub_div, map_div₀, hcF,
      P.isTrivialOn.eq_one c hc₀, div_one]
    exact hc
  exact ⟨f / cF, ⟨hdiv, hone⟩, fun g hg ↦
    eq_of_principal_eq_of_valuation_sub_one_lt hF P (hg.1.trans hdiv.symm) hg.2 hone⟩

end TauCeti.Divisor
