/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Card
public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Plethysm.Specialization
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sum

/-!
# Plethysm is not commutative

The plethysm of symmetric functions is not commutative: `h₂[e₂] ≠ e₂[h₂]`. Evaluating both sides
at two variables equal to `1` separates them: `h₂[e₂]` becomes `h₂` at the single letter `1`,
which is `1`, while `e₂[h₂]` becomes `e₂` at the three letters `1, 1, 1`, which is `3`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 8.
-/

public section

namespace TauCeti.Examples

open DirectSum MvPolynomial PreLambdaStructure TauCeti.SymmetricFunction

/-- The constant family of `1`s on two variables. -/
private def one : Fin 2 → ℤ := fun _ => 1

/-- Evaluation of polynomials in two variables at `(1, 1)`, as a morphism of pre-λ structures
to the binomial structure on `ℤ`. -/
private noncomputable def evalAtOne :
    PreLambdaHom (mvPolynomial (binomial ℤ) (Fin 2)) (binomial ℤ) :=
  mvPolynomialHomOfIsLine (MvPolynomial.aeval one).toRingHom fun s => by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    convert isLine_binomial_one (R := ℤ) using 2
    rw [aeval_monomial]
    simp [one]

private theorem coe_evalAtOne :
    ⇑evalAtOne = MvPolynomial.aeval (one : Fin 2 → ℤ) :=
  coe_mvPolynomialHomOfIsLine _ _

private theorem aeval_one_esymm_two : aeval one (esymm (Fin 2) ℤ 2) = 1 := by
  rw [aeval_esymm_eq_multiset_esymm]
  rw [show Finset.univ.val.map one = (1 : ℤ) ::ₘ {1} by rfl]
  simp

private theorem aeval_one_hsymm_two : aeval one (hsymm (Fin 2) ℤ 2) = 3 := by
  rw [hsymm, map_sum]
  have h : ∀ s : Sym (Fin 2) 2,
      aeval one ((s.val.map (X : Fin 2 → MvPolynomial (Fin 2) ℤ)).prod) = 1 := by
    intro s
    rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Multiset.mem_map] at hy
    obtain ⟨z, _, rfl⟩ := hy
    simp [one]
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Sym.card_sym_eq_choose]
  norm_num

private theorem evalAtOne_specialization_esymm_two :
    evalAtOne (specialization ℤ 2 (of _ 2 (stableEsymm ℤ 2))) = 1 := by
  rw [coe_evalAtOne, specialization_of, coe_stableSymmetricProj_stableEsymm]
  exact aeval_one_esymm_two

private theorem evalAtOne_specialization_hsymm_two :
    evalAtOne (specialization ℤ 2 (of _ 2 (stableHsymm ℤ 2))) = 3 := by
  rw [coe_evalAtOne, specialization_of, coe_stableSymmetricProj_stableHsymm]
  exact aeval_one_hsymm_two

/-- **Plethysm is not commutative**: `h₂[e₂] ≠ e₂[h₂]`. -/
theorem plethysm_stableHsymm_two_stableEsymm_two_ne :
    plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableEsymm ℤ 2))
        (of _ 2 (stableHsymm ℤ 2)) ≠
      plethysm ℤ (symmetricFunction (binomial ℤ)) (of _ 2 (stableHsymm ℤ 2))
        (of _ 2 (stableEsymm ℤ 2)) := by
  intro h
  have h' := congrArg (eval ℤ (one : Fin 2 → ℤ)) h
  have h₁ : eval ℤ one (plethysm ℤ (symmetricFunction (binomial ℤ))
      (of _ 2 (stableEsymm ℤ 2)) (of _ 2 (stableHsymm ℤ 2))) = 1 := by
    rw [eval_apply, specialization_plethysm, ← coe_evalAtOne]
    erw [PreLambdaHom.map_plethysm_int]
    rw [evalAtOne_specialization_esymm_two, plethysm_of_stableHsymm,
      show (-1 : ℤ) = -((0 : ℕ) : ℤ) - 1 by norm_num,
      lambda_neg_natCast_sub_one_of_isLine_one isLine_binomial_one]
    norm_num
  have h₂ : eval ℤ one (plethysm ℤ (symmetricFunction (binomial ℤ))
      (of _ 2 (stableHsymm ℤ 2)) (of _ 2 (stableEsymm ℤ 2))) = 3 := by
    rw [eval_apply, specialization_plethysm, ← coe_evalAtOne]
    erw [PreLambdaHom.map_plethysm_int]
    rw [evalAtOne_specialization_hsymm_two, plethysm_of_stableEsymm,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num,
      lambda_natCast_of_isLine_one isLine_binomial_one]
    norm_num
  rw [h₁, h₂] at h'
  norm_num at h'

end TauCeti.Examples
