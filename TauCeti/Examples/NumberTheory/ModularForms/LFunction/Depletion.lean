/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Incomplete
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Depletion
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.MulChar.Basic

/-!
# The Euler factor at three in level 27

The unique newform of weight two, level 27 and trivial character has `a₃ = 0` and local denominator
`P₃(X) = 1`. The incomplete L-function at three and the L-function of the 3-depletion at level
81 both agree with the original L-function on all of ℂ.
-/

open HeckeRing.GL2 UpperHalfPlane

namespace TauCeti.Examples

/-- The unique normalized weight-two newform of trivial character at level 27 has zero third
coefficient and constant local denominator at three. Both removing the Euler factor at three
and taking the 3-depletion preserve its entire L-function. -/
public theorem existsUnique_newform_twentySeven_depletion : ∃! f : Newform 27 2, f.χ = 1 ∧
    (qExpansion 1 f.toCuspForm).coeff 3 = 0 ∧
      (∀ x : ℂ, ((f.satakeParameters 3).map fun α ↦ 1 - α * x).prod = 1) ∧
      f.toEigenform.incompleteL (by decide) 3 = ModularForm.L (by decide) f.toCuspForm ∧
      ModularForm.L (by decide) (CuspForm.depletion 3 (L := 81) (by decide) (by decide)
        f.toCuspForm) = ModularForm.L (by decide) f.toCuspForm := by
  obtain ⟨⟨f, hf⟩, hunique⟩ := Nat.card_eq_one_iff_exists.mp
    Nebentypus.card_newform_twentySeven
  refine ⟨f, ⟨hf, ?_⟩, fun g hg ↦ congrArg Subtype.val (hunique ⟨g, hg.1⟩)⟩
  have hχ : f.dirichletLift = 1 := by
    rw [f.dirichletLift_def, hf, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_one]
  have hv : max 1 (f.dirichletLift.conductor.factorization 3) < (27 : ℕ).factorization 3 := by
    rw [hχ, DirichletCharacter.conductor_one, show (27 : ℕ) = 3 ^ 3 by decide,
      Nat.factorization_pow_self Nat.prime_three]
    norm_num
  have ha := (f.forall_dvd_qExpansion_coeff_eq_zero_iff Nat.prime_three).mpr hv 3 dvd_rfl
  refine ⟨ha, fun x ↦ ?_, ?_, (f.L_depletion_eq_iff (p := 3) (by decide) _ _).mpr hv⟩
  · rw [f.prod_map_one_sub_mul_satakeParameters_of_not_coprime (p := 3) (by decide) x, ha,
      zero_mul, sub_zero]
  · funext s
    rw [f.toEigenform.incompleteL_prime _ Nat.prime_three,
      f.toEigenform.eulerFactorDenom_of_not_coprime (by decide), f.toEigenform_toCuspForm, ha]
    simp

end TauCeti.Examples
