/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
public import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Depletion
public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.Examples.NumberTheory.ModularForms.Newforms.Nebentypus
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Prime depletion at levels one, eleven and twenty-seven

The 2-depletion of the discriminant form removes a good Euler factor with quadratic
denominator. For the level-11 eta product, eleven is a bad prime and the denominator
is linear. At the central point this multiplies the full L-value by `10/11`.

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

/-- Removing the good prime two from Δ gives the full quadratic denominator. -/
public theorem L_two_depletion_discriminant (s : ℂ) :
    _root_.ModularForm.L (by decide)
        (CuspForm.depletion 2 (L := 4) (by decide) (by decide) discriminantNewform.toCuspForm) s =
      _root_.ModularForm.L (by decide) discriminantNewform.toCuspForm s *
        (1 + 24 * 2 ^ (-s) + 2048 * 2 ^ (-2 * s)) := by
  rw [← discriminantNewform.toEigenform_toCuspForm,
    discriminantNewform.toEigenform.L_depletion_eq_incompleteL (p := 2) (by decide)
      discriminantNewform.toEigenform_qExpansion_coeff_one]
  simp [discriminantNewform.toEigenform.incompleteL_prime _ Nat.prime_two,
    Eigenform.eulerFactorDenom_def, Newform.toEigenform_toCuspForm,
    ModularForm.discriminant_qExpansion_coeff_two, Newform.toEigenform_χ, discriminantNewform_χ]
  norm_num

open FrickeSign

/-- Removing the bad Euler factor at eleven multiplies the central value of
`η(z)² η(11z)²` by `10/11`. -/
public theorem L_depletion_etaEleven_one :
    _root_.ModularForm.L (by decide)
        (CuspForm.depletion 11 (L := 121) (by decide) (by decide) etaEleven) 1 =
      (10 / 11 : ℂ) * _root_.ModularForm.L (by decide) etaEleven 1 := by
  have : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  obtain ⟨g, hχ, hg⟩ := exists_newform_toCuspForm_eq_etaEleven
  rw [← hg, ← g.toEigenform_toCuspForm,
    g.toEigenform.L_depletion_eq_incompleteL (p := 11) (by decide)
      g.toEigenform_qExpansion_coeff_one]
  simp [g.toEigenform.incompleteL_prime _ Nat.prime_eleven,
    g.toEigenform.eulerFactorDenom_of_not_coprime (p := 11) (by decide),
    qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ, Complex.cpow_neg_one]
  norm_num
  ring

end TauCeti.Examples
