/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.ModularForms.LFunction.Sign
public import TauCeti.NumberTheory.ModularForms.LFunction.Depletion
public import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Depletion
import TauCeti.NumberTheory.ModularForms.Newforms.Satake

/-!
# Prime depletion at levels one, eleven and twenty-seven

The 2-depletion of the discriminant form removes a good Euler factor with quadratic
denominator. For the level-11 eta product, eleven is a bad prime and the denominator
is linear. At the central point this multiplies the full L-value by `10/11`.

A newform of weight two, level 27 and trivial character has `a₃ = 0` and local denominator
`P₃(X) = 1`. Its 3-depletion, taken at level 81, has the same entire L-function.
-/

open HeckeRing.GL2 UpperHalfPlane

example (f : Newform 27 2) (hχ : f.dirichletLift = 1) :
    (qExpansion 1 f.toCuspForm).coeff 3 = 0 ∧
      (∀ x : ℂ, ((f.satakeParameters 3).map fun α ↦ 1 - α * x).prod = 1) ∧
      ModularForm.L (by decide) (CuspForm.depletion 3 (L := 81) (by decide) (by decide)
        f.toCuspForm) = ModularForm.L (by decide) f.toCuspForm := by
  have hv : max 1 (f.dirichletLift.conductor.factorization 3) < (27 : ℕ).factorization 3 := by
    rw [hχ, DirichletCharacter.conductor_one, show (27 : ℕ) = 3 ^ 3 by decide,
      Nat.factorization_pow_self Nat.prime_three]
    norm_num
  have ha := (f.forall_dvd_qExpansion_coeff_eq_zero_iff Nat.prime_three).mpr hv 3 dvd_rfl
  refine ⟨ha, fun x ↦ ?_, (f.L_depletion_eq_iff (p := 3) (by decide) _ _).mpr hv⟩
  rw [f.prod_map_one_sub_mul_satakeParameters, f.dirichletLift_apply_eq_zero 3 (by decide), ha]
  simp

public section

namespace TauCeti.Examples

/-- Removing the good prime two from Δ gives the full quadratic denominator. -/
theorem L_two_depletion_discriminant (s : ℂ) :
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
theorem L_depletion_etaEleven_one :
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
