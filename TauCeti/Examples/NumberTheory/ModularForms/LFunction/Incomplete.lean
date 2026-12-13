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

/-!
# Removing one Euler factor at levels one and eleven

The 2-depletion of the discriminant form removes a good Euler factor with quadratic
denominator. For the level-11 eta product, eleven is a bad prime and the denominator
is linear. At the central point this multiplies the full L-value by `10/11`.
-/

public section

open HeckeRing.GL2 UpperHalfPlane

namespace TauCeti.Examples

/-- Removing the good prime two from Δ gives the full quadratic denominator. -/
theorem L_two_depletion_discriminant (s : ℂ) :
    _root_.ModularForm.L (by decide)
        (CuspForm.depletion 2 (L := 4) (by decide) (by decide) discriminantNewform.toCuspForm) s =
      _root_.ModularForm.L (by decide) discriminantNewform.toCuspForm s *
        (1 + 24 * 2 ^ (-s) + 2048 * 2 ^ (-2 * s)) := by
  rw [← discriminantNewform.toEigenform_toCuspForm,
    discriminantNewform.toEigenform.L_depletion_eq_incompleteL (p := 2) (by decide)
      discriminantNewform.toEigenform_qExpansion_coeff_one,
    discriminantNewform.toEigenform.incompleteL_prime _ Nat.prime_two,
    Eigenform.eulerFactorDenom_def, Newform.toEigenform_toCuspForm, coe_discriminantNewform,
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
      g.toEigenform_qExpansion_coeff_one,
    g.toEigenform.incompleteL_prime _ Nat.prime_eleven,
    g.toEigenform.eulerFactorDenom_of_not_coprime (by decide), g.toEigenform_toCuspForm,
    qExpansion_coeff_eleven_eq_one_of_χ_eq_one g hχ, Complex.cpow_neg_one]
  norm_num
  ring

end TauCeti.Examples
