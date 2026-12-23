/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Examples.Analysis.Complex.ModularForms.CongruenceSubgroups.Dimension
import TauCeti.Examples.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.ModularForms.LFunction.Incomplete
import TauCeti.NumberTheory.ModularForms.Newforms.OrthogonalBasis

/-!
# The central Euler multiplier at level eleven

The weight-two cusp space on `Γ₁(11)` has dimension one, so the eta product determines
the eleventh coefficient for every newform without any assumption on the character.
At the center the actual factor is `10 / 11`. Using the good-prime quadratic in its place
would give `1`. Comparing factors directly avoids assuming the central L-value is nonzero.
-/

open HeckeRing.GL2 UpperHalfPlane

namespace TauCeti.Examples

open FrickeSign

/-- Removing eleven multiplies the central value by the linear factor at `1 / 11`.
The quadratic with leading coefficient eleven gives a different multiplier. -/
example (f : Newform 11 2) :
    f.toEigenform.eulerFactorDenom 11 1 = 10 / 11 ∧
      1 - (qExpansion 1 f.toCuspForm).coeff 11 * (1 / 11) + 11 * (1 / 11 : ℂ) ^ 2 = 1 ∧
      f.toEigenform.incompleteL (by decide) 11 1 =
        (10 / 11 : ℂ) * _root_.ModularForm.L (by decide) f.toCuspForm 1 := by
  have : Subsingleton (Newform 11 2) := by
    rw [← Finite.card_le_one_iff_subsingleton, ← Newform.finrank_cuspFormsNew]
    exact (Submodule.finrank_le _).trans Dimension.finrank_cuspForm_Gamma1_eleven_two.le
  obtain ⟨g, hχ, -⟩ := exists_newform_toCuspForm_eq_etaEleven
  have ha := qExpansion_coeff_eleven_eq_one_of_χ_eq_one f (by rwa [Subsingleton.elim f g])
  have h : f.toEigenform.eulerFactorDenom 11 1 = 10 / 11 := by
    rw [Eigenform.eulerFactorDenom_of_not_coprime _ (by decide), f.toEigenform_toCuspForm,
      ha, Complex.cpow_neg_one]
    norm_num
  refine ⟨h, by norm_num [ha], ?_⟩
  rw [Eigenform.incompleteL_prime _ _ Nat.prime_eleven, f.toEigenform_toCuspForm, h, mul_comm]

end TauCeti.Examples
