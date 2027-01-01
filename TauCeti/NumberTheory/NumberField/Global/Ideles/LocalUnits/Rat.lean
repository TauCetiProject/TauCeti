/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Semilocal
import TauCeti.Algebra.Group.Subgroup.ZPowers

/-!
# Local units of the rationals

At a prime `p`, evaluation at the unique place of `ℚ` above `p` identifies the
local unit group with `ℤ_[p]ˣ`. This identification preserves the diagonal sign.
It agrees with `PadicIntegralAlgebra.ratUnitsEquiv` under the semilocal comparison. The diagonal
image of the units `±1` of `ℤ` is the subgroup `{±1}` (`range_diagonal_rat`).

Adapted from the Tau Ceti contributors' formalization of local units in
[Tau Ceti #65190](https://github.com/TauCetiProject/TauCeti/pull/65190).
-/

public noncomputable section

open scoped NumberField
open TauCeti.NumberField.PadicIntegralAlgebra
open TauCeti.PrimesDividingNat

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable (p : ℕ) [Fact p.Prime]

/-- Read a rational local unit at the unique place over `p`. -/
def ratLocalUnitsEquiv : LocalUnitsAt (𝓞 ℚ) ℚ p ≃ₜ* ℤ_[p]ˣ :=
  (padicIntegralAlgebraUnitsEquiv ℚ p).trans (ratUnitsEquiv p)

/-- The rational comparison factors through the units of the integral `p`-adic algebra. -/
theorem ratLocalUnitsEquiv_def :
    ratLocalUnitsEquiv p =
      (padicIntegralAlgebraUnitsEquiv ℚ p).trans (ratUnitsEquiv p) := (rfl)

/-- The inverse identification puts the given `p`-adic unit at that place. -/
@[simp] theorem ratLocalUnitsEquiv_symm_apply (u : ℤ_[p]ˣ) :
    ((ratLocalUnitsEquiv p).symm u (ratPrimePlace (𝓞 ℚ) p)).val =
      PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes) u.val := by
  simpa only [ratLocalUnitsEquiv_def, ContinuousMulEquiv.symm_trans_apply,
    padicIntegralAlgebraUnitsEquiv_symm_apply, coe_ratUnitsEquiv_symm_apply,
    semilocalEquiv_algebraMap_padicInt] using
    (PadicInt.adicCompletionIntegersEquiv_ratPrimePlace_apply p u.val).symm

/-- The rational identification reads the unit at the sole place over `p`. -/
@[simp] theorem ratLocalUnitsEquiv_apply (u : LocalUnitsAt (𝓞 ℚ) ℚ p) :
    (ratLocalUnitsEquiv p u).val =
      (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) (⟨p, Fact.out⟩ : Nat.Primes)).symm
        (u (ratPrimePlace (𝓞 ℚ) p)).val := by
  rw [ContinuousAlgEquiv.eq_symm_apply, ← ratLocalUnitsEquiv_symm_apply,
    ContinuousMulEquiv.symm_apply_apply]

/-- The rational comparison preserves the sign of a diagonal unit. -/
@[simp] theorem ratLocalUnitsEquiv_neg_one : ratLocalUnitsEquiv p (-1) = -1 :=
  Units.ext (by simp)

omit [Fact p.Prime] in
/-- The diagonal image of the units of `𝓞 ℚ` in the local units above `p` is `{±1}`. -/
theorem range_diagonal_rat : (diagonal (𝓞 ℚ) ℚ p).range = Subgroup.zpowers (-1) := by
  ext x
  rw [Subgroup.mem_zpowers_iff_of_sq_eq_one neg_one_sq, MonoidHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    rcases Rat.RingOfIntegers.isUnit_iff.mp u.isUnit with h | h
    · have hu : u = 1 := Units.ext (NumberField.RingOfIntegers.ext (by simpa using h))
      exact .inl (by rw [hu, map_one])
    · have hu : u = -1 := Units.ext (NumberField.RingOfIntegers.ext (by simpa using h))
      exact .inr (by rw [hu, diagonal_neg_one])
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, diagonal_neg_one⟩

end TauCeti.GlobalNumberFields.LocalUnitsAt
