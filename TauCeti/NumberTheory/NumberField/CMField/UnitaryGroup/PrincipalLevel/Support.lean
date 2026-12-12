/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support

/-!
# Supports and principal unitary levels

An integral adelic unitary matrix supported away from the prime divisors of the level ideal
belongs to the principal congruence level. In particular, a vector fixed by that level is
spherical at any conjugate pair of finite places away from the level ideal.

The supported-subgroup inclusion is the principal-congruence step of
`New.Data.IsMarked.maxCompactAt_le_levelX` in
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- An integral subgroup supported on `S` is contained in the principal level of `N` if no
place in `S` divides `N`. No squarefreeness or splitness is required. -/
theorem inf_supportedOn_le_principalUnitaryLevel {S : Set (HeightOneSpectrum (𝓞 E))}
    {N : Ideal (𝓞 E)} (hS : ∀ w ∈ S, ¬ N ≤ w.asIdeal) :
    integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι S ≤ principalUnitaryLevel E ι N := by
  rintro g ⟨hg, hgs⟩
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr ⟨hg, fun w k hk hle i j ↦ ?_⟩
  have hw : w ∉ S := fun hw ↦ hS w hw (hle.trans (Ideal.pow_le_self hk.ne'))
  simp [mem_supportedOn_iff.mp hgs w hw]

end TauCeti.finiteAdelicUnitaryGroup
