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
spherical at any conjugate pair of finite places away from the level ideal. An element of the
principal level of `N` that is `1` at a finite set `Q` of places lies in the principal level of
`N * ∏_{w ∈ Q} w` (`principalUnitaryLevel_inf_supportedOn_compl_le`).

The supported-subgroup inclusion is the principal-congruence step of
`New.Data.IsMarked.maxCompactAt_le_levelX` in
`grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
The second inclusion is the principal-level form of `New.Data.chosenLevel_inf_trivialOn_le` in
`grh/src/New/UpperBound/Seesaw/LevelIdeles.lean` of the same formalization.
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

/-- An element of the principal level of `N` that is `1` at the places of a finite set `Q`
lies in the principal level of `N * ∏_{w ∈ Q} w`. -/
theorem principalUnitaryLevel_inf_supportedOn_compl_le (N : Ideal (𝓞 E))
    (Q : Finset (HeightOneSpectrum (𝓞 E))) :
    principalUnitaryLevel E ι N ⊓ supportedOn E ι (↑Q)ᶜ ≤
      principalUnitaryLevel E ι (N * ∏ w ∈ Q, w.asIdeal) := by
  rintro g ⟨hg, hgs⟩
  replace hg := mem_principalUnitaryLevel_iff_forall_valued_le.mp hg
  refine mem_principalUnitaryLevel_iff_forall_valued_le.mpr ⟨hg.1, fun w k hk hle i j ↦ ?_⟩
  by_cases hw : w ∈ Q
  · simp [mem_supportedOn_iff.mp hgs w (by simpa using hw)]
  · refine hg.2 w k hk ?_ i j
    have hcop : IsCoprime (w.asIdeal ^ k) (∏ v ∈ Q, v.asIdeal) :=
      (IsCoprime.prod_right fun v hv ↦
        w.isCoprime_of_ne v fun h ↦ hw (h ▸ hv)).pow_left
    rw [← Ideal.dvd_iff_le] at hle ⊢
    exact hcop.dvd_of_dvd_mul_right hle

end TauCeti.finiteAdelicUnitaryGroup
