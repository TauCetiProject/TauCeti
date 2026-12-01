/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.AuxiliaryReductionOrder
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FreeLevel.Residue
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Trivial stabilizers at the auxiliary levels of theta lifts

The auxiliary primes of an admissible datum are odd and split completely in the cyclotomic
host. On a definite framed space, trivial reduction at any one chosen place therefore makes
all class stabilizers trivial. This remains true when the level conditions at other places are
changed, as in enlarging a source level by a scalar translation supported away from that place.

This is the chosen-place freeness of `New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace` in
`New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public section

open Ideal IsDedekindDomain IsLocalRing Matrix Module NumberField TauCeti.NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- On a definite framed space over the cyclotomic host, a level is free if its residues
must be trivial at one auxiliary place. This applies to the chosen level and its subgroups,
and also to levels in which some other residue coordinates need not be trivial. -/
theorem mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces
    [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) {σ : Type*}
    (w : σ → HeightOneSpectrum (𝓞 E)) (i : σ) (hi : w i ∈ D.auxiliaryPrimePlaces)
    {H : Subgroup (∀ j, GL ι (ResidueField ((w j).adicCompletionIntegers E)))}
    (hH : ∀ a ∈ H, a i = 1) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ residueLevel E ι w H) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
  have hb : 2 ≤ D.b := by
    have hb' : (1 : ℝ) < D.b := (Real.log_pos_iff (Nat.cast_nonneg _)).mp
      (by linarith [D.sixty_four_le_log_b])
    exact Nat.succ_le_of_lt (by exact_mod_cast hb')
  have freeAt (p : ℕ) (hp : p.Prime) (hlarge : D.b ^ 10 ≤ p)
      (hmod : p ≡ 1 [MOD P.q₂ (22 * D.e) ^ 2]) (hpw : (p : 𝓞 E) ∈ (w i).asIdeal) :
      mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
    have : Fact p.Prime := ⟨hp⟩
    have : (w i).asIdeal.LiesOver (span {(p : ℤ)}) :=
      (liesOver_span_natCast_iff (w i).isPrime.ne_top).mpr hpw
    have hsplit := P.ncard_primesOver_hostField_eq_finrank (22 * D.e)
      (hmod.of_dvd (dvd_pow_self _ two_ne_zero))
    have hunram := (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (span {(p : ℤ)}) (w i).asIdeal (by rwa [NumberField.RingOfIntegers.rank])).1
    have hodd : Odd p := hp.odd_iff.mpr
      ((by decide : 3 ≤ 2 ^ 10).trans ((Nat.pow_le_pow_left hb 10).trans hlarge))
    exact V.mackeySubgroup_eq_bot_of_le_residueLevel w i hodd hunram hH hJ g
  have haux := D.auxiliaryModulus_mem_of_mem_auxiliaryPrimePlaces hi
  rw [Nat.cast_mul] at haux
  rcases (w i).isPrime.mem_or_mem haux with h₀ | h₁
  · exact freeAt D.p₀ D.prime_p₀ D.p₀_mem.1 D.p₀_modEq h₀
  · exact freeAt D.p₁ D.prime_p₁ D.p₁_mem.1 D.p₁_modEq h₁

end TauCeti.OneSidedBound.AdmissibleData
