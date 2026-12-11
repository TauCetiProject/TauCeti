/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FreeLevel.Residue
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.AuxiliaryLevelNorm
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Trivial stabilizers at the auxiliary levels of theta lifts

The auxiliary primes of an admissible datum are odd and split completely in the cyclotomic
host. On a definite framed space, trivial reduction at any one chosen place therefore makes
all class stabilizers trivial. This remains true when the level conditions at other places are
changed, as in enlarging a source level by a scalar translation supported away from that place.

In particular there is an auxiliary place (`auxiliaryPrimePlaces_nonempty`), so every last level
`ThetaLift.lastLevel C Q b` of a theta-lift chain whose chosen places `C` contain one, such as
the levels of the target lattice with the auxiliary places as chosen places and the places of a
twist as `Q`, has trivial class stabilizers (`mackeySubgroup_eq_bot_of_le_lastLevel`,
`mackeySubgroup_lastLevel_eq_bot`). On the forms of these levels the class inner product is
then the class sum (`natCard_mackeySubgroup_lastLevel`).

This is the chosen-place freeness of `New.Data.classAut_eq_bot_of_le_levelOf_chosenPlace` in
`New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof], and, for the last
levels, of `New.Data.classAut_lastResidueLevel_eq_bot` in `New/Reduction/IntegralTargetForms.lean`
of the same repository.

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
    {ι : Type*} [Fintype ι] [DecidableEq ι]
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
      (hmod : p ≡ 1 [MOD P.q₂ (22 * D.e)])
      [(w i).asIdeal.LiesOver (span {(p : ℤ)})] :
      mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
    have : Fact p.Prime := ⟨hp⟩
    have hunram := (w i).asIdeal.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank
      (span {(p : ℤ)}) (P.ncard_primesOver_hostField_eq_finrank _ hmod)
    have hodd : Odd p := hp.odd_iff.mpr
      ((by decide : 3 ≤ 2 ^ 10).trans ((Nat.pow_le_pow_left hb 10).trans hlarge))
    exact V.mackeySubgroup_eq_bot_of_le_residueLevel w i hodd hunram hH hJ g
  rcases D.liesOver_of_auxiliaryLevelFactor_mem (D.mem_auxiliaryPrimePlaces_iff.mp hi)
    with h₀ | h₁
  · exact freeAt D.p₀ D.prime_p₀ D.p₀_mem.1 D.p₀_modEq_one_q₂
  · exact freeAt D.p₁ D.prime_p₁ D.p₁_mem.1 D.p₁_modEq_one_q₂

/-- There is an auxiliary place: the auxiliary level ideal has norm greater than `1`, since
`4 < p₀ p₁`, so it is proper and lies in a maximal ideal. -/
theorem auxiliaryPrimePlaces_nonempty : D.auxiliaryPrimePlaces.Nonempty := by
  have h0 := D.prime_p₀.two_le
  have h1 := D.prime_p₁.two_le
  have hp : (2 * 1) ^ 2 < D.p₀ * D.p₁ := by
    rcases (show 3 ≤ D.p₀ ∨ 3 ≤ D.p₁ by have := D.p₀_ne_p₁; omega) with h | h
    · exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h h1)
    · exact lt_of_lt_of_le (by norm_num) (Nat.mul_le_mul h0 h)
  have hlt := (D.pow_lt_absNorm_auxiliaryLevel_iff 1).2 hp
  rw [← D.auxiliaryLevelFactor_def] at hlt
  have hne : span {D.auxiliaryLevelFactor} ≠ ⊤ := fun h ↦ by
    rw [h, absNorm_top] at hlt
    exact hlt.not_ge (Nat.one_le_pow _ _ (by norm_num))
  obtain ⟨M, hM, hle⟩ := exists_le_maximal _ hne
  have hmem : D.auxiliaryLevelFactor ∈ M := hle (mem_span_singleton_self _)
  exact ⟨⟨M, hM.isPrime, fun h ↦ D.auxiliaryLevelFactor_ne_zero (by rwa [h] at hmem)⟩,
    D.mem_auxiliaryPrimePlaces_iff.2 hmem⟩

/-- A subgroup of a last level `ThetaLift.lastLevel C Q b` whose chosen places `C` contain an
auxiliary place has trivial class stabilizers on a definite framed space: its residues are
trivial at that place. -/
theorem mackeySubgroup_eq_bot_of_le_lastLevel {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} {w : HeightOneSpectrum (𝓞 E)}
    (hwC : w ∈ C) (hw : w ∈ D.auxiliaryPrimePlaces) {J : Subgroup (finiteAdelicUnitaryGroup E ι)}
    (hJ : J ≤ ThetaLift.lastLevel C Q b) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g J V.finiteRationalPoints = ⊥ := by
  -- a point of the last level reduces to `1` at the chosen place `w`, so `J` lies in the
  -- residue level of `w` with trivial residue
  refine D.mackeySubgroup_eq_bot_of_le_residueLevel_of_mem_auxiliaryPrimePlaces V
    (fun _ : Unit ↦ w) () hw (H := ⊥) (fun a ha ↦ by rw [Subgroup.mem_bot.1 ha]; rfl)
    (fun x hx ↦ ?_) g
  obtain ⟨h, rfl, hC, -⟩ := ThetaLift.mem_lastLevel_iff.1 (hJ hx)
  refine coe_mem_residueLevel_iff.2 (Subgroup.mem_bot.2 (funext fun _ ↦ ?_))
  rw [integralAdelicUnitaryGroup.residuePi_apply]
  exact hC w hwC

/-- The last levels with the auxiliary places as chosen places have trivial class stabilizers
on a definite framed space, for every set `Q` of twist places. -/
theorem mackeySubgroup_lastLevel_eq_bot {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (Q : Finset (HeightOneSpectrum (𝓞 E))) (b : ι → β) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g (ThetaLift.lastLevel D.auxiliaryPrimePlaces Q b) V.finiteRationalPoints =
      ⊥ :=
  have ⟨_, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  D.mackeySubgroup_eq_bot_of_le_lastLevel V hw hw le_rfl g

/-- The class stabilizers of a last level with the auxiliary places as chosen places have one
element. This is the freeness hypothesis of
`FramedHermitianSpace.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum`: at these levels
the class inner product of algebraic modular forms is the class sum, with no stabilizer
weights. -/
theorem natCard_mackeySubgroup_lastLevel {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] (V : FramedHermitianSpace E (1 : ι → ℤˣ))
    (Q : Finset (HeightOneSpectrum (𝓞 E))) (b : ι → β) (g : finiteAdelicUnitaryGroup E ι) :
    Nat.card (mackeySubgroup g (ThetaLift.lastLevel D.auxiliaryPrimePlaces Q b)
      V.finiteRationalPoints) = 1 := by
  rw [D.mackeySubgroup_lastLevel_eq_bot V Q b g, Subgroup.card_bot]

end TauCeti.OneSidedBound.AdmissibleData
