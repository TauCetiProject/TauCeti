/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Descent.Pair
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.LiftSetting
public import TauCeti.NumberTheory.SecondMoment.GoodTuple
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Cardinality

/-!
# The descent pairs of the data are lift settings

Let `D` be admissible data with CM field `E`, `ξ` an `m`-fold twist, `W` Weil data and
`1 ≤ j ≤ 2 ^ D.e`. The `j`-th descent pair `O_j(ξ)` of the data
(`TauCeti.OneSidedBound.AdmissibleData.descentPair`) has at a chosen place `w` the tame part
`ω_w ^ j · ψ_ξ(w)`, where `ω_w` is the residue character at the auxiliary place `w` and `ψ_ξ` the
residue character of `ξ` (`TauCeti.OneSidedBound.AdmissibleData.descentPair_tamePart_apply`).
With labels `c` of degree `3 ^ D.e'` that form a good tuple for `q₂` over each auxiliary prime,
and characters `T_w` that are `1` at no unit of `k_w` other than `1`, the pair `O_j(ξ)` with `c` is
a lift setting for `ξ` (`TauCeti.OneSidedBound.AdmissibleData.isLiftSetting_descentPair`): the
ranks are read off the definition of `O_j(ξ)`, the labels and the primitive label over each
auxiliary prime off the good tuple, and the scaled labels have no root `1` because the naming
unit of `ω_w ^ j` has order dividing `q₂` (`DescentPair.namingUnit_pow_eq_one_iff`) and allowed
labels have no `q₂`-th root of unity as a root.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.descentPair_tamePart_apply`: the tame part of `O_j(ξ)` at
  a chosen place.
* `TauCeti.OneSidedBound.AdmissibleData.isLiftSetting_descentPair`: `O_j(ξ)` with a good tuple of
  labels is a lift setting for `ξ`.

## Provenance

Adapted from `New.Selmer.isLiftSetting_descentPair`
(`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), stated here
for main's `TauCeti.OneSidedBound.AdmissibleData.descentPair` and
`TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting`.
-/

public section

open IsDedekindDomain NumberField Polynomial TauCeti.GlobalNumberFields TauCeti.ThetaLift
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  [IsCMField (P.hostField (22 * D.e))] {m : ℕ}
  {ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) m}
  {K : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → Type*} [∀ w, CommRing (K w)]
  [∀ w, Nontrivial (K w)] [∀ w : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    Algebra (IsLocalRing.ResidueField (w.adicCompletionIntegers (P.hostField (22 * D.e)))) (K w)]
  {T : ∀ w, MulChar (K w) ℂ}

local notation "E" => P.hostField (22 * D.e)

/-- The tame part of the `j`-th descent pair at a level place `w` is `ω_w ^ j` times the residue
character of `ξ` at `w`. -/
theorem descentPair_tamePart_apply (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (w : (D.descentPair ξ W j).chosen.disjUnion (D.descentPair ξ W j).twist
      (D.descentPair ξ W j).disjoint) :
    (D.descentPair ξ W j).tamePart w =
      D.completedAuxiliaryResidueChar w.val ^ j * ξ.toTameCharacter.residueCharacterAt w.val := by
  rw [descentPair_tamePart, Pi.mul_apply]
  by_cases ha : w.val ∈ D.auxiliaryPrimePlaces
  · have hq : w.val ∉ ξ.modulus :=
      Finset.disjoint_left.1 (D.disjoint_auxiliaryPrimePlaces_modulus ξ) ha
    rw [CMType.extendTamePart_of_mem _ ha, CMType.extendTamePart_of_notMem _ hq,
      ξ.toTameCharacter.residueCharacterAt_of_notMem hq]
  · rw [CMType.extendTamePart_of_notMem _ ha, D.completedAuxiliaryResidueChar_of_notMem ha,
      one_pow, one_mul, one_mul]
    by_cases hq : w.val ∈ ξ.modulus
    · rw [CMType.extendTamePart_of_mem _ hq, ξ.toTameCharacter.residueCharacterAt_of_mem hq]
    · rw [CMType.extendTamePart_of_notMem _ hq,
        ξ.toTameCharacter.residueCharacterAt_of_notMem hq]

/-- Let `1 ≤ j ≤ m`, `m = 2 ^ D.e`, and let `c` be labels of degree `r = 3 ^ D.e'` at the chosen
places of the `j`-th descent pair that form, over each auxiliary prime, a good tuple for `q₂`
(allowed labels, one of them primitive). If at each chosen place `w` the character `T_w` is `1` at
no unit of `k_w` other than `1`, then the `j`-th descent pair with the labels `c` is a lift
setting for `ξ`. -/
theorem isLiftSetting_descentPair (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 (2 ^ D.e))
    (hT : ∀ (w : (D.descentPair ξ W j).chosen) (y : (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E))ˣ),
      T w.val (algebraMap (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (K w.val) y) =
        1 → y = 1)
    {c : ∀ w : (D.descentPair ξ W j).chosen,
      (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X]}
    (hdeg : ∀ w, (c w).natDegree = 3 ^ D.e')
    (hgood : ∀ w : (D.descentPair ξ W j).chosen, SecondMoment.IsGoodTuple (P.q₂ (22 * D.e))
      fun v : {v : (D.descentPair ξ W j).chosen //
        v.val.asIdeal.under ℤ = w.val.asIdeal.under ℤ} ↦ c v) :
    D.IsLiftSetting T (D.descentPair ξ W j) c ξ.toTameCharacter where
  chosen_eq := rfl
  twist_eq := rfl
  exists_tamePart_eq := ⟨j, hj, descentPair_tamePart_apply W j⟩
  odd_card := by
    rw [Fintype.card_fin]
    exact Odd.pow (by decide)
  odd_sub_card := by
    rw [Fintype.card_fin, Nat.add_sub_cancel_left]
    exact (by decide : Odd 5).mul (Odd.pow (by decide))
  card_le := by rw [Fintype.card_fin]
  sub_card_le := by rw [Fintype.card_fin, Nat.add_sub_cancel_left]
  isLabel w :=
    (SecondMoment.isAllowedLabel_iff.mp ((SecondMoment.isGoodTuple_iff.mp (hgood w)).1 ⟨w, rfl⟩)).1
  natDegree_eq w := by rw [hdeg w, Fintype.card_fin]
  exists_isPrimitivePolynomial_or_eq_X_sub_one i := by
    classical
    have hp : D.auxiliaryPrime i = D.p₀ ∨ D.auxiliaryPrime i = D.p₁ := by
      fin_cases i <;> simp
    obtain ⟨w₀, hw₀⟩ : (D.auxiliaryPrimePlaces.filter
        (fun w ↦ w.asIdeal.LiesOver (Ideal.span {((D.auxiliaryPrime i : ℕ) : ℤ)}))).Nonempty := by
      rw [← Finset.card_pos, D.card_filter_auxiliaryPrimePlaces_liesOver hp]
      exact Fintype.card_pos
    obtain ⟨hw₀S, hover⟩ := Finset.mem_filter.1 hw₀
    obtain ⟨⟨v, hv⟩, hprim⟩ := (SecondMoment.isGoodTuple_iff.mp (hgood ⟨w₀, hw₀S⟩)).2
    refine ⟨v, ⟨hover.over.trans hv.symm⟩, .inl ⟨Fintype.card_fin _, hprim⟩⟩
  eq_one_of_apply_eq_one := hT
  not_isRoot w := by
    refine (SecondMoment.isAllowedLabel_iff.mp
      ((SecondMoment.isGoodTuple_iff.mp (hgood w)).1 ⟨w, rfl⟩)).2 _ ?_
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, DescentPair.namingUnit_pow_eq_one_iff,
      DescentPair.chosenTamePart_def, descentPair_tamePart_apply,
      ξ.toTameCharacter.residueCharacterAt_of_notMem
        (Finset.disjoint_left.1 (D.disjoint_auxiliaryPrimePlaces_modulus ξ) w.prop), mul_one,
      pow_right_comm, D.completedAuxiliaryResidueChar_pow_q₂, one_pow]

end TauCeti.OneSidedBound.AdmissibleData
