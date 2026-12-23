/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.Basic
public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.ScaledLabel
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Tame
public import TauCeti.NumberTheory.SecondMoment.AllowedLabel

/-!
# Lift settings

Let `D` be admissible data with host field `E`, chain length `m = 2 ^ D.e`, rank `r = 3 ^ D.e'`
and `t = 5 r`, and let `ξ` be a tame character of the norm-one ideles of `E` with modulus `Q`.
A descent pair `O` with labels `c = (c_w)` at its chosen places is a *lift setting* for `ξ`
(`TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting`) if its chosen places are the auxiliary
places of `D` and its twist places are `Q`, its tame part is `ω ^ j ψ_ξ` for some `1 ≤ j ≤ m`
(`ω` the auxiliary residue characters of `D`), the rank `r_O` of `W` and the difference
`t_O = n - r_O` are odd with `r_O ≤ r` and `t_O ≤ t`, each `c_w` is a label of degree `r_O`, over
each auxiliary prime some chosen place carries a primitive label of degree `r` or the label `X - 1`
of degree one, each `T_w` is `1` at no unit of the residue field `k_w` at `w` other than `1`, and
no `c_w` vanishes at the unit `a_w` of `k_w` that names the tame part of `O` at `w` through `T_w`
(`TauCeti.ThetaLift.DescentPair.namingUnit`). The last condition says that no scaled label, `c_w`
with its roots multiplied by `a_w⁻¹` (`TauCeti.ThetaLift.DescentPair.scaledLabel`), has the root
`1`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting`: lift settings.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting.mem_auxiliaryPrimePlaces`: the chosen
  places of a lift setting are auxiliary places of `D`.
* `TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting.rank_le_two_mul`: the rank `n` of `V` is at
  most `2 n_m`, `n_m = k + m (t + 1)` with `k = r + 1 - m`.
* `TauCeti.OneSidedBound.AdmissibleData.IsLiftSetting.not_isRoot_one_scaledLabel`: no scaled
  label has the root `1`.

## Attribution

Adapted from `New.Selmer.IsLiftSetting`, `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace`
(`src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`) of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
twist is a tame character of the data; here it is any tame character with its modulus.
-/

public section

open IsDedekindDomain NumberField Polynomial TauCeti.GlobalNumberFields TauCeti.ThetaLift
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable {K : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))) → Type*} [∀ w, CommRing (K w)]
  [∀ w, Nontrivial (K w)] [∀ w : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
    Algebra (IsLocalRing.ResidueField (w.adicCompletionIntegers (P.hostField (22 * D.e)))) (K w)]

variable {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ}

/-- A descent pair `O` for the host of `D`, with labels `c = (c_w)` at its chosen places, is a
**lift setting** for the tame character `ξ` with modulus `Q`, relative to characters `T_w` of
extensions `K_w` of the residue fields, if:
* its chosen places are the auxiliary places of `D` and its twist places are `Q`;
* its tame part is `ω ^ j ψ_ξ` for some `1 ≤ j ≤ m`, `m = 2 ^ D.e`, with `ω` the auxiliary
  residue characters of `D` and `ψ_ξ` the residue characters of `ξ`;
* the rank `r_O = #r` of `W` and the difference `t_O = n - r_O` are odd, with `r_O ≤ r` and
  `t_O ≤ 5 r` for `r = 3 ^ D.e'`;
* each `c_w` is a label of degree `r_O`;
* over each of the two auxiliary primes `p₀`, `p₁` some chosen place `w` has `r_O = r` and `c_w`
  primitive, or `r_O = 1` and `c_w = X - 1`;
* each `T_w` is `1` at no unit of the residue field `k_w` at `w` other than `1`, so that `T_w`
  names each character of `k_wˣ` by a unit (`MulChar.thetaCharMulEquiv`);
* no `c_w` vanishes at the unit of `k_w` that names, through `T_w`, the tame part of `O` at `w`.
  With the labels scaled by the inverse of these units, this says that no scaled label has the
  root `1`. -/
structure IsLiftSetting (T : ∀ w, MulChar (K w) ℂ)
    (O : DescentPair (P.hostCMType (22 * D.e)) r n)
    (c : ∀ w : O.chosen, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))[X])
    {Q : Finset (HeightOneSpectrum (𝓞 E))}
    (ξ : NormOneTameCharacter (NumberField.maximalRealSubfield E) E Q) : Prop where
  /-- The chosen places are the auxiliary places of `D`. -/
  chosen_eq : O.chosen = D.auxiliaryPrimePlaces
  /-- The twist places are the modulus of `ξ`. -/
  twist_eq : O.twist = Q
  /-- The tame part is `ω ^ j ψ_ξ` for some `1 ≤ j ≤ m`. -/
  exists_tamePart_eq : ∃ j ∈ Finset.Icc 1 (2 ^ D.e), ∀ w,
    O.tamePart w = D.completedAuxiliaryResidueChar w.val ^ j * ξ.residueCharacterAt w.val
  /-- The rank of `W` is odd. -/
  odd_card : Odd (Fintype.card r)
  /-- The difference of the ranks of `V` and `W` is odd. -/
  odd_sub_card : Odd (n - Fintype.card r)
  /-- The rank of `W` is at most `r`. -/
  card_le : Fintype.card r ≤ 3 ^ D.e'
  /-- The difference of the ranks is at most `5 r`. -/
  sub_card_le : n - Fintype.card r ≤ 5 * 3 ^ D.e'
  /-- Each `c_w` is a label. -/
  isLabel (w : O.chosen) : SecondMoment.IsLabel (c w)
  /-- Each `c_w` has degree `#r`. -/
  natDegree_eq (w : O.chosen) : (c w).natDegree = Fintype.card r
  /-- Over each auxiliary prime, some chosen place carries a primitive label of degree `r`, or
  the label `X - 1` of degree one. -/
  exists_isPrimitivePolynomial_or_eq_X_sub_one (i : Fin 2) : ∃ w : O.chosen,
    w.val.asIdeal.LiesOver (Ideal.span {(D.auxiliaryPrime i : ℤ)}) ∧
      (Fintype.card r = 3 ^ D.e' ∧ (c w).IsPrimitivePolynomial ∨
        Fintype.card r = 1 ∧ c w = (X - 1 : Polynomial _))
  /-- Each `T_w` is `1` at no unit of `k_w` other than `1`, so that `T_w` names the characters
  of `k_wˣ` by units (`MulChar.thetaCharMulEquiv`). -/
  eq_one_of_apply_eq_one (w : O.chosen) :
    ∀ x : (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ,
      T w.val (algebraMap (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (K w.val) x) =
        1 → x = 1
  /-- No `c_w` vanishes at the unit `a_w` naming, through `T_w`, the tame part at `w`
  (`DescentPair.namingUnit`); equivalently, the scaled label does not have the root `1`
  (`IsLiftSetting.not_isRoot_one_scaledLabel`). -/
  not_isRoot (w : O.chosen) :
    ¬ (c w).IsRoot (O.namingUnit w (T w.val) (eq_one_of_apply_eq_one w))

namespace IsLiftSetting

variable {D} {T : ∀ w, MulChar (K w) ℂ} {O : DescentPair (P.hostCMType (22 * D.e)) r n}
  {c : ∀ w : O.chosen,
    (IsLocalRing.ResidueField (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))[X]}
  {Q : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
  {ξ : NormOneTameCharacter (NumberField.maximalRealSubfield (P.hostField (22 * D.e)))
    (P.hostField (22 * D.e)) Q}

/-- The chosen places of a lift setting are auxiliary places of `D`. -/
theorem mem_auxiliaryPrimePlaces (h : D.IsLiftSetting T O c ξ) (w : O.chosen) :
    w.val ∈ D.auxiliaryPrimePlaces :=
  by rw [← h.chosen_eq]; exact w.prop

/-- The rank `n` of `V` in a lift setting is at most `2 n_m`, with `n_m = k + m (t + 1)`,
`k = r + 1 - m`, `m = 2 ^ D.e`, `r = 3 ^ D.e'` and `t = 5 r`. -/
theorem rank_le_two_mul (h : D.IsLiftSetting T O c ξ) :
    n ≤ 2 * (3 ^ D.e' + 1 - 2 ^ D.e + 2 ^ D.e * (5 * 3 ^ D.e' + 1)) := by
  have hn : n ≤ 3 ^ D.e' + 5 * 3 ^ D.e' := by
    have := h.card_le; have := h.sub_card_le; omega
  have hm : 1 ≤ 2 ^ D.e := Nat.one_le_two_pow
  have hle : 5 * 3 ^ D.e' + 1 ≤ 2 ^ D.e * (5 * 3 ^ D.e' + 1) := Nat.le_mul_of_pos_left _ hm
  omega

/-- In a lift setting, no scaled label (`DescentPair.scaledLabel`) has the root `1`. -/
theorem not_isRoot_one_scaledLabel (h : D.IsLiftSetting T O c ξ) (w : O.chosen) :
    ¬ (O.scaledLabel w (T w.val) (h.eq_one_of_apply_eq_one w) (c w)).IsRoot 1 := by
  rw [DescentPair.isRoot_one_scaledLabel_iff]
  exact h.not_isRoot w

end IsLiftSetting

end TauCeti.OneSidedBound.AdmissibleData
