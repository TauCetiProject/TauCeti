/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.B2.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.CharacterMap
public import TauCeti.LinearAlgebra.RootSystem.Isogeny.Special

/-!
# The character map of the exceptional isogeny of type `B₂`

The exceptional isogeny `τ` of the simply connected Chevalley group `G_sc(B₂)` in characteristic
two was constructed on the elementary subgroup `E(K)` in
`TauCeti/Algebra/AlgebraicGroup/Chevalley/Endomorphism/SpecialIsogeny/B2/Basic.lean`. This file
computes its action on the torus points and proves that it acts on them through the character map
of the root-datum special isogeny `TauCeti.DynkinType.b2SpecialIsogeny`
(`b2SpecialIsogeny.weightMap`).
-/

public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.DynkinType

universe u

/-- The exponent of the special isogeny at the simple roots of `B₂`: `1` at the long simple root
and `2` at the short one. -/
private def b2SimpleExponent (i : Fin (B 2).rank) : ℕ :=
  if (B 2).IsLongSimpleRoot i then 1 else 2

/-- The squared root length at the image of a simple node under the length-exchanging permutation
agrees with `b2SimpleExponent`. -/
private theorem b2SimpleExponent_eq_rootLength (i : Fin (B 2).rank) :
    b2SimpleExponent i = (B 2).rootLength (lengthPermRankTwo i) := by
  have h : ∀ j : Fin 2, b2SimpleExponent j = (B 2).rootLength (lengthPermRankTwo j) := by
    intro j
    fin_cases j <;>
      simp [b2SimpleExponent, rootLength_B, isLongSimpleRoot_B,
        lengthPermRankTwo_apply_zero, lengthPermRankTwo_apply_one]
  exact h i

/-- **The character map of the exceptional isogeny of type `B₂`.** The exceptional isogeny `τ`
of the elementary subgroup of `G_sc(B₂)` over a field of characteristic two acts on the torus
parametrization of `G_sc(B₂)` through the character map `b2SpecialIsogeny.weightMap` of the
root-datum special isogeny. -/
theorem isCharacterMap_b2ChevalleySpecialIsogeny (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2] :
    TauCeti.IsCharacterMap (scChevalleyTorusPoints (B 2) ht K)
      (b2ChevalleySpecialIsogeny ht K)
      (b2SpecialIsogeny.weightMap) := by
  refine TauCeti.isCharacterMap_iff.mpr fun s => Subtype.ext ?_
  let f : ((B 2).scChevalleyDatum ht).elementarySubgroup K →*
      ((B 2).scChevalleyDatum ht).points K :=
    (((B 2).scChevalleyDatum ht).elementarySubgroup K).subtype.comp (b2ChevalleySpecialIsogeny ht K)
  let σ : Equiv.Perm (Fin (B 2).rank) := lengthPermRankTwo
  have hσ : (B 2).IsSpecialNodePerm σ := isSpecialNodePerm_B2
  have h := map_mk_scChevalleyTorusPoints_of_rootSubgroupPoints (t := B 2) (ht := ht) (A := K)
    f (σ := σ) (c := fun _ => 1) (e := b2SimpleExponent) ?_ ?_ ?_
      (b2SpecialIsogeny.weightMap) ?_ s
  · rw [coe_scChevalleyTorusPoints_apply]
    simpa only [f, MonoidHom.comp_apply, Subgroup.coe_subtype] using h
  · -- `(-1) ^ e_i = -1` in characteristic two.
    intro i
    simp [CharTwo.neg_eq]
  · -- Positive simple root subgroups.
    intro i u
    have hi := b2ChevalleySpecialIsogeny_simpleIndex ht K (σ := σ) hσ i u
    simpa only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, b2SimpleExponent,
      Units.val_one, one_mul] using congrArg Subtype.val hi
  · -- Negative simple root subgroups.
    intro i u
    have hi := b2ChevalleySpecialIsogeny_reflectionPerm_simpleIndex ht K (σ := σ) hσ i u
    simpa only [f, MonoidHom.comp_apply, Subgroup.coe_subtype, b2SimpleExponent,
      Units.val_one, inv_one, one_mul] using congrArg Subtype.val hi
  · -- The weight map coordinates.
    intro χ i
    calc b2SpecialIsogeny.weightMap χ i
        = (B 2).rootLength (lengthPermRankTwo i) * χ (lengthPermRankTwo i) :=
          b2SpecialIsogeny_weightMap_apply χ i
      _ = b2SimpleExponent i * χ (σ i) := by
          rw [b2SimpleExponent_eq_rootLength]
          rfl

/-- **The action of the exceptional isogeny of type `B₂` on the torus points of `G_sc(B₂)`**:
`τ` sends the torus parameter `s` to `torusPointMap b2SpecialIsogeny.weightMap s`. -/
theorem b2ChevalleySpecialIsogeny_torusPoints (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2] (s : Fin 2 → Kˣ) :
    b2ChevalleySpecialIsogeny ht K (scChevalleyTorusPoints (B 2) ht K s) =
      scChevalleyTorusPoints (B 2) ht K
        (TauCeti.torusPointMap b2SpecialIsogeny.weightMap s) :=
  (TauCeti.isCharacterMap_iff.mp (isCharacterMap_b2ChevalleySpecialIsogeny ht K)) s

end TauCeti.DynkinType
