/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Endomorphism.SpecialIsogeny.B2.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.CharacterMap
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

/-! ## The two nodes of `B₂` -/

/-- The first node of `B₂`, as an index in `Fin (B 2).rank`. -/
private def b2Node0 : Fin (B 2).rank := ⟨0, by simp [DynkinType.rank]⟩

/-- The second node of `B₂`, as an index in `Fin (B 2).rank`. -/
private def b2Node1 : Fin (B 2).rank := ⟨1, by simp [DynkinType.rank]⟩

/-- The length-exchanging permutation of the two nodes of `B₂`, as a permutation of
`Fin (B 2).rank`. -/
private def b2SpecialNodePerm : Equiv.Perm (Fin (B 2).rank) := lengthPermRankTwo

/-- The length-exchanging permutation is a special node permutation of `B₂`. -/
private theorem isSpecialNodePerm_b2SpecialNodePerm :
    (B 2).IsSpecialNodePerm b2SpecialNodePerm :=
  isSpecialNodePerm_B2

/-- The length-exchanging permutation of `B₂` sends the first node to the second. -/
private theorem b2SpecialNodePerm_b2Node0 : b2SpecialNodePerm b2Node0 = b2Node1 := by
  change lengthPermRankTwo (0 : Fin 2) = (1 : Fin 2)
  exact lengthPermRankTwo_apply_zero

/-- The length-exchanging permutation of `B₂` sends the second node to the first. -/
private theorem b2SpecialNodePerm_b2Node1 : b2SpecialNodePerm b2Node1 = b2Node0 := by
  change lengthPermRankTwo (1 : Fin 2) = (0 : Fin 2)
  exact lengthPermRankTwo_apply_one

/-- The long simple root of `B₂` is the first node. -/
private theorem b2IsLongSimpleRoot_iff_val_eq_zero (i : Fin (B 2).rank) :
    (B 2).IsLongSimpleRoot i ↔ (i : ℕ) = 0 := by
  have hi : (i : ℕ) < 2 := by simpa using i.isLt
  rw [isLongSimpleRoot_B]
  omega

/-- The first node of `B₂` is long. -/
private theorem isLongSimpleRoot_b2Node0 : (B 2).IsLongSimpleRoot b2Node0 :=
  (b2IsLongSimpleRoot_iff_val_eq_zero b2Node0).mpr rfl

/-- The second node of `B₂` is short. -/
private theorem not_isLongSimpleRoot_b2Node1 : ¬ (B 2).IsLongSimpleRoot b2Node1 := by
  rw [b2IsLongSimpleRoot_iff_val_eq_zero]
  simp [b2Node1]

/-! ## Action on Steinberg elements and simple coroots -/

/-- The exceptional isogeny of type `B₂` in characteristic two sends Steinberg's element
`n_γ(s)` to `n_{γ'}(s ^ q(γ))`, where `γ' = b2SpecialRootPerm γ` and
`q(γ) = b2SpecialRootExponent γ`. -/
theorem b2ChevalleySpecialIsogeny_weylElement (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2]
    (γ : Fin (B 2).numRoots) (s : Kˣ) :
    b2ChevalleySpecialIsogeny ht K
        ⟨((B 2).scChevalleyDatum ht).weylElement γ K s,
          ((B 2).scChevalleyDatum ht).weylElement_mem_elementarySubgroup K γ s⟩ =
      ⟨((B 2).scChevalleyDatum ht).weylElement (b2SpecialRootPerm γ) K
          (s ^ b2SpecialRootExponent γ),
        ((B 2).scChevalleyDatum ht).weylElement_mem_elementarySubgroup K _ _⟩ := by
  have hprod :
      (⟨((B 2).scChevalleyDatum ht).weylElement γ K s,
        ((B 2).scChevalleyDatum ht).weylElement_mem_elementarySubgroup K γ s⟩ :
        ((B 2).scChevalleyDatum ht).elementarySubgroup K) =
      (⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (s : K)),
        ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ :
        ((B 2).scChevalleyDatum ht).elementarySubgroup K) *
      (⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints
          (((B 2).simplyConnectedRootDatum ht).reflectionPerm γ γ) K
          (ofAdd (-((s⁻¹ : Kˣ) : K))),
        ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ :
        ((B 2).scChevalleyDatum ht).elementarySubgroup K) *
      (⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (s : K)),
        ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ :
        ((B 2).scChevalleyDatum ht).elementarySubgroup K) := by
    apply Subtype.ext
    simp [ChevalleyDatum.weylElement_def]
  have hτ :
      b2ChevalleySpecialIsogeny ht K
        ⟨((B 2).scChevalleyDatum ht).weylElement γ K s,
          ((B 2).scChevalleyDatum ht).weylElement_mem_elementarySubgroup K γ s⟩ =
      b2ChevalleySpecialIsogeny ht K
        ((⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (s : K)),
          ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ :
          ((B 2).scChevalleyDatum ht).elementarySubgroup K) *
        (⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints
            (((B 2).simplyConnectedRootDatum ht).reflectionPerm γ γ) K
            (ofAdd (-((s⁻¹ : Kˣ) : K))),
          ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K _ _⟩ :
          ((B 2).scChevalleyDatum ht).elementarySubgroup K) *
        (⟨((B 2).scChevalleyDatum ht).rootSubgroupPoints γ K (ofAdd (s : K)),
          ((B 2).scChevalleyDatum ht).rootSubgroupPoints_mem_elementarySubgroup K γ _⟩ :
          ((B 2).scChevalleyDatum ht).elementarySubgroup K)) :=
    congrArg (b2ChevalleySpecialIsogeny ht K) hprod
  rw [hτ]
  simp only [map_mul, b2ChevalleySpecialIsogeny_rootSubgroupPoints]
  apply Subtype.ext
  simp only [ChevalleyDatum.weylElement_def, Subgroup.coe_mul,
    b2SpecialRootPerm_reflectionPerm_self ht γ,
    b2SpecialRootExponent_reflectionPerm_self ht γ]
  congr 1
  simp [CharTwo.neg_eq]

/-- The exceptional isogeny of type `B₂` sends the simple coroot value `h_{αᵢ}(s)` to
`h_{α_{σ i}}(s ^ eᵢ)`, where `σ` is the special node permutation and `eᵢ` is `1` at the long
simple root and `2` at the short one. -/
theorem b2ChevalleySpecialIsogeny_simpleCorootPoints (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2]
    {σ : Equiv.Perm (Fin (B 2).rank)} (hσ : (B 2).IsSpecialNodePerm σ)
    (i : Fin (B 2).rank) (s : Kˣ) :
    b2ChevalleySpecialIsogeny ht K
        ⟨((B 2).scChevalleyDatum ht).simpleCorootPoints i K s,
          ((B 2).scChevalleyDatum ht).simpleCorootPoints_mem_elementarySubgroup K i s⟩ =
      ⟨((B 2).scChevalleyDatum ht).simpleCorootPoints (σ i) K
          (s ^ if (B 2).IsLongSimpleRoot i then 1 else 2),
        ((B 2).scChevalleyDatum ht).simpleCorootPoints_mem_elementarySubgroup K (σ i) _⟩ := by
  let D := (B 2).scChevalleyDatum ht
  let E := D.elementarySubgroup K
  have hL : (⟨D.simpleCorootPoints i K s,
        D.simpleCorootPoints_mem_elementarySubgroup K i s⟩ : E) =
      (⟨D.weylElement ((B 2).simpleIndex ht i) K s,
          D.weylElement_mem_elementarySubgroup K _ s⟩ : E) *
        (⟨D.weylElement ((B 2).simpleIndex ht i) K 1,
          D.weylElement_mem_elementarySubgroup K _ 1⟩ : E)⁻¹ := by
    apply Subtype.ext
    exact D.simpleCorootPoints_eq_weylElement_mul_inv (A := K) i s
  have hR : (⟨D.simpleCorootPoints (σ i) K
        (s ^ if (B 2).IsLongSimpleRoot i then 1 else 2),
      D.simpleCorootPoints_mem_elementarySubgroup K (σ i) _⟩ : E) =
      (⟨D.weylElement ((B 2).simpleIndex ht (σ i)) K
          (s ^ if (B 2).IsLongSimpleRoot i then 1 else 2),
        D.weylElement_mem_elementarySubgroup K _ _⟩ : E) *
        (⟨D.weylElement ((B 2).simpleIndex ht (σ i)) K 1,
          D.weylElement_mem_elementarySubgroup K _ 1⟩ : E)⁻¹ := by
    apply Subtype.ext
    exact D.simpleCorootPoints_eq_weylElement_mul_inv (A := K) (σ i) _
  rw [hL, hR, map_mul, map_inv]
  rw [b2ChevalleySpecialIsogeny_weylElement ht K ((B 2).simpleIndex ht i) s,
    b2ChevalleySpecialIsogeny_weylElement ht K ((B 2).simpleIndex ht i) 1,
    b2SpecialRootPerm_simpleIndex ht hσ i, b2SpecialRootExponent_simpleIndex ht i, one_pow]

/-! ## Action on the torus -/

/-- The torus parametrization of `G_sc(B₂)`, valued in the elementary subgroup where the
exceptional isogeny acts. -/
noncomputable def b2ChevalleyTorusPoints (ht : (B 2).Valid) (K : Type u) [CommRing K] :
    (Fin (B 2).rank → Kˣ) →* ((B 2).scChevalleyDatum ht).elementarySubgroup K where
  toFun s := ⟨((B 2).scChevalleyDatum ht).torusPoints K s,
    (B 2).scChevalleyDatum_torusPoints_mem_elementarySubgroup ht K s⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' s t := Subtype.ext (map_mul _ s t)

/-- The underlying point of `b2ChevalleyTorusPoints ht K s` is `D.torusPoints K s`. -/
theorem b2ChevalleyTorusPoints_apply (ht : (B 2).Valid) (K : Type u) [CommRing K]
    (s : Fin (B 2).rank → Kˣ) :
    (b2ChevalleyTorusPoints ht K s :
        ((B 2).scChevalleyDatum ht).elementarySubgroup K) =
      ⟨((B 2).scChevalleyDatum ht).torusPoints K s,
        (B 2).scChevalleyDatum_torusPoints_mem_elementarySubgroup ht K s⟩ :=
  (rfl)

/-- The torus points of `G_sc(B₂)` factor in node order into the simple coroot values. -/
private theorem b2ChevalleyTorusPoints_eq_prod_simpleCorootPoints (ht : (B 2).Valid)
    (K : Type u) [CommRing K] (s : Fin (B 2).rank → Kˣ) :
    b2ChevalleyTorusPoints ht K s =
      (List.ofFn fun i : Fin (B 2).rank =>
        (⟨((B 2).scChevalleyDatum ht).simpleCorootPoints i K (s i),
          ((B 2).scChevalleyDatum ht).simpleCorootPoints_mem_elementarySubgroup K i
            (s i)⟩ :
          ((B 2).scChevalleyDatum ht).elementarySubgroup K)).prod := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_list_prod]
  simp only [List.map_ofFn, Function.comp_def]
  exact (B 2).scChevalleyDatum_torusPoints_eq_prod_simpleCorootPoints ht K s

/-- The product of the two entries of `List.ofFn` on the two nodes of `B₂`. -/
private theorem list_prod_ofFn_rankB2 {M : Type*} [Monoid M] (f : Fin (B 2).rank → M) :
    (List.ofFn f).prod = f b2Node0 * f b2Node1 := by
  change (List.ofFn (fun i : Fin 2 => f (Fin.cast (rank_B 2).symm i))).prod =
    f (Fin.cast (rank_B 2).symm 0) * f (Fin.cast (rank_B 2).symm 1)
  rw [List.ofFn_succ', List.ofFn_succ', List.ofFn_zero]
  simp

/-- The first coordinate of the torus parameter pulled back along the special isogeny of `B₂`. -/
private theorem torusPointMap_b2SpecialIsogeny_weightMap_node0 {K : Type u} [CommRing K]
    (s : Fin (B 2).rank → Kˣ) :
    TauCeti.torusPointMap b2SpecialIsogeny.weightMap s b2Node0 = s b2Node1 ^ 2 := by
  change TauCeti.torusPointMap b2SpecialIsogeny.weightMap
      (fun i : Fin 2 => s (Fin.cast (rank_B 2).symm i)) (0 : Fin 2) =
    s (Fin.cast (rank_B 2).symm 1) ^ 2
  simp [TauCeti.torusPointMap_apply, TauCeti.torusCharacter_def,
    b2SpecialIsogenyMatrix_def, Fin.prod_univ_two]

/-- The second coordinate of the torus parameter pulled back along the special isogeny of `B₂`. -/
private theorem torusPointMap_b2SpecialIsogeny_weightMap_node1 {K : Type u} [CommRing K]
    (s : Fin (B 2).rank → Kˣ) :
    TauCeti.torusPointMap b2SpecialIsogeny.weightMap s b2Node1 = s b2Node0 := by
  change TauCeti.torusPointMap b2SpecialIsogeny.weightMap
      (fun i : Fin 2 => s (Fin.cast (rank_B 2).symm i)) (1 : Fin 2) =
    s (Fin.cast (rank_B 2).symm 0)
  simp [TauCeti.torusPointMap_apply, TauCeti.torusCharacter_def,
    b2SpecialIsogenyMatrix_def, Fin.prod_univ_two]

/-- The exceptional isogeny of type `B₂` acts on the torus points of `G_sc(B₂)` through the
character map of the root-datum special isogeny. -/
theorem b2ChevalleySpecialIsogeny_torusPoints (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2] (s : Fin (B 2).rank → Kˣ) :
    b2ChevalleySpecialIsogeny ht K (b2ChevalleyTorusPoints ht K s) =
      b2ChevalleyTorusPoints ht K
        (TauCeti.torusPointMap b2SpecialIsogeny.weightMap s) := by
  let D := (B 2).scChevalleyDatum ht
  let E := D.elementarySubgroup K
  have h0 := b2ChevalleySpecialIsogeny_simpleCorootPoints (ht := ht) K
    (σ := b2SpecialNodePerm) isSpecialNodePerm_b2SpecialNodePerm b2Node0 (s b2Node0)
  have h1 := b2ChevalleySpecialIsogeny_simpleCorootPoints (ht := ht) K
    (σ := b2SpecialNodePerm) isSpecialNodePerm_b2SpecialNodePerm b2Node1 (s b2Node1)
  have h0' : b2ChevalleySpecialIsogeny ht K
      (⟨D.simpleCorootPoints b2Node0 K (s b2Node0),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node0 (s b2Node0)⟩ : E) =
      (⟨D.simpleCorootPoints b2Node1 K (s b2Node0),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node1 (s b2Node0)⟩ : E) := by
    convert h0 using 2
    dsimp only [D]
    rw [b2SpecialNodePerm_b2Node0]
    simp [isLongSimpleRoot_b2Node0]
  have h1' : b2ChevalleySpecialIsogeny ht K
      (⟨D.simpleCorootPoints b2Node1 K (s b2Node1),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node1 (s b2Node1)⟩ : E) =
      (⟨D.simpleCorootPoints b2Node0 K (s b2Node1 ^ 2),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node0 (s b2Node1 ^ 2)⟩ : E) := by
    convert h1 using 2
    dsimp only [D]
    rw [b2SpecialNodePerm_b2Node1]
    simp [not_isLongSimpleRoot_b2Node1]
  have hcomm :
      (⟨D.simpleCorootPoints b2Node1 K (s b2Node0),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node1 (s b2Node0)⟩ : E) *
      (⟨D.simpleCorootPoints b2Node0 K (s b2Node1 ^ 2),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node0 (s b2Node1 ^ 2)⟩ : E) =
      (⟨D.simpleCorootPoints b2Node0 K (s b2Node1 ^ 2),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node0 (s b2Node1 ^ 2)⟩ : E) *
      (⟨D.simpleCorootPoints b2Node1 K (s b2Node0),
        D.simpleCorootPoints_mem_elementarySubgroup K b2Node1 (s b2Node0)⟩ : E) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [D.simpleCorootPoints_eq_torusPoints b2Node1 K (s b2Node0),
      D.simpleCorootPoints_eq_torusPoints b2Node0 K (s b2Node1 ^ 2)]
    exact ((Commute.all _ _).map (D.torusPoints K)).eq
  rw [b2ChevalleyTorusPoints_eq_prod_simpleCorootPoints ht K s,
    b2ChevalleyTorusPoints_eq_prod_simpleCorootPoints ht K
      (TauCeti.torusPointMap b2SpecialIsogeny.weightMap s), map_list_prod]
  simp only [List.map_ofFn, Function.comp_def]
  rw [list_prod_ofFn_rankB2, list_prod_ofFn_rankB2]
  rw [h0', h1', torusPointMap_b2SpecialIsogeny_weightMap_node0 s,
    torusPointMap_b2SpecialIsogeny_weightMap_node1 s, hcomm]

/-- **The character map of the exceptional isogeny of type `B₂`.** The exceptional isogeny
`τ` of the elementary subgroup of `G_sc(B₂)` over a field of characteristic two acts on the
torus points of `G_sc(B₂)` through the character map `b2SpecialIsogeny.weightMap` of the
root-datum special isogeny. -/
theorem b2ChevalleySpecialIsogeny_isCharacterMap (ht : (B 2).Valid)
    (K : Type u) [Field K] [CharP K 2] :
    TauCeti.IsCharacterMap (b2ChevalleyTorusPoints ht K)
      (b2ChevalleySpecialIsogeny ht K)
      (b2SpecialIsogeny.weightMap) :=
  TauCeti.isCharacterMap_iff.mpr (b2ChevalleySpecialIsogeny_torusPoints ht K)

end TauCeti.DynkinType
