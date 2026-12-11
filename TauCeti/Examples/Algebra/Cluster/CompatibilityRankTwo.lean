/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Compatibility.ClusterComplex
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.LinearAlgebra.RootSystem.RankTwo

/-!
# Almost-positive roots and compatibility degrees in rank two

The rational root systems of types `A₂`, `B₂` and `G₂` have `5`, `6` and `8` almost-positive roots.
In `A₂` the root `s₁(α₀) = α₀ + α₁` has compatibility degree `1` with `-α₀`, while `-α₀` and `α₁`
are compatible. In `B₂`, with `α₀` long and `α₁` short, the root `s₁(α₀) = α₀ + 2 α₁` shows that
the compatibility degree is not symmetric: `(-α₁ || s₁(α₀)) = 2` but `(s₁(α₀) || -α₁) = 1`.
-/

public section

namespace TauCeti.DynkinType

/-- The rational root system of a valid Dynkin type `t` has `t.rank + t.numRoots / 2`
almost-positive roots. -/
theorem natCard_almostPosRoots_rationalBase (t : DynkinType) (ht : t.Valid) :
    Nat.card (t.rationalBase ht).almostPosRoots = t.rank + t.numRoots / 2 := by
  rw [RootPairing.Base.natCard_almostPosRoots_eq_card_support_add_div_two, ← Fintype.card_coe,
    Fintype.card_congr (t.simpleSupportEquiv ht).symm, Fintype.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Type `A₂` has `5` almost-positive roots. -/
theorem natCard_almostPosRoots_A_two (ht : (A 2).Valid := by decide) :
    Nat.card ((A 2).rationalBase ht).almostPosRoots = 5 := by
  rw [natCard_almostPosRoots_rationalBase]
  simp [rank, numRoots]

/-- Type `B₂` has `6` almost-positive roots. -/
theorem natCard_almostPosRoots_B_two (ht : (B 2).Valid := by decide) :
    Nat.card ((B 2).rationalBase ht).almostPosRoots = 6 := by
  rw [natCard_almostPosRoots_rationalBase]
  simp [rank, numRoots]

/-- Type `G₂` has `8` almost-positive roots. -/
theorem natCard_almostPosRoots_G2 (ht : G2.Valid := by decide) :
    Nat.card (G2.rationalBase ht).almostPosRoots = 8 := by
  rw [natCard_almostPosRoots_rationalBase]
  simp [rank, numRoots]

/-- In `A₂`, the root `s₁(α₀) = α₀ + α₁` has compatibility degree `1` with `-α₀`. -/
theorem compatibilityDegree_almostPosNegativeSimple_reflectionPerm_eq_one_A_two
    (ht : (A 2).Valid := by decide) {β : ((A 2).rationalBase ht).almostPosRoots}
    (hβ : (β : Fin (A 2).numRoots) = ((A 2).rationalRootSystem ht).reflectionPerm
      ((A 2).simpleSupportEquiv ht (1 : Fin 2)) ((A 2).simpleSupportEquiv ht (0 : Fin 2))) :
    ((A 2).rationalBase ht).compatibilityDegree
      (((A 2).rationalBase ht).almostPosNegativeSimple
        ((A 2).simpleSupportEquiv ht (0 : Fin 2))) β = 1 := by
  have h01 : (A 2).simpleSupportEquiv ht (0 : Fin 2) ≠ (A 2).simpleSupportEquiv ht (1 : Fin 2) :=
    (A 2).simpleSupportEquiv ht |>.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  rw [RootPairing.Base.compatibilityDegree_almostPosNegativeSimple, hβ,
    RootPairing.Base.rootCoefficients_reflectionPerm_coe, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne h01, sub_zero]
  simp

/-- In `A₂`, the roots `-α₀` and `α₁` are compatible. -/
theorem compatible_almostPosNegativeSimple_almostPosSimple_A_two (ht : (A 2).Valid := by decide) :
    ((A 2).rationalBase ht).Compatible
      (((A 2).rationalBase ht).almostPosNegativeSimple ((A 2).simpleSupportEquiv ht (0 : Fin 2)))
      (((A 2).rationalBase ht).almostPosSimple ((A 2).simpleSupportEquiv ht (1 : Fin 2))) :=
  (RootPairing.Base.compatible_almostPosNegativeSimple_almostPosSimple_iff _ _ _).mpr
    ((A 2).simpleSupportEquiv ht |>.injective.ne (by decide : (0 : Fin 2) ≠ 1))

/-- In `B₂`, with `α₀` long and `α₁` short, the root `s₁(α₀) = α₀ + 2 α₁` has compatibility
degree `2` with `-α₁`. -/
theorem compatibilityDegree_almostPosNegativeSimple_reflectionPerm_eq_two_B_two
    (ht : (B 2).Valid := by decide) {β : ((B 2).rationalBase ht).almostPosRoots}
    (hβ : (β : Fin (B 2).numRoots) = ((B 2).rationalRootSystem ht).reflectionPerm
      ((B 2).simpleSupportEquiv ht (1 : Fin 2)) ((B 2).simpleSupportEquiv ht (0 : Fin 2))) :
    ((B 2).rationalBase ht).compatibilityDegree
      (((B 2).rationalBase ht).almostPosNegativeSimple
        ((B 2).simpleSupportEquiv ht (1 : Fin 2))) β = 2 := by
  rw [RootPairing.Base.compatibilityDegree_almostPosNegativeSimple_of_coe_eq_reflectionPerm _ hβ,
    (B 2).cartanMatrix_rationalBase ht (0 : Fin 2) (1 : Fin 2), cartanMatrix_B_two_eq]
  simp

/-- In `B₂`, with `α₀` long and `α₁` short, the root `s₁(α₀) = α₀ + 2 α₁` has compatibility
degree `1` against `-α₁`, so `(-α₁ || s₁(α₀)) = 2 ≠ 1 = (s₁(α₀) || -α₁)`. -/
theorem compatibilityDegree_reflectionPerm_almostPosNegativeSimple_eq_one_B_two
    (ht : (B 2).Valid := by decide) {β : ((B 2).rationalBase ht).almostPosRoots}
    (hβ : (β : Fin (B 2).numRoots) = ((B 2).rationalRootSystem ht).reflectionPerm
      ((B 2).simpleSupportEquiv ht (1 : Fin 2)) ((B 2).simpleSupportEquiv ht (0 : Fin 2))) :
    ((B 2).rationalBase ht).compatibilityDegree β
      (((B 2).rationalBase ht).almostPosNegativeSimple
        ((B 2).simpleSupportEquiv ht (1 : Fin 2))) = 1 := by
  rw [RootPairing.Base.compatibilityDegree_of_coe_eq_reflectionPerm_almostPosNegativeSimple _ hβ,
    (B 2).cartanMatrix_rationalBase ht (1 : Fin 2) (0 : Fin 2), cartanMatrix_B_two_eq]
  simp

end TauCeti.DynkinType
