/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
public import TauCeti.Analysis.Complex.Fuchsian.ProperAction
public import Mathlib.Topology.Covering.Quotient

/-!
# The elliptic points of `Γ(N)`

The principal congruence subgroup `Γ(N)` is normal in `SL(2, ℤ)`, so a conjugate of `S` or of
`T⁻¹ S` lies in `Γ(N)` only if `S`, resp. `T⁻¹ S`, does. Both have lower-left entry `1`, which
is divisible by `N` only at level `1`
(`CongruenceSubgroup.dvd_apply_one_zero_of_conj_mem_Gamma`). Hence `Γ(N)` has no elliptic points
for `N ≠ 1`, while `Γ(1)` is all of `SL(2, ℤ)`, with one elliptic point of each order. These are
the counts `ε₂` and `ε₃` of the dimension formulas for `Γ(N)`.

## Main results

* `card_orderTwoElliptic_Gamma`, `card_orderThreeElliptic_Gamma`: the counts `ε₂(Γ(N))` and
  `ε₃(Γ(N))` are `1` at level `1` and `0` at every other level.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §3.9.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-- **The count `ε₂(Γ(N))`**: `Γ(N)` has one elliptic point of order two at level `1`, and none
at any other level. -/
theorem card_orderTwoElliptic_Gamma :
    Nat.card {q : orbitRel.Quotient ((Gamma N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} = if N = 1 then 1 else 0 := by
  split_ifs with hN
  · subst hN
    rw [Gamma_one_top, ← Gamma0_one_top, card_orderTwoElliptic_Gamma0, Nat.card_eq_fintype_card]
    decide
  · exact (Gamma N).card_orderTwoElliptic_map_eq_zero (conj_S_notMem_Gamma hN)

/-- **The count `ε₃(Γ(N))`**: `Γ(N)` has one elliptic point of order three at level `1`, and none
at any other level. -/
theorem card_orderThreeElliptic_Gamma :
    Nat.card {q : orbitRel.Quotient ((Gamma N).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} = if N = 1 then 1 else 0 := by
  split_ifs with hN
  · subst hN
    rw [Gamma_one_top, ← Gamma0_one_top, card_orderThreeElliptic_Gamma0, Nat.card_eq_fintype_card]
    decide
  · exact (Gamma N).card_orderThreeElliptic_map_eq_zero (conj_T_inv_mul_S_notMem_Gamma hN)

end TauCeti

namespace CongruenceSubgroup

variable {N : ℕ}

/-- The effective image of `Γ(N)` acts freely on the upper half-plane away from level one. -/
theorem stabilizer_Gamma_map_eq_bot (hN : N ≠ 1) (z : ℍ) :
    stabilizer ((Gamma N).map sl2zToPSL2R) z = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra hcard
  rcases (Gamma N).exists_smul_eq_of_card_stabilizer_ne_one hcard with
    ⟨γ, rfl, htwo⟩ | ⟨γ, rfl, hthree⟩
  · rw [(Gamma N).card_stabilizer_map_smul_I, ite_eq_right (conj_S_notMem_Gamma hN γ)] at htwo
    omega
  · rw [(Gamma N).card_stabilizer_map_smul_ρ,
      ite_eq_right (conj_T_inv_mul_S_notMem_Gamma hN γ)] at hthree
    omega

/-- The effective principal level action is free away from level one. -/
theorem isCancelSMul_Gamma_map (hN : N ≠ 1) : IsCancelSMul ((Gamma N).map sl2zToPSL2R) ℍ :=
  isCancelSMul_iff_stabilizer_eq_bot.mpr (stabilizer_Gamma_map_eq_bot hN)

/-- Away from level one the effective principal level orbit projection is a quotient covering. -/
theorem isQuotientCoveringMap_quotientMk_Gamma_map (hN : N ≠ 1) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel ((Gamma N).map sl2zToPSL2R) ℍ))
      ((Gamma N).map sl2zToPSL2R) := by
  let := isCancelSMul_Gamma_map hN
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

end CongruenceSubgroup
