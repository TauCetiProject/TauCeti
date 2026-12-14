/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.RootString
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LieAlgebra.Root.StructureConstant
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Embedded
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced

/-!
# Structure constants in type `G₂`

For two short roots of the pinned `G₂` datum whose sum is long, the descending root string has
length two. Thus the native integer Chevalley bracket coefficient is `±3`. This is the
coefficient-three phenomenon behind commutation of those root subgroups in characteristic three.

The root-string calculation is `g2_chainBotCoeff_eq_two_of_short_add_short_eq_long`; the
coefficient formula is
`structureConstant_eq_natCast_or_eq_neg_natCast`.

The long roots form a subsystem of type `A₂`. For the short simple root `α` and the long simple
root `β`, the long roots `ε = 3α + β` and `ζ = 3α + 2β = β + ε` of
`TauCeti.DynkinType.exists_g2_roots` have bracket coefficient `N_{β,ε} = ±1`, and neither
`2β + ε` nor `β + 2ε` is a root (`exists_g2_long_roots`).

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 1, Theorem 1.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
-/

public section

namespace TauCeti.DynkinType

variable {ht : G2.Valid}

/-- The bracket coefficient of two short `G₂` roots with a long sum is `±3`. -/
theorem structureConstant_G2_eq_three_or_eq_neg_three {α β γ : Fin G2.numRoots}
    (hβ : g2Length β = 1) (hγ : g2Length γ = 3)
    (hadd : (G2.simplyConnectedRootDatum ht).root γ =
      (G2.simplyConnectedRootDatum ht).root α + (G2.simplyConnectedRootDatum ht).root β) :
    G2.structureConstant ht α β = 3 ∨ G2.structureConstant ht α β = -3 := by
  have hc : (G2.simplyConnectedRootDatum ht).chainBotCoeff α β = 2 := by
    rw [simplyConnectedRootDatum_G2]
    apply g2_chainBotCoeff_eq_two_of_short_add_short_eq_long α β γ hβ hγ
    rw [simplyConnectedRootDatum_G2] at hadd
    exact hadd.trans (add_comm _ _)
  have h := structureConstant_eq_natCast_or_eq_neg_natCast (t := G2) (ht := ht) ⟨γ, hadd⟩
  rw [hc] at h
  norm_num at h
  exact h

/-- **The long roots of `G₂`.** For the short simple root `α` and the long simple root `β` of
`G₂`, the long roots `ε = 3α + β = s_α β` and `ζ = 3α + 2β = s_β ε` satisfy `ζ = β + ε` with
`N_{β,ε} = ±1`, while `2β + ε` and `β + 2ε` are not roots. -/
theorem exists_g2_long_roots {i j : Fin G2.rank} (hji : G2.cartanMatrix j i = -3) :
    ∃ ε ζ : Fin G2.numRoots,
      (G2.simplyConnectedRootDatum ht).root ζ =
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
          (G2.simplyConnectedRootDatum ht).root ε ∧
      2 • (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
          (G2.simplyConnectedRootDatum ht).root ε ∉
        Set.range (G2.simplyConnectedRootDatum ht).root ∧
      (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
          2 • (G2.simplyConnectedRootDatum ht).root ε ∉
        Set.range (G2.simplyConnectedRootDatum ht).root ∧
      (G2.structureConstant ht (G2.simpleIndex ht j) ε = 1 ∨
        G2.structureConstant ht (G2.simpleIndex ht j) ε = -1) ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht i) ε =
        G2.simpleIndex ht j ∧
      (G2.simplyConnectedRootDatum ht).reflectionPerm (G2.simpleIndex ht j) ζ = ε := by
  obtain ⟨γ, δ, ε, ζ, hγ, hδ, hε, hζ, -, -, hεj, hζε⟩ := exists_g2_roots (ht := ht) hji
  have := G2.isReduced_simplyConnectedRootDatum ht
  have hζ' : (G2.simplyConnectedRootDatum ht).root ζ =
      (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
        (G2.simplyConnectedRootDatum ht).root ε := by
    rw [hζ, hε, hδ, hγ]
    module
  -- `2β + ε = 3γ`, `β + 2ε = 3δ` and `ε - β = 3α` are not roots.
  have hα : 2 • (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
      (G2.simplyConnectedRootDatum ht).root ε ∉
        Set.range (G2.simplyConnectedRootDatum ht).root := by
    have h3 : 2 • (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
        (G2.simplyConnectedRootDatum ht).root ε =
          3 • (G2.simplyConnectedRootDatum ht).root γ := by
      rw [hε, hδ, hγ]
      module
    rw [h3]
    exact (G2.simplyConnectedRootDatum ht).nsmul_notMem_range_root
  have hβ : (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
      2 • (G2.simplyConnectedRootDatum ht).root ε ∉
        Set.range (G2.simplyConnectedRootDatum ht).root := by
    have h3 : (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) +
        2 • (G2.simplyConnectedRootDatum ht).root ε =
          3 • (G2.simplyConnectedRootDatum ht).root δ := by
      rw [hε, hδ, hγ]
      module
    rw [h3]
    exact (G2.simplyConnectedRootDatum ht).nsmul_notMem_range_root
  have hbot : (G2.simplyConnectedRootDatum ht).chainBotCoeff (G2.simpleIndex ht j) ε = 0 := by
    refine (RootPairing.chainBotCoeff_eq_zero_iff (P := G2.simplyConnectedRootDatum ht)).mpr
      (Or.inr ?_)
    have h3 : (G2.simplyConnectedRootDatum ht).root ε -
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht j) =
          3 • (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) := by
      rw [hε, hδ, hγ]
      module
    rw [h3]
    exact (G2.simplyConnectedRootDatum ht).nsmul_notMem_range_root
  have hN : G2.structureConstant ht (G2.simpleIndex ht j) ε = 1 ∨
      G2.structureConstant ht (G2.simpleIndex ht j) ε = -1 := by
    have h := structureConstant_eq_natCast_or_eq_neg_natCast (ht := ht) ⟨ζ, hζ'⟩
    rw [hbot] at h
    simpa using h
  exact ⟨ε, ζ, hζ', hα, hβ, hN, hεj, hζε⟩

end TauCeti.DynkinType
