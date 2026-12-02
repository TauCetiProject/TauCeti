/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString

/-!
# Chevalley structure constants of G₂ configurations

Let `c` be a table of integral Chevalley structure constants on a finite integral root datum,
and let the `α`-string through `β` ascend at least three steps. The table entries at the pairs
`(α, β)`, `(α, α + β)`, `(α, 2α + β)` and `(2α + β, α + β)` have absolute values `1`, `2`, `3`
and `3`. Only the string through the two given roots is restricted, so the datum may have other
components.

The values come from the Chevalley normalization
`RootPairing.ChevalleyConstants.natAbs_structConst` and the descending string lengths in
`TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace RootPairing.ChevalleyConstants

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {α β γ δ : ι}

/-- The first bracket `[e_α, e_β]` of a string ascending at least three steps has coefficient
`±1`. -/
theorem natAbs_structConst_eq_one_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β) :
    (c.structConst α β).natAbs = 1 := by
  obtain ⟨γ, hγ⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (linearIndependent_of_chainTopCoeff_ne_zero (by omega))).mpr (le_trans (by decide : 1 ≤ 3) h)
  have hγ' : P.root γ = P.root α + P.root β := by rw [hγ]; module
  rw [c.natAbs_structConst hγ', chainBotCoeff_eq_zero_of_three_le_chainTopCoeff h]

/-- The second bracket `[e_α, e_{α + β}]` of a string ascending at least three steps has
coefficient `±2`. -/
theorem natAbs_structConst_eq_two_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) : (c.structConst α γ).natAbs = 2 := by
  obtain ⟨δ, hδ⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (linearIndependent_of_chainTopCoeff_ne_zero (by omega))).mpr (le_trans (by decide : 2 ≤ 3) h)
  have hδ' : P.root δ = P.root α + P.root γ := by rw [hδ, hγ]; module
  rw [c.natAbs_structConst hδ', chainBotCoeff_eq_one_of_three_le_chainTopCoeff h hγ]

/-- The third bracket `[e_α, e_{2α + β}]` of a string ascending at least three steps has
coefficient `±3`. -/
theorem natAbs_structConst_eq_three_of_three_le_chainTopCoeff (h : 3 ≤ P.chainTopCoeff α β)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ) :
    (c.structConst α δ).natAbs = 3 := by
  obtain ⟨ε, hε⟩ := (P.root_add_nsmul_mem_range_iff_le_chainTopCoeff
    (linearIndependent_of_chainTopCoeff_ne_zero (by omega))).mpr h
  have hε' : P.root ε = P.root α + P.root δ := by rw [hε, hδ, hγ]; module
  rw [c.natAbs_structConst hε', chainBotCoeff_eq_two_of_three_le_chainTopCoeff h hγ hδ]

/-- The bracket `[e_{2α + β}, e_{α + β}]` of a string ascending at least three steps has
coefficient `±3`. -/
theorem natAbs_structConst_twoShortAddLong_shortAddLong_eq_three_of_three_le_chainTopCoeff
    (h : 3 ≤ P.chainTopCoeff α β) (hγ : P.root γ = P.root α + P.root β)
    (hδ : P.root δ = P.root α + P.root γ) :
    (c.structConst δ γ).natAbs = 3 := by
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ
  rw [c.natAbs_structConst hζ,
    chainBotCoeff_twoShortAddLong_shortAddLong_eq_two_of_three_le_chainTopCoeff h hγ hδ]

end RootPairing.ChevalleyConstants
