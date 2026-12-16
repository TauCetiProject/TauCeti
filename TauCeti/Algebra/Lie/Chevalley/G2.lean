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
# Chevalley structure constants in local G₂ configurations

This file studies integer structure constants in local G₂ configurations of roots `α` and `β`.

* `RootPairing.g2_short_long_coefficients_isUnit` assumes that `α + β`, `2α + β` and `3α + β`
  are roots of a finite crystallographic root pairing over a domain of characteristic zero,
  for any integer table `N` with `|N i j| = p i j + 1` whenever `αᵢ + αⱼ` is a root,
  where `p i j` is `RootPairing.chainBotCoeff`. It shows that the four coefficients
  `c = N α β`, `d = c (N α (α + β) / 2)`, `a = d (N α (2α + β) / 3)` and
  `b = d c (N (2α + β) (α + β) / 3)` of the short–long collection formula are units of `ℤ`.

For a table of integer Chevalley structure constants, it gives the absolute values of the
constants occurring in two such configurations:

* `RootPairing.ChevalleyConstants.natAbs_structConst_of_triple_chain` assumes that `α + β`,
  `2α + β` and `3α + β` are roots. It derives that `3α + 2β` is a root from
  `RootPairing.root_add_root_mem_range_root_of_three_le_chainTopCoeff`; in this configuration
  `⟨β, α^∨⟩ = -3` by `RootPairing.pairingIn_eq_neg_three_of_three_le_chainTopCoeff`.
* `RootPairing.ChevalleyConstants.natAbs_structConst_of_g2_short_pair` assumes that `α + β`,
  `2α + β` and `α + 2β` are roots.

No other root sums are assumed, and the root pairing may have further components.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
-/

public section

namespace RootPairing

variable {ι R X Y : Type*} [Finite ι] [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {P : RootPairing ι R X Y} [P.IsCrystallographic] {α β γ δ ε : ι}

/-- Let `N` be an integer table with `|N i j| = p i j + 1` whenever `αᵢ + αⱼ` is a root, where
`p i j` is `RootPairing.chainBotCoeff`. If `α + β`, `2α + β` and `3α + β` are roots, the four
coefficients `c`, `d`, `a` and `b` of the short–long collection formula are units of `ℤ`, that
is, each is `1` or `-1`. The divisions are taken in `ℤ`. Every table
`c : P.ChevalleyConstants` satisfies the hypothesis on `N` by
`RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem g2_short_long_coefficients_isUnit {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    let c := N α β
    let d := c * (N α γ / 2)
    let a := d * (N α δ / 3)
    let b := d * c * (N δ γ / 3)
    IsUnit c ∧ IsUnit d ∧ IsUnit a ∧ IsUnit b := by
  have h := P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chainBotCoeff_of_three_le_chainTopCoeff h hγ hδ
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ
  have hc := Int.natAbs_eq_iff.mp (hN hγ)
  have hd := Int.natAbs_eq_iff.mp (hN hδ)
  have ha := Int.natAbs_eq_iff.mp (hN hε)
  have hb := Int.natAbs_eq_iff.mp (hN hζ)
  simp only [h₁, h₂, h₃, h₄, Nat.reduceAdd, Nat.cast_ofNat] at hc hd ha hb
  rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [hc, hd, ha, hb]

end RootPairing

namespace RootPairing.ChevalleyConstants

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
  {P : RootPairing ι ℤ X Y} (c : P.ChevalleyConstants) {α β γ δ ε : ι}

/-- In the triple string `β, α + β, 2α + β, 3α + β`, the constants of `(α, β)`, `(α, α + β)`,
`(α, 2α + β)` and `(2α + β, α + β)` have absolute values `1`, `2`, `3` and `3`. -/
theorem natAbs_structConst_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    (c.structConst α β).natAbs = 1 ∧ (c.structConst α γ).natAbs = 2 ∧
      (c.structConst α δ).natAbs = 3 ∧ (c.structConst δ γ).natAbs = 3 := by
  have h := P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chainBotCoeff_of_three_le_chainTopCoeff h hγ hδ
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ
  rw [c.natAbs_structConst hγ, c.natAbs_structConst hδ, c.natAbs_structConst hε,
    c.natAbs_structConst hζ, h₁, h₂, h₃, h₄]
  decide

/-- If `α + β`, `2α + β` and `α + 2β` are roots, the constants of `(α, β)`, `(α, α + β)` and
`(α + β, β)` have absolute values `2`, `3` and `3`. -/
theorem natAbs_structConst_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    (c.structConst α β).natAbs = 2 ∧ (c.structConst α γ).natAbs = 3 ∧
      (c.structConst γ β).natAbs = 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ hδ)
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add
      (hγ.trans (add_comm _ _)) (hε.trans (add_comm _ _))) hγ
  rw [c.natAbs_structConst hγ, c.natAbs_structConst hδ, c.natAbs_structConst hε, h₁, h₂, h₃]
  decide

end RootPairing.ChevalleyConstants
