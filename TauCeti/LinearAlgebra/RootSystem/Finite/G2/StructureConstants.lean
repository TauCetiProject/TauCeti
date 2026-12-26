/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Chain
import TauCeti.LinearAlgebra.RootSystem.Finite.DoubleChain
import TauCeti.LinearAlgebra.RootSystem.Finite.G2.RootString

/-!
# Integer structure constants in local G₂ configurations

This file studies integer structure constants in local G₂ configurations of roots `α` and `β`.
The results apply to any integer table `N` with `|N i j| = p i j + 1` whenever
`αᵢ + αⱼ` is a root, where `p i j` is `RootPairing.chainBotCoeff`, over a finite crystallographic
root pairing over a domain of characteristic zero. Every table `c : P.ChevalleyConstants`
satisfies this hypothesis by `RootPairing.ChevalleyConstants.natAbs_structConst`, and the pinned
constants `t.structureConstant ht` of a valid Dynkin type satisfy it by
`TauCeti.DynkinType.natAbs_structureConstant`.

* `RootPairing.natAbs_of_triple_chain` assumes that `α + β`, `2α + β` and `3α + β` are roots.
  It derives that `3α + 2β` is a root from
  `RootPairing.root_add_root_mem_range_root_of_three_le_chainTopCoeff`, and gives the absolute
  values of `N` at `(α, β)`, `(α, α + β)`, `(α, 2α + β)` and `(2α + β, α + β)`; in this
  configuration `⟨β, α^∨⟩ = -3` by `RootPairing.pairingIn_eq_neg_three_of_three_le_chainTopCoeff`.
* `RootPairing.g2_short_long_coefficients_isUnit` shows, in the same configuration, that the four
  coefficients `c = N α β`, `d = c (N α (α + β) / 2)`, `a = d (N α (2α + β) / 3)` and
  `b = d c (N (2α + β) (α + β) / 3)` of the short–long collection formula are units of `ℤ`.
* `RootPairing.natAbs_of_g2_short_pair` assumes that `α + β`, `2α + β` and `α + 2β` are roots,
  and gives the absolute values of `N` at `(α, β)`, `(α, α + β)` and `(α + β, β)`.
* `RootPairing.mul_ediv_cancel_of_triple_chain` and `RootPairing.mul_ediv_cancel_of_g2_short_pair`
  show in the two configurations that the divisions by `2` and by `3` in the coefficients of the
  collection formulas are exact in `ℤ`.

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
`p i j` is `RootPairing.chainBotCoeff`. In the triple string `β, α + β, 2α + β, 3α + β`, the
entries of `N` at `(α, β)`, `(α, α + β)`, `(α, 2α + β)` and `(2α + β, α + β)` have absolute
values `1`, `2`, `3` and `3`. Every table `c : P.ChevalleyConstants` satisfies the hypothesis
on `N` by `RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem natAbs_of_triple_chain {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    (N α β).natAbs = 1 ∧ (N α γ).natAbs = 2 ∧ (N α δ).natAbs = 3 ∧ (N δ γ).natAbs = 3 := by
  have h := P.three_le_chainTopCoeff_of_root_eq_add hγ hδ hε
  obtain ⟨h₁, h₂, h₃, h₄⟩ := chainBotCoeff_of_three_le_chainTopCoeff h hγ hδ
  obtain ⟨ζ, hζ⟩ := root_add_root_mem_range_root_of_three_le_chainTopCoeff h hγ hδ
  rw [hN hγ, hN hδ, hN hε, hN hζ, h₁, h₂, h₃, h₄]
  decide

/-- Let `N` be an integer table with `|N i j| = p i j + 1` whenever `αᵢ + αⱼ` is a root, where
`p i j` is `RootPairing.chainBotCoeff`. If `α + β`, `2α + β` and `3α + β` are roots, the entry of
`N` at `(α, α + β)` is even, and the entries at `(α, 2α + β)` and `(2α + β, α + β)` are divisible
by three, so the divisions in the coefficients of the short–long collection formula are exact. -/
theorem mul_ediv_cancel_of_triple_chain {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) :
    2 * (N α γ / 2) = N α γ ∧ 3 * (N α δ / 3) = N α δ ∧ 3 * (N δ γ / 3) = N δ γ := by
  have := natAbs_of_triple_chain hN hγ hδ hε
  omega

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
  obtain ⟨hc, hd, ha, hb⟩ := natAbs_of_triple_chain hN hγ hδ hε
  rcases Int.natAbs_eq_iff.mp hc with hc | hc <;> rcases Int.natAbs_eq_iff.mp hd with hd | hd <;>
    rcases Int.natAbs_eq_iff.mp ha with ha | ha <;> rcases Int.natAbs_eq_iff.mp hb with hb | hb <;>
    norm_num [hc, hd, ha, hb]

/-- Let `N` be an integer table with `|N i j| = p i j + 1` whenever `αᵢ + αⱼ` is a root, where
`p i j` is `RootPairing.chainBotCoeff`. If `α + β`, `2α + β` and `α + 2β` are roots, the entries
of `N` at `(α, β)`, `(α, α + β)` and `(α + β, β)` have absolute values `2`, `3` and `3`. Every
table `c : P.ChevalleyConstants` satisfies the hypothesis on `N` by
`RootPairing.ChevalleyConstants.natAbs_structConst`. -/
theorem natAbs_of_g2_short_pair {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    (N α β).natAbs = 2 ∧ (N α γ).natAbs = 3 ∧ (N γ β).natAbs = 3 := by
  obtain ⟨h₁, h₂, h₃⟩ := chainBotCoeff_of_two_le_chainTopCoeff_of_two_le_chainTopCoeff_swap
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add hγ hδ)
    (P.two_le_chainTopCoeff_of_root_eq_add_of_root_eq_add
      (hγ.trans (add_comm _ _)) (hε.trans (add_comm _ _))) hγ
  rw [hN hγ, hN hδ, hN hε, h₁, h₂, h₃]
  decide

/-- Let `N` be an integer table with `|N i j| = p i j + 1` whenever `αᵢ + αⱼ` is a root, where
`p i j` is `RootPairing.chainBotCoeff`. If `α + β`, `2α + β` and `α + 2β` are roots, the entry of
`N` at `(α, β)` is even, and the entries at `(α, α + β)` and `(α + β, β)` are divisible by three,
so the divisions in the coefficients of the short-pair collection formula are exact. -/
theorem mul_ediv_cancel_of_g2_short_pair {N : ι → ι → ℤ}
    (hN : ∀ {i j k : ι}, P.root k = P.root i + P.root j →
      (N i j).natAbs = P.chainBotCoeff i j + 1)
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    2 * (N α β / 2) = N α β ∧ 3 * (N α γ / 3) = N α γ ∧ 3 * (N γ β / 3) = N γ β := by
  have := natAbs_of_g2_short_pair hN hγ hδ hε
  omega

end RootPairing
