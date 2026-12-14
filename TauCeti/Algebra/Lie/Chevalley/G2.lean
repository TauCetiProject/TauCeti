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

For a table of integer Chevalley structure constants, this file gives the absolute values of the
constants occurring in two G₂ configurations of roots `α` and `β`:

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
