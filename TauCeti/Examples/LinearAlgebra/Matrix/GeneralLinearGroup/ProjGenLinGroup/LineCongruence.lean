/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.LineCongruence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Data.Nat.Factorization.Basic

/-!
# The levels `Γ_p ⊇ Γ₁` of `PGL₂` over the fields of five and seven elements

For a prime `p`, the level `Γ_p ⊆ PGL₂` modulo an ideal `I` is the image of the matrices
`g ≡ (a ∗; 0 d)` modulo `I` whose diagonal ratio `d / a` has `p`-power order in `(R ⧸ I)ˣ`, that
is, `TauCeti.projLineCongruenceSubgroupOf 0 (CommGroup.primaryComponent (R ⧸ I)ˣ p)`; the level
`Γ₁` is the case of ratio `1`. Over a residue field of `q` elements the index `[Γ_p : Γ₁]` is the
largest power of `p` dividing `q - 1`, and `Γ₁ ⊊ Γ_p` exactly when `p ∣ q - 1`. This file checks
these statements over `𝔽₇ = ZMod 7` and `𝔽₅ = ZMod 5`, at the ideal `⊥`:

* `TauCeti.relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent_zmod_seven_three`: for
  `q = 7` and `p = 3` the index is `3`, the `3`-part of `6`, not its prime-to-`3` part `2`.
* `TauCeti.mk_diagonal_one_two_mem_projLineCongruenceSubgroupOf_primaryComponent_three`,
  `TauCeti.mk_diagonal_one_two_notMem_projLineCongruenceSubgroupOf_bot`,
  `TauCeti.mk_diagonal_one_neg_one_mem_projLineCongruenceSubgroupOf_primaryComponent_two` and
  `TauCeti.mk_diagonal_one_neg_one_notMem_projLineCongruenceSubgroupOf_bot`: over `𝔽₇`, the
  classes of `diag(1, 2)` and `diag(1, -1)` lie in `Γ₃` and `Γ₂` respectively, but not in `Γ₁`,
  since `2` has order `3` and `-1` has order `2` modulo `7`.
* For `q = 5` and `p = 3`, `Γ₃ = Γ₁`, since `3 ∤ 4`; this is, in the namespace `TauCeti`,
`projLineCongruenceSubgroupOf_primaryComponent_three_zmod_five_eq_projLineCongruenceSubgroupOf_bot`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §9.0.1.
-/

public section

open Matrix

namespace TauCeti

/-- **`[Γ₃ : Γ₁] = 3` over `𝔽₇`.** The index of `Γ₁` in `Γ₃` in `PGL₂(𝔽₇)` is the `3`-part `3`
of `#𝔽₇ˣ = 6`. -/
theorem relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent_zmod_seven_three :
    (projLineCongruenceSubgroupOf (0 : Fin 2)
        (⊥ : Subgroup (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ)).relIndex
      (projLineCongruenceSubgroupOf (0 : Fin 2)
        (CommGroup.primaryComponent (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ 3)) = 3 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : (⊥ : Ideal (ZMod 7)).IsMaximal := Ideal.bot_isMaximal (K := ZMod 7)
  rw [relIndex_projLineCongruenceSubgroupOf_bot_primaryComponent_of_isMaximal 0 bot_le
      Nat.prime_three, Nat.card_congr (RingEquiv.quotientBot (ZMod 7)).toEquiv, Nat.card_zmod,
    show 7 - 1 = 3 ^ 1 * 2 from rfl,
    Nat.prime_three.factorization_pow_mul_of_not_dvd 1 (by norm_num), pow_one]

/-- **`diag(1, 2)` lies in `Γ₃` over `𝔽₇`**, since `2` has order `3` in `𝔽₇ˣ`. -/
theorem mk_diagonal_one_two_mem_projLineCongruenceSubgroupOf_primaryComponent_three :
    ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, ⟨2, 4, by decide, by decide⟩]) ∈
      projLineCongruenceSubgroupOf (0 : Fin 2)
        (CommGroup.primaryComponent (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ 3) := by
  rw [mk_mem_projLineCongruenceSubgroupOf_iff, mem_lineCongruenceSubgroupOf_fin_two_iff]
  refine ⟨by simp, Units.map (Ideal.Quotient.mk ⊥).toMonoidHom ⟨2, 4, by decide, by decide⟩,
    CommGroup.mem_primaryComponent.mpr ⟨1, ?_⟩, by simp⟩
  rw [pow_one, ← map_pow, show (⟨2, 4, by decide, by decide⟩ : (ZMod 7)ˣ) ^ 3 = 1 by decide,
    map_one]

/-- **`diag(1, 2)` does not lie in `Γ₁` over `𝔽₇`**, since `2 ≠ 1` in `𝔽₇`. -/
theorem mk_diagonal_one_two_notMem_projLineCongruenceSubgroupOf_bot :
    ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, ⟨2, 4, by decide, by decide⟩]) ∉
      projLineCongruenceSubgroupOf (0 : Fin 2) (⊥ : Subgroup (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ) := by
  rw [mk_mem_projLineCongruenceSubgroupOf_iff, mem_lineCongruenceSubgroupOf_bot_fin_two_iff]
  simp +decide [Submodule.mem_bot]

/-- **`diag(1, -1)` lies in `Γ₂` over `𝔽₇`**, since `-1` has order `2` in `𝔽₇ˣ`. -/
theorem mk_diagonal_one_neg_one_mem_projLineCongruenceSubgroupOf_primaryComponent_two :
    ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, -1]) ∈
      projLineCongruenceSubgroupOf (0 : Fin 2)
        (CommGroup.primaryComponent (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ 2) := by
  rw [mk_mem_projLineCongruenceSubgroupOf_iff, mem_lineCongruenceSubgroupOf_fin_two_iff]
  exact ⟨by simp, -1, CommGroup.mem_primaryComponent.mpr ⟨1, by simp⟩, by simp⟩

/-- **`diag(1, -1)` does not lie in `Γ₁` over `𝔽₇`**, since `-1 ≠ 1` in `𝔽₇`. -/
theorem mk_diagonal_one_neg_one_notMem_projLineCongruenceSubgroupOf_bot :
    ProjGenLinGroup.mk (GeneralLinearGroup.diagonal ![1, -1]) ∉
      projLineCongruenceSubgroupOf (0 : Fin 2) (⊥ : Subgroup (ZMod 7 ⧸ (⊥ : Ideal (ZMod 7)))ˣ) := by
  rw [mk_mem_projLineCongruenceSubgroupOf_iff, mem_lineCongruenceSubgroupOf_bot_fin_two_iff]
  simp +decide [Submodule.mem_bot]

/-- **`Γ₃ = Γ₁` over `𝔽₅`**, since `3` does not divide `#𝔽₅ˣ = 4`. -/
theorem
  projLineCongruenceSubgroupOf_primaryComponent_three_zmod_five_eq_projLineCongruenceSubgroupOf_bot
    : projLineCongruenceSubgroupOf (0 : Fin 2)
        (CommGroup.primaryComponent (ZMod 5 ⧸ (⊥ : Ideal (ZMod 5)))ˣ 3) =
      projLineCongruenceSubgroupOf (0 : Fin 2)
        (⊥ : Subgroup (ZMod 5 ⧸ (⊥ : Ideal (ZMod 5)))ˣ) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : (⊥ : Ideal (ZMod 5)).IsMaximal := Ideal.bot_isMaximal (K := ZMod 5)
  let := Ideal.Quotient.field (⊥ : Ideal (ZMod 5))
  refine ((projLineCongruenceSubgroupOf_mono 0 bot_le).eq_of_not_lt ?_).symm
  rw [projLineCongruenceSubgroupOf_bot_lt_projLineCongruenceSubgroupOf_primaryComponent_iff 0
      bot_le Nat.prime_three, Nat.card_units,
    Nat.card_congr (RingEquiv.quotientBot (ZMod 5)).toEquiv, Nat.card_zmod]
  norm_num

end TauCeti
