/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid.Exponent

/-!
# Checks: the exponent map and the lowest-weight characters of the positive parahoric monoid

Let `O` be a discrete valuation ring with fraction field `L`, `ϖ` the image of a uniformizer, and
let `K` be the maximal ideal. The lowest-weight scaling character `α` of a weight `λ` is the weight
character `TauCeti.positiveParahoricCharacter` of the single unit `ϖ` and the weight row
`w₀ λ = λ ∘ w₀⁻¹`, where `w₀` reverses all the indices.

* For `λ = 0` the character is trivial.
* An element of the parahoric `𝒬` has exponent zero and `α = 1`.
* For `GL₂` with two blocks of size one and `λ = (x, y)`, the cocharacter `ν = (1, 0)` has
  `α(ν(ϖ)) = ϖ ^ y`.
* For `GL₄` with two blocks of size two and `λ = (1, 1, 0, 0)`, the cocharacter
  `ν = (1, 1, 0, 0)` has `α(ν(ϖ)) = 1`. Reversing `λ` within each block instead of reversing all
  the indices gives the weight row `(1, 1, 0, 0)` and the value `ϖ ^ 2`: the full reversal and the
  blockwise reversal give different characters.
-/

public section

open Matrix IsLocalRing

namespace TauCeti.Examples.PositiveParahoricExponent

/-- The ranking of `Fin 4` into two blocks of size two. -/
abbrev twoBlocks (i : Fin 4) : ℕ := (i : ℕ) / 2

/-- The cocharacter `(1, 1, 0, 0)`, with exponent `1` on the first block and `0` on the second. -/
abbrev firstBlock (c : ℕ) : ℤ := if c = 0 then 1 else 0

/-- The cocharacter `(1, 1, 0, 0)` is positive. -/
theorem antitone_firstBlock : Antitone firstBlock := fun c d hcd ↦ by
  unfold firstBlock
  split_ifs <;> omega

variable {O L : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L]
  [Algebra O L] [IsFractionRing O L] {π : O} (hπ : Irreducible π) {ϖ : Lˣ}
  (hϖ : algebraMap O L π = ϖ)

include hπ hϖ

/-- For the zero weight, the weight character is trivial. -/
example {I β : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] (b : I → β) :
    positiveParahoricCharacter b (maximalIdeal O) (ringJacobson_eq_maximalIdeal O).ge hπ hϖ
      (fun _ : Unit ↦ ϖ) 0 = 1 := by
  simp

/-- An element of the parahoric `𝒬` has exponent zero and character value `1`. -/
example {I β : Type*} [Fintype I] [DecidableEq I] [LinearOrder β] (b : I → β) (μ : Unit → I → ℤ)
    {q : GL I O} (hq : q ∈ blockCongruenceSubgroup b ⊤ (maximalIdeal O)) :
    positiveParahoricExponent b _ (ringJacobson_eq_maximalIdeal O).ge hπ hϖ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 ∧
      positiveParahoricCharacter b _ (ringJacobson_eq_maximalIdeal O).ge hπ hϖ (fun _ ↦ ϖ) μ
        ⟨GeneralLinearGroup.map (algebraMap O L) q, map_mem_positiveParahoricMonoid hq ϖ⟩ = 1 := by
  simp [hq]

/-- For `GL₂` with two blocks of size one and weight `λ = (x, y)`, the cocharacter `(1, 0)` has
lowest-weight character value `ϖ ^ y`. -/
example (x y : ℤ) (ha : Antitone ![(1 : ℤ), 0]) :
    positiveParahoricCharacter (id : Fin 2 → Fin 2) (maximalIdeal O)
        (ringJacobson_eq_maximalIdeal O).ge hπ hϖ (fun _ : Unit ↦ ϖ)
        (fun _ i ↦ ![x, y] (Fin.rev i))
        ⟨blockCocharacter id ϖ ![1, 0], blockCocharacter_mem_positiveParahoricMonoid ϖ ha⟩ =
      ϖ ^ y := by
  simp [dotProduct, Fin.sum_univ_two]

/-- For `GL₄` with two blocks of size two and `λ = (1, 1, 0, 0)`, the cocharacter `(1, 1, 0, 0)`
has lowest-weight character value `1`: the reversed weight `(0, 0, 1, 1)` pairs to zero with it. -/
example :
    positiveParahoricCharacter twoBlocks (maximalIdeal O) (ringJacobson_eq_maximalIdeal O).ge hπ hϖ
        (fun _ : Unit ↦ ϖ) (fun _ i ↦ ![1, 1, 0, 0] (Fin.rev i))
        ⟨blockCocharacter twoBlocks ϖ firstBlock,
          blockCocharacter_mem_positiveParahoricMonoid ϖ antitone_firstBlock⟩ = 1 := by
  simp [antitone_firstBlock, dotProduct, Fin.sum_univ_four]

/-- Reversing `λ = (1, 1, 0, 0)` within each block of size two leaves it unchanged, and the
corresponding weight character sends the cocharacter `(1, 1, 0, 0)` to `ϖ ^ 2`, not `1`. -/
example :
    positiveParahoricCharacter twoBlocks (maximalIdeal O) (ringJacobson_eq_maximalIdeal O).ge hπ hϖ
        (fun _ : Unit ↦ ϖ) (fun _ i ↦ ![1, 1, 0, 0] (finAddFlip (m := 2) (n := 2) (Fin.rev i)))
        ⟨blockCocharacter twoBlocks ϖ firstBlock,
          blockCocharacter_mem_positiveParahoricMonoid ϖ antitone_firstBlock⟩ = ϖ ^ 2 := by
  -- The block exchange sends `3` to `1` and `2` to `0`.
  have h₃ : finAddFlip (m := 2) (n := 2) 3 = 1 := finAddFlip_apply_mk_right (by norm_num) _
  have h₂ : finAddFlip (m := 2) (n := 2) 2 = 0 := finAddFlip_apply_mk_right (by norm_num) _
  simp [antitone_firstBlock, dotProduct, Fin.sum_univ_four, h₃, h₂]

end TauCeti.Examples.PositiveParahoricExponent
