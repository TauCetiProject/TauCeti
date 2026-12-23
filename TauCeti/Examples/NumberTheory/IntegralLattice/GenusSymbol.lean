/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.IntegralLattice.Symbol.WellFormed

/-!
# Checks: well-formed genus symbols of rank one

The lattice `⟨3⟩` has the `2`-adic symbol `1_3^{-1}` and the `3`-adic symbol `3^{+1}`, of
`3`-excess `1 · (3 - 1) = 2`, and signature `(1, 0)`: the oddity formula reads `1 + 2 = 3`.
Likewise `⟨5⟩` has the symbols `1_5^{-1}` and `5^{+1}`, of `5`-excess `4`, and `1 + 4 = 5`. This
file tests the well-formedness conditions of `TauCeti.GenusSymbol.IsWellFormed` on the genus
symbols `1_t^{ε₂ 1} q^{ε₃ 1}` of signature `(1, 0)` and determinant an odd prime `q`
(`TauCeti.Examples.GenusSymbol.rankOne`). Such a symbol is well formed exactly when
(`TauCeti.Examples.GenusSymbol.isWellFormed_rankOne_iff`)

* its `2`-adic term is legal: `t` is odd and `ε₂ = χ₈(t)`, so that the term is `1_{±1}^{+1}` or
  `1_{±3}^{-1}`;
* its signs are those forced by the determinant `q`: `ε₂ = χ₈(q)` and `ε₃ = (1 | q) = +1`;
* the oddity formula holds: `t = 1 + (q - 1) + 4·[ε₃ = -1]`.

For `q = 3` the second and third clauses are independent, tested on symbols with legal terms
(`TauCeti.Examples.GenusSymbol.isWellFormed_rankOne_three_iff`):

* `1_3^{-1} 3^{+1}`, the symbol of `⟨3⟩`, is well formed
  (`TauCeti.Examples.GenusSymbol.isWellFormed_rankOne_three_true_three_false`);
* `1_5^{-1} 3^{+1}` has the forced signs and fails only the oddity formula, `1 + 2 ≢ 5`
  (`TauCeti.Examples.GenusSymbol.not_isWellFormed_rankOne_three_true_five_false`);
* `1_7^{+1} 3^{-1}` satisfies the oddity formula, since `3^{-1}` has `3`-excess `2 + 4 = 6` and
  `1 + 6 = 7`, but has the opposite signs at both primes
  (`TauCeti.Examples.GenusSymbol.not_isWellFormed_rankOne_three_false_seven_true`).

The `2`-adic terms `1_3^{+1}` and `1_1^{-1}` are illegal, so the symbols containing them are
rejected before either clause is read
(`TauCeti.Examples.GenusSymbol.not_isWellFormed_rankOne_three_false_three`,
`TauCeti.Examples.GenusSymbol.not_isWellFormed_rankOne_three_true_one`). Finally
`1_5^{-1} 5^{+1}`, the symbol of `⟨5⟩`, is well formed
(`TauCeti.Examples.GenusSymbol.isWellFormed_rankOne_five_true_five_false`).

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* D. Allcock, I. Gal and A. Mark, *The Conway–Sloane calculus for 2-adic lattices*,
  L'Enseignement Math. 66 (2020), §5.
-/

public section

open ZMod TauCeti TauCeti.GenusSymbol

namespace TauCeti.Examples.GenusSymbol

/-- The `2`-adic symbol `1_t^{ε 1}`: one constituent, of scale `1`, rank one and type I, with
sign `ε` (`true` for `-1`) and oddity `t`. -/
noncomputable def twoAdicRankOne (ε : Bool) (t : ZMod (2 ^ 3)) : TwoAdicSymbol where
  toDyadicJordanProfile := DyadicJordanProfile.unaryTypeI 0
  sign i := decide (i = 0) && ε
  oddity i := if i = 0 then t else 0
  sign_eq_false_of_ranks_eq_zero i hi := by
    have : i ≠ 0 := by
      rintro rfl
      simp at hi
    simp [this]
  oddity_eq_zero_of_notMem_typeI i hi := by
    rw [DyadicJordanProfile.unaryTypeI_typeI, Finset.mem_singleton] at hi
    simp [hi]

/-- The `p`-adic symbol `p^{ε 1}`: one constituent, of scale `p` and rank one, with sign `ε`
(`true` for `-1`). -/
noncomputable def oddPadicRankOne (ε : Bool) : OddPadicSymbol where
  ranks := Finsupp.single 1 1
  sign i := decide (i = 1) && ε
  sign_eq_false_of_ranks_eq_zero i hi := by
    have : i ≠ 1 := by
      rintro rfl
      simp at hi
    simp [this]

/-- The genus symbol `1_t^{ε₂ 1} q^{ε₃ 1}` of signature `(1, 0)`, of determinant `q` when `q` is
an odd prime. -/
noncomputable def rankOne (q : ℕ) (ε₂ : Bool) (t : ZMod (2 ^ 3)) (ε₃ : Bool) : GenusSymbol where
  sigPos := 1
  sigNeg := 0
  twoAdic := twoAdicRankOne ε₂ t
  oddPadic := Finsupp.single q (oddPadicRankOne ε₃)

variable {q : ℕ} {ε₂ ε₃ : Bool} {t : ZMod (2 ^ 3)}

private theorem oddPadicRankOne_ne_zero : oddPadicRankOne ε₃ ≠ 0 := fun h ↦ by
  simpa [oddPadicRankOne] using congrArg (fun S : OddPadicSymbol ↦ S.ranks 1) h

private theorem support_rankOne : (rankOne q ε₂ t ε₃).oddPadic.support = {q} :=
  Finsupp.support_single _ oddPadicRankOne_ne_zero

private theorem determinant_rankOne : (rankOne q ε₂ t ε₃).determinant = q := by
  rw [determinant_def, support_rankOne]
  simp [rankOne, twoAdicRankOne, oddPadicRankOne, Finsupp.weight_single]

/-- **The well-formedness conditions in rank one.** For an odd prime `q`, the symbol
`1_t^{ε₂ 1} q^{ε₃ 1}` of signature `(1, 0)` and determinant `q` is well formed exactly when its
`2`-adic term is legal, its signs are those forced by the determinant, `ε₂ = χ₈(q)` and
`ε₃ = (1 | q) = +1`, and it satisfies the oddity formula `t = 1 + (q - 1) + 4·[ε₃ = -1]`. -/
theorem isWellFormed_rankOne_iff (hq : q.Prime) :
    (rankOne q ε₂ t ε₃).IsWellFormed ↔
      (ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) t = 1 ∧ χ₈ t = if ε₂ then -1 else 1) ∧
      ((χ₈ q = if ε₂ then -1 else 1) ∧ ε₃ = false) ∧
        t = (q : ZMod (2 ^ 3)) + if ε₃ then 4 else 0 := by
  -- At `q = 2` both sides fail: `2` is not an odd prime, and `χ₈(2) = 0`.
  rcases eq_or_ne q 2 with rfl | hq2
  · refine iff_of_false (fun h ↦ h.ne_two 2 (by simp [support_rankOne]) rfl) fun h ↦ ?_
    have h2 := h.2.1.1
    cases ε₂ <;> revert h2 <;> decide
  have h8 (x : ZMod (2 ^ 3)) : 1 + ((q : ZMod (2 ^ 3)) - 1 + x) = (q : ZMod (2 ^ 3)) + x := by
    ring
  rw [isWellFormed_iff, TwoAdicSymbol.isWellFormed_iff]
  simp only [support_rankOne, determinant_rankOne, Finset.mem_singleton, forall_eq,
    TwoAdicSymbol.totalOddity_def, OddPadicSymbol.excess_def, OddPadicSymbol.excessAt_def]
  simp [rankOne, twoAdicRankOne, oddPadicRankOne, rank_def, Finsupp.weight_single, h8, hq, hq2,
    jacobiSym.one_left, hq.ne_zero, and_assoc]

/-- The determinant-`3` case of `TauCeti.Examples.GenusSymbol.isWellFormed_rankOne_iff`: as
`χ₈(3) = -1`, the symbol `1_t^{ε₂ 1} 3^{ε₃ 1}` is well formed exactly when its `2`-adic term is
legal, `ε₂ = -1`, `ε₃ = +1`, and `t = 3 + 4·[ε₃ = -1]`. -/
theorem isWellFormed_rankOne_three_iff :
    (rankOne 3 ε₂ t ε₃).IsWellFormed ↔
      (ZMod.castHom (by decide : 2 ∣ 2 ^ 3) (ZMod 2) t = 1 ∧ χ₈ t = if ε₂ then -1 else 1) ∧
      (ε₂ = true ∧ ε₃ = false) ∧ t = 3 + if ε₃ then 4 else 0 := by
  rw [isWellFormed_rankOne_iff Nat.prime_three]
  cases ε₂ <;> simp

/-- **`⟨3⟩`: the symbol `1_3^{-1} 3^{+1}` is well formed.** -/
theorem isWellFormed_rankOne_three_true_three_false : (rankOne 3 true 3 false).IsWellFormed :=
  isWellFormed_rankOne_three_iff.mpr (by decide)

/-- **`1_5^{-1} 3^{+1}` fails only the oddity formula.** Its `2`-adic term is legal and its signs
are those forced by the determinant `3`, but `1 + 2 ≢ 5`. -/
theorem not_isWellFormed_rankOne_three_true_five_false : ¬(rankOne 3 true 5 false).IsWellFormed :=
  fun h ↦ absurd (isWellFormed_rankOne_three_iff.mp h).2.2 (by decide)

/-- **`1_7^{+1} 3^{-1}` fails only the sign products.** Its `2`-adic term is legal and it
satisfies the oddity formula, `1 + 6 ≡ 7`, but both of its signs are the opposite of those forced
by the determinant `3`. -/
theorem not_isWellFormed_rankOne_three_false_seven_true : ¬(rankOne 3 false 7 true).IsWellFormed :=
  fun h ↦ absurd (isWellFormed_rankOne_three_iff.mp h).2.1 (by decide)

/-- **`1_3^{+1}` is illegal**: a rank-one `2`-adic term of oddity `3` has sign `χ₈(3) = -1`. -/
theorem not_isWellFormed_rankOne_three_false_three : ¬(rankOne 3 false 3 ε₃).IsWellFormed :=
  fun h ↦ absurd (isWellFormed_rankOne_three_iff.mp h).1.2 (by decide)

/-- **`1_1^{-1}` is illegal**: a rank-one `2`-adic term of oddity `1` has sign `χ₈(1) = +1`. -/
theorem not_isWellFormed_rankOne_three_true_one : ¬(rankOne 3 true 1 ε₃).IsWellFormed :=
  fun h ↦ absurd (isWellFormed_rankOne_three_iff.mp h).1.2 (by decide)

/-- **`⟨5⟩`: the symbol `1_5^{-1} 5^{+1}` is well formed.** Here `χ₈(5) = -1` and the oddity
formula reads `1 + 4 = 5`. -/
theorem isWellFormed_rankOne_five_true_five_false : (rankOne 5 true 5 false).IsWellFormed :=
  (isWellFormed_rankOne_iff Nat.prime_five).mpr (by decide)

end TauCeti.Examples.GenusSymbol
