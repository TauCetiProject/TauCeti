/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Dioph.NormalForm
public import TauCeti.NumberTheory.Dioph.PolyCode.Normalize
public import TauCeti.NumberTheory.Dioph.RE

/-!
# Checks for effective polynomial coding and witness search

These examples record the conventions of `TauCeti.PolyCode`, `TauCeti.decodeNatTuple`, and
`Dioph.rePred`:

* The code for `X - 2` evaluates to `-2` at zero, retaining signed integer coefficients.
* The code for free `X` minus witness `Y` distinguishes the two variable blocks, and
  `PolyCode.normalizeBlock` preserves evaluation and block separation.
* With zero witnesses (`m = 0`), `decodeNatTuple 0 0 = []`, the existential predicate
  `∃ y : Fin 0 → ℕ, …` holds at a root rather than collapsing to an empty search space, and
  deciding vanishing is primitive recursive.
* The even natural numbers form a recursively enumerable set, obtained from
  `TauCeti.Examples.Dioph.dioph_even` via `Dioph.rePred`.
-/

public section

namespace TauCeti.Examples.Dioph

open PolyCode

/-- The code for `X - 2` in one variable. -/
def xSubTwo : PolyCode (Fin 1) :=
  sub (var 0) (const 2)

/-- `X - 2` evaluates to `-2` at zero, retaining signed integer coefficients. -/
theorem eval_xSubTwo_zero : xSubTwo.eval ![0] = -2 := by
  simp [xSubTwo]

/-- The code for free `X` minus witness `Y` in `Fin 1 ⊕ Fin 1`. -/
def freeSubWitness : PolyCode (Fin 1 ⊕ Fin 1) :=
  sub (var (.inl 0)) (var (.inr 0))

/-- Free `X` minus witness `Y` distinguishes the two variable blocks, and
`PolyCode.normalizeBlock` preserves evaluation. -/
theorem eval_freeSubWitness_and_normalizeBlock :
    freeSubWitness.eval (Sum.elim ![5] ![2]) = 3 ∧
      freeSubWitness.eval (Sum.elim ![2] ![5]) = -3 ∧
      freeSubWitness.normalizeBlock.eval (Sum.elim ![5] ![2]) = 3 := by
  refine ⟨by simp [freeSubWitness], by simp [freeSubWitness], ?_⟩
  simp [freeSubWitness]

/-- A zero-witness code `X - 3` in `Fin 1 ⊕ Fin 0`. -/
def zeroWitnessCode : PolyCode (Fin 1 ⊕ Fin 0) :=
  sub (var (.inl 0)) (const 3)

/-- An empty witness block is evaluated once at `[]`, not treated as an empty search space, and
deciding vanishing is primitive recursive. -/
theorem zeroWitnessCode_checks :
    decodeNatTuple 0 0 = [] ∧
      (∃ y : Fin 0 → ℕ, zeroWitnessCode.evalNat (Sum.elim ![3] y) = 0) ∧
      PrimrecPred fun x : Fin 1 → ℕ => zeroWitnessCode.evalNat (Sum.elim x Fin.elim0) = 0 :=
  ⟨decodeNatTuple_zero 0, ⟨Fin.elim0, by simp [zeroWitnessCode]⟩,
    PolyCode.primrecPred_evalNat_zero_witness zeroWitnessCode⟩

/-- The even natural numbers form a recursively enumerable set, by `Dioph.rePred`. -/
theorem rePred_even : REPred fun x : Fin 1 → ℕ => Even (x 0) :=
  dioph_even.rePred

end TauCeti.Examples.Dioph
