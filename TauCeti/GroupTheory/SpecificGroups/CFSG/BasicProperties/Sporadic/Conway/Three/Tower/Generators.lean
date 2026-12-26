/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Conway.Three
import Mathlib.Tactic.FinCases

/-!
# The generators and relators of the presented group of `Co₃` as words

The transcribed presentation `TauCeti.Sporadic.co3Presentation` of the third Conway group,
Djoković's presentation (13.1), has seven involutory generators `a, …, g` and twenty-four
relators. This file names the generators by an index in `Fin 7` and lists the relators as words
in these indices, the form in which a ranked coset enumeration
(`TauCeti.RankedCosetEnumeration`) takes them. Every relator of (13.1) is a product of the
generators without inverses, so no further letters are needed.

## Main definitions

* `TauCeti.Sporadic.co3Gen`: the generator of index `i : Fin 7` of the presented group.
* `TauCeti.Sporadic.co3RelatorWords`: the relators as words in the indices of the generators.

## Main results

* `TauCeti.Sporadic.closure_range_co3Gen`: the generators generate the presented group.
* `TauCeti.Sporadic.prod_map_co3Gen_eq_one`: each relator word has product one.
* `TauCeti.Sporadic.co3Gen_mul_self`, `TauCeti.Sporadic.co3Gen_inv`: each generator is its own
  inverse.

## References

* D. Ž. Djoković, *Presentations of some finite simple groups*, J. Austral. Math. Soc. Ser. A
  **45** (1988), 143–168, presentation (13.1), p. 162.
* The layout follows the file on the presented group of `Suz`,
  `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Tower.Generators`.
-/

public section

namespace TauCeti.Sporadic

/-- The generator of index `i` of the presented group of `Co₃`: the generators `a`, `b`, `c`,
`d`, `e`, `f`, `g` of the source have the indices `0, …, 6`. -/
def co3Gen (i : Fin 7) : co3Presentation.Group :=
  PresentedGroup.of (i.cast co3Presentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem co3Gen_def (i : Fin 7) :
    co3Gen i = PresentedGroup.of (i.cast co3Presentation_generatorCount.symm) := (rfl)

/-- The seven generators generate the presented group of `Co₃`. -/
@[simp]
theorem closure_range_co3Gen : Subgroup.closure (Set.range co3Gen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast co3Presentation_generatorCount, rfl⟩

/-- The twenty-four relators of `TauCeti.Sporadic.co3Presentation` as words in the indices of
the generators, in the order of the transcription: the seven squares, the seven relators
`(ac)²`, `(ad)²`, `(ae)²`, `(bd)²`, `(ce)²`, `(dg)²`, `(eg)²`, the three relators `(ab)³`,
`(cd)³`, `(de)³`, and the seven relators `f(ag)³`, `g(bf)³`, `(cfg)³`, `e(abc)³`, `e(acg)⁴`,
`(bcfcf)³`, `e(abcf)⁷`, with the powers written out. -/
@[expose]
def co3RelatorWords : List (List (Fin 7)) :=
  [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [5, 5], [6, 6], [0, 2, 0, 2], [0, 3, 0, 3],
   [0, 4, 0, 4], [1, 3, 1, 3], [2, 4, 2, 4], [3, 6, 3, 6], [4, 6, 4, 6], [0, 1, 0, 1, 0, 1],
   [2, 3, 2, 3, 2, 3], [3, 4, 3, 4, 3, 4], [5, 0, 6, 0, 6, 0, 6], [6, 1, 5, 1, 5, 1, 5],
   [2, 5, 6, 2, 5, 6, 2, 5, 6], [4, 0, 1, 2, 0, 1, 2, 0, 1, 2],
   [4, 0, 2, 6, 0, 2, 6, 0, 2, 6, 0, 2, 6], [1, 2, 5, 2, 5, 1, 2, 5, 2, 5, 1, 2, 5, 2, 5],
   [4, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5, 0, 1, 2, 5]]

/-- Each relator word has product one in the presented group of `Co₃`. -/
theorem prod_map_co3Gen_eq_one : ∀ w ∈ co3RelatorWords, (w.map co3Gen).prod = 1 := by
  have key := co3Presentation.eval_of_eq_one
  simp only [co3Presentation_transcribed, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Relator.eval_pow, Relator.eval_mul, Relator.eval_gen, pow_succ,
    pow_zero, one_mul, mul_assoc] at key
  simp only [co3RelatorWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, co3Gen_def]
  exact key

/-- Each generator of the presented group of `Co₃` is its own inverse, by the relators
`a², …, g²`. -/
@[simp]
theorem co3Gen_mul_self (i : Fin 7) : co3Gen i * co3Gen i = 1 := by
  simpa using prod_map_co3Gen_eq_one [i, i] (by fin_cases i <;> decide)

/-- Each generator of the presented group of `Co₃` is its own inverse. -/
@[simp]
theorem co3Gen_inv (i : Fin 7) : (co3Gen i)⁻¹ = co3Gen i :=
  inv_eq_of_mul_eq_one_right (co3Gen_mul_self i)

end TauCeti.Sporadic
