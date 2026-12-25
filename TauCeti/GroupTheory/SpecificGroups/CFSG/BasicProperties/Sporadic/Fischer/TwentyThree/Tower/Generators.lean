/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyThree

/-!
# The generators of the presented group of `Fi₂₃` and their relations

The transcribed presentation `TauCeti.Sporadic.fi23Presentation` of the sporadic Fischer group
`Fi₂₃` has ten generators `a, …, j`. Its relators are the relations of the Coxeter diagram

```text
a --3-- b --3-- c --3-- d --3-- e --3-- f --3-- g --3-- j
                        |
                        3
                        |
                        h --3-- i
```

with Coxeter matrix `TauCeti.Sporadic.fi23CoxeterMatrix`, and the two further relators
`(dcbdefdhi)¹⁰` and `(abcdefh)⁹`. This file names the generators by an index in `Fin 10` and
states the relations as equations between them in the presented group.

## Main definitions

* `TauCeti.Sporadic.fi23Gen`: the generator of index `i : Fin 10` of the presented group.

## Main results

* `TauCeti.Sporadic.closure_range_fi23Gen`: the generators generate the presented group.
* `TauCeti.Sporadic.isLiftable_fi23Gen`: the generators satisfy the relations of the Coxeter
  diagram.
* `TauCeti.Sporadic.fi23Gen_mul_self`: the generators are involutions.
* `TauCeti.Sporadic.fi23Gen_dcbdefdhi_pow_ten` and `TauCeti.Sporadic.fi23Gen_abcdefh_pow_nine`:
  the relations `(dcbdefdhi)¹⁰ = 1` and `(abcdefh)⁹ = 1`.

## References

* R. Lindenbergh, *Group Presentations Library*, version 1.0, record `GPLTable.Fi23.1`, for the
  presentation transcribed in `TauCeti.Sporadic.fi23Presentation`.
* The layout follows the file on the presented group of `O'N`,
  `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.ONan.Tower.Generators`.
-/

public section

namespace TauCeti.Sporadic

/-- The generator of index `i` of the presented group of `Fi₂₃`: the generators `a`, `b`, `c`,
`d`, `e`, `f`, `g`, `h`, `i`, `j` of the source have the indices `0, …, 9`. -/
def fi23Gen (i : Fin 10) : fi23Presentation.Group :=
  PresentedGroup.of (i.cast fi23Presentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem fi23Gen_def (i : Fin 10) :
    fi23Gen i = PresentedGroup.of (i.cast fi23Presentation_generatorCount.symm) := (rfl)

/-- The ten generators generate the presented group of `Fi₂₃`. -/
theorem closure_range_fi23Gen : Subgroup.closure (Set.range fi23Gen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast fi23Presentation_generatorCount, rfl⟩

/-- **The generators of the presented group of `Fi₂₃` satisfy the relations of its Coxeter
diagram**: `(fi23Gen i * fi23Gen j) ^ m = 1` for the entry `m` of
`TauCeti.Sporadic.fi23CoxeterMatrix` at `i` and `j`. -/
theorem isLiftable_fi23Gen : fi23CoxeterMatrix.IsLiftable fi23Gen := by
  intro i j
  have key := PresentedGroup.one_of_mem (x := fi23CoxeterMatrix.relation i j)
    (rels := fi23CoxeterMatrix.relationsSet ∪ Relator.relatorSet fi23AdditionalRelators)
    (Or.inl ⟨(i, j), rfl⟩)
  rw [CoxeterMatrix.relation, map_pow, map_mul] at key
  apply fi23MulEquivPresentedGroupCoxeterAppend.injective
  simp only [map_pow, map_mul, map_one, fi23Gen_def,
    fi23MulEquivPresentedGroupCoxeterAppend_apply_of]
  -- `PresentedGroup.of i` is the class `PresentedGroup.mk _ (FreeGroup.of i)` by definition.
  exact key

/-- The generators of the presented group of `Fi₂₃` are involutions. -/
@[simp]
theorem fi23Gen_mul_self (i : Fin 10) : fi23Gen i * fi23Gen i = 1 := by
  simpa using isLiftable_fi23Gen i i

/-- The relation `(dcbdefdhi)¹⁰ = 1` of the presented group of `Fi₂₃`. -/
theorem fi23Gen_dcbdefdhi_pow_ten :
    (fi23Gen 3 * fi23Gen 2 * fi23Gen 1 * fi23Gen 3 * fi23Gen 4 * fi23Gen 5 * fi23Gen 3 *
      fi23Gen 7 * fi23Gen 8) ^ 10 = 1 := by
  have key := fi23Presentation.eval_of_eq_one
    (.pow (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.gen ⟨3, by simp⟩)
      (.gen ⟨2, by simp⟩)) (.gen ⟨1, by simp⟩)) (.gen ⟨3, by simp⟩)) (.gen ⟨4, by simp⟩))
      (.gen ⟨5, by simp⟩)) (.gen ⟨3, by simp⟩)) (.gen ⟨7, by simp⟩)) (.gen ⟨8, by simp⟩)) 10)
    (by simp)
  simp only [Relator.eval_pow, Relator.eval_mul, Relator.eval_gen] at key
  -- `fi23Gen k` is the generator of index `Fin.cast _ k`, which is the index `⟨k, _⟩` of the
  -- transcription by the definition of the numerals of `Fin 10`.
  exact key

/-- The relation `(abcdefh)⁹ = 1` of the presented group of `Fi₂₃`. -/
theorem fi23Gen_abcdefh_pow_nine :
    (fi23Gen 0 * fi23Gen 1 * fi23Gen 2 * fi23Gen 3 * fi23Gen 4 * fi23Gen 5 * fi23Gen 7) ^ 9 =
      1 := by
  have key := fi23Presentation.eval_of_eq_one
    (.pow (.mul (.mul (.mul (.mul (.mul (.mul (.gen ⟨0, by simp⟩) (.gen ⟨1, by simp⟩))
      (.gen ⟨2, by simp⟩)) (.gen ⟨3, by simp⟩)) (.gen ⟨4, by simp⟩)) (.gen ⟨5, by simp⟩))
      (.gen ⟨7, by simp⟩)) 9)
    (by simp)
  simp only [Relator.eval_pow, Relator.eval_mul, Relator.eval_gen] at key
  -- `fi23Gen k` is the generator of index `Fin.cast _ k`, which is the index `⟨k, _⟩` of the
  -- transcription by the definition of the numerals of `Fin 10`.
  exact key

end TauCeti.Sporadic
