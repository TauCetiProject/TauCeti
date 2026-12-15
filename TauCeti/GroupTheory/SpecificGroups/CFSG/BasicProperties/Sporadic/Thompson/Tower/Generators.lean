/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Thompson

/-!
# The generators of the presented group of `Th`, and its first relators as words

The transcribed presentation `TauCeti.Sporadic.Thompson.presentation` of the Thompson group has
eight generators `a, b, c, d, e, s, t, u` and thirty-nine relators, displayed by its source in six
groups. This file names the generators by an index in `Fin 8`, records that every transcribed
relator holds at them, and lists the fourteen relators of the first group as words in these
indices, the form in which a ranked coset enumeration (`TauCeti.RankedCosetEnumeration`) over a
subset of the generators takes them.

The first group involves the generators `a, b, c, d, e` only, and all five are involutions. Its
relator `a = (cd)⁴`, transcribed as `a ((cd)⁴)⁻¹`, is therefore listed as the word `a (dc)⁴`,
without inverse letters, and coset enumerations over these five generators need no letters for
inverses.

## Main definitions

* `TauCeti.Sporadic.Thompson.gen`: the generator of index `i : Fin 8` of the presented group.
* `TauCeti.Sporadic.Thompson.relatorsOneWords`: the fourteen relators of the first group as words
  in the generators.

## Main results

* `TauCeti.Sporadic.Thompson.closure_range_gen`: the generators generate the presented group.
* `TauCeti.Sporadic.Thompson.eval_gen_eq_one`: each of the thirty-nine relators evaluates to one
  at the generators.
* `TauCeti.Sporadic.Thompson.prod_map_gen_eq_one`: each relator word of the first group has
  product one.

## References

* G. Havas, L. H. Soicher and R. A. Wilson, *A presentation for the Thompson sporadic simple
  group*, in *Groups and Computation III* (Columbus, OH, 1999), de Gruyter, Berlin, 2001, 193--200,
  Theorem 3.1, for the presentation transcribed in `TauCeti.Sporadic.Thompson.presentation`.
-/

public section

namespace TauCeti.Sporadic.Thompson

/-- The generator of index `i` of the presented group of `Th`: the generators `a`, `b`, `c`, `d`,
`e`, `s`, `t`, `u` of the source have the indices `0, …, 7`. -/
def gen (i : Fin 8) : presentation.Group :=
  PresentedGroup.of (i.cast presentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem gen_def (i : Fin 8) :
    gen i = PresentedGroup.of (i.cast presentation_generatorCount.symm) := (rfl)

/-- The eight generators generate the presented group of `Th`. -/
theorem closure_range_gen : Subgroup.closure (Set.range gen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast presentation_generatorCount, rfl⟩

/-- **The relators of `Th` hold at the generators**: each of the thirty-nine transcribed relators
evaluates to one at `TauCeti.Sporadic.Thompson.gen`. -/
theorem eval_gen_eq_one : ∀ r ∈ relatorList, r.eval gen = 1 := by
  have key : ∀ r ∈ cast (congrArg (fun k ↦ List (Relator (Fin k))) presentation_generatorCount)
      presentation.transcribed, r.eval gen = 1 :=
    Relator.eval_eq_one_of_mem_cast presentation_generatorCount fun r hr ↦ by
      simpa [gen_def] using presentation.eval_of_eq_one r hr
  rwa [presentation_transcribed, cast_cast, cast_eq] at key

/-- The fourteen relators of the first group of `TauCeti.Sporadic.Thompson.presentation`
(`TauCeti.Sporadic.Thompson.relatorsOne`) as words in the indices of the generators, in the order
of the transcription. They involve the involutions `a, b, c, d, e` only. The relator `a = (cd)⁴`,
transcribed as `a ((cd)⁴)⁻¹`, is written as `a (dc)⁴`, the generators `c` and `d` being
involutions. -/
@[expose]
def relatorsOneWords : List (List (Fin 8)) :=
  [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [0, 1, 0, 1, 0, 1], [0, 4, 0, 4], [1, 2, 1, 2, 1, 2],
   [1, 3, 1, 3], [1, 4, 1, 4], [0, 3, 2, 3, 2, 3, 2, 3, 2], [2, 4, 2, 4], [3, 4, 3, 4, 3, 4],
   [1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3,
    4]]

/-- Each relator word of the first group has product one in the presented group of `Th`. -/
theorem prod_map_gen_eq_one : ∀ w ∈ relatorsOneWords, (w.map gen).prod = 1 := by
  have key : ∀ r ∈ relatorsOne, r.eval gen = 1 := fun r hr ↦
    eval_gen_eq_one r (by simp [relatorList, hr])
  simp only [relatorsOne, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Relator.eval_pow, Relator.eval_mul, Relator.eval_div, Relator.eval_gen] at key
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := key
  -- The generators `c` and `d` are involutions, so the inverse of `(cd)⁴` in the relator
  -- `a ((cd)⁴)⁻¹` is `(dc)⁴`.
  have hc : (gen 2)⁻¹ = gen 2 := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h3)
  have hd : (gen 3)⁻¹ = gen 3 := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h4)
  simp only [div_eq_mul_inv, ← inv_pow, mul_inv_rev, hc, hd] at h11
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  simp only [relatorsOneWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

end TauCeti.Sporadic.Thompson
