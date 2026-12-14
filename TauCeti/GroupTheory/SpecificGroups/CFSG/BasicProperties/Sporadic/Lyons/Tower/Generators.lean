/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Lyons

/-!
# The generators of the presented group of `Ly`

The Havas--Sims presentation `TauCeti.Sporadic.Lyons.presentation` of the sporadic Lyons group
has six generators `a`, `b`, `c`, `d`, `e`, `z`. This file names them by an index in `Fin 6` and
records the first five relations of the presentation, (14.1)--(14.5) of the source, which involve
`a` and `b` only; by the source they present the group `GL₂(5)`.

## Main definitions

* `TauCeti.Sporadic.Lyons.gen`: the generator of index `i : Fin 6` of the presented group.

## Main results

* `TauCeti.Sporadic.Lyons.closure_range_gen`: the generators generate the presented group.
* `TauCeti.Sporadic.Lyons.gen_zero_pow_eight`, `TauCeti.Sporadic.Lyons.gen_one_pow_five`,
  `TauCeti.Sporadic.Lyons.gen_zero_mul_gen_one_pow_four`,
  `TauCeti.Sporadic.Lyons.commute_gen_zero_sq_gen_one` and
  `TauCeti.Sporadic.Lyons.commutatorElement_inv_gen_zero_inv_gen_one_pow_three`: the relations
  (14.1)--(14.5) between `a` and `b`.

## References

* G. Havas and C. C. Sims, *A presentation for the Lyons simple group*, in: Computational
  Methods for Representations of Groups and Algebras (Essen, 1997), Progress in Mathematics 173,
  Birkhäuser, Basel, 1999, 241--249, for the presentation transcribed in
  `TauCeti.Sporadic.Lyons.presentation`.
-/

public section

namespace TauCeti.Sporadic.Lyons

open scoped commutatorElement

/-- The generator of index `i` of the presented group of `Ly`: the generators `a`, `b`, `c`, `d`,
`e`, `z` of the source have the indices `0, …, 5`. -/
def gen (i : Fin 6) : presentation.Group :=
  PresentedGroup.of (i.cast presentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem gen_def (i : Fin 6) :
    gen i = PresentedGroup.of (i.cast presentation_generatorCount.symm) := (rfl)

/-- The six generators generate the presented group of `Ly`. -/
theorem closure_range_gen : Subgroup.closure (Set.range gen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast presentation_generatorCount, rfl⟩

/-- The relations (14.1)--(14.5) of the presentation, which involve the generators `a` and `b`
only. -/
private theorem relations_gen_zero_gen_one :
    gen 0 ^ 8 = 1 ∧ gen 1 ^ 5 = 1 ∧ (gen 0 * gen 1) ^ 4 = 1 ∧
      (gen 0 ^ 2)⁻¹ * (gen 1)⁻¹ * gen 0 ^ 2 * gen 1 = 1 ∧
      ((gen 0)⁻¹ * (gen 1)⁻¹ * gen 0 * gen 1) ^ 3 = 1 := by
  have key := presentation.eval_of_eq_one
  simp only [presentation_transcribed, List.mem_cons, forall_eq_or_imp, Relator.eval_pow,
    Relator.eval_mul, Relator.eval_gen, Relator.eval_commInvInv] at key
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := key
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Relation (14.1): the eighth power of the generator `a` is trivial. -/
theorem gen_zero_pow_eight : gen 0 ^ 8 = 1 :=
  relations_gen_zero_gen_one.1

/-- Relation (14.2): the fifth power of the generator `b` is trivial. -/
theorem gen_one_pow_five : gen 1 ^ 5 = 1 :=
  relations_gen_zero_gen_one.2.1

/-- Relation (14.3): the fourth power of the product `a * b` is trivial. -/
theorem gen_zero_mul_gen_one_pow_four : (gen 0 * gen 1) ^ 4 = 1 :=
  relations_gen_zero_gen_one.2.2.1

/-- Relation (14.4): the square of the generator `a` commutes with the generator `b`. -/
theorem commute_gen_zero_sq_gen_one : Commute (gen 0 ^ 2) (gen 1) :=
  (inv_mul_eq_one.1 (by simpa [mul_assoc] using relations_gen_zero_gen_one.2.2.2.1)).symm

/-- Relation (14.5): the third power of the commutator `a⁻¹ * b⁻¹ * a * b`, the commutator of
`a` and `b` in the convention of the source, is trivial. -/
theorem commutatorElement_inv_gen_zero_inv_gen_one_pow_three :
    ⁅(gen 0)⁻¹, (gen 1)⁻¹⁆ ^ 3 = 1 := by
  simpa [commutatorElement_def] using relations_gen_zero_gen_one.2.2.2.2

end TauCeti.Sporadic.Lyons
