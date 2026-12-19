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
shows that a relator of the presentation, written with generator indices in `Fin 6`, holds at
these generators. Its first instance is relation (14.1) of the source, which bounds the order of
`a`.

The indexed generators follow those of the Suzuki tower: `TauCeti.Sporadic.Lyons.gen`,
`TauCeti.Sporadic.Lyons.gen_def` and `TauCeti.Sporadic.Lyons.closure_range_gen` are adapted from
`TauCeti.Sporadic.suzGen`, `TauCeti.Sporadic.suzGen_def` and
`TauCeti.Sporadic.closure_range_suzGen` in the module
`TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.Sporadic.Suzuki.Tower.Generators`.

## Main definitions

* `TauCeti.Sporadic.Lyons.gen`: the generator of index `i : Fin 6` of the presented group.

## Main results

* `TauCeti.Sporadic.Lyons.closure_range_gen`: the generators generate the presented group.
* `TauCeti.Sporadic.Lyons.eval_gen_eq_one`: a relator over `Fin 6` that is one of the transcribed
  relators of the presentation has value one at the generators.
* `TauCeti.Sporadic.Lyons.gen_zero_pow_eight`: relation (14.1), the eighth power of `a` is
  trivial.

## References

* G. Havas and C. C. Sims, *A presentation for the Lyons simple group*, in: Computational
  Methods for Representations of Groups and Algebras (Essen, 1997), Progress in Mathematics 173,
  Birkhäuser, Basel, 1999, 241--249, for the presentation transcribed in
  `TauCeti.Sporadic.Lyons.presentation`.
-/

public section

namespace TauCeti.Sporadic.Lyons

/-- The generator of index `i` of the presented group of `Ly`: the generators `a`, `b`, `c`, `d`,
`e`, `z` of the source have the indices `0, …, 5`. -/
def gen (i : Fin 6) : presentation.Group :=
  PresentedGroup.of (i.cast presentation_generatorCount.symm)

/-- The generator of index `i` is the generator of the presentation with the same index. -/
theorem gen_def (i : Fin 6) :
    gen i = PresentedGroup.of (i.cast presentation_generatorCount.symm) := (rfl)

/-- The six generators generate the presented group of `Ly`. -/
@[simp]
theorem closure_range_gen : Subgroup.closure (Set.range gen) = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.cast presentation_generatorCount, by simp [gen_def]⟩

/-- A relator `r` over `Fin 6` that is one of the transcribed relators of the presentation, once
its generator indices are read in `Fin presentation.generatorCount`, has value one at the
generators `TauCeti.Sporadic.Lyons.gen`.

For a relator written out in the generators and in the words
`TauCeti.Sporadic.Lyons.extraspecialWord`, as the source writes it, the default argument finds it
among the transcribed relators, so that `eval_gen_eq_one r` is the relation that `r` expresses. No
position in the list of relators is involved. The names in the default argument are written in
full because they are resolved where the theorem is applied. -/
theorem eval_gen_eq_one (r : Relator (Fin 6))
    (hr : r.map (Fin.cast presentation_generatorCount.symm) ∈ presentation.transcribed := by
      simp [TauCeti.Sporadic.Lyons.presentation_transcribed,
        TauCeti.Sporadic.Lyons.extraspecialWord_def, TauCeti.Relator.conj, TauCeti.Relator.div,
        TauCeti.Relator.commInvInv, Fin.ext_iff]) :
    r.eval gen = 1 := by
  have hgen : PresentedGroup.of ∘ Fin.cast presentation_generatorCount.symm = gen :=
    funext fun i ↦ (gen_def i).symm
  simpa only [Relator.eval_map, hgen] using presentation.eval_of_eq_one _ hr

/-- Relation (14.1): the eighth power of the generator `a` is trivial. -/
theorem gen_zero_pow_eight : gen 0 ^ 8 = 1 := by
  simpa using eval_gen_eq_one (.pow (.gen 0) 8)

end TauCeti.Sporadic.Lyons
