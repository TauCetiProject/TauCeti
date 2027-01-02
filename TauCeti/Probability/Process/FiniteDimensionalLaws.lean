/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Finite-dimensional laws of processes over different probability spaces

Let two stochastic processes have the same index set and state spaces and almost everywhere
measurable path maps, and be defined over possibly different measure spaces, the first of them
finite. They have the same law on path space if and only if they have the same finite-dimensional
laws (`ProbabilityTheory.identDistrib_iff_forall_finset_map_restrict_eq`). Mathlib's
`ProbabilityTheory.identDistrib_iff_forall_finset_identDistrib` is the case of two processes over
the same measure space.

It follows that a process `X` has the law of `Y` if every finite set `I` of indices admits a process
with the law of `Y` that agrees with `X` on `I`
(`ProbabilityTheory.identDistrib_of_forall_finset_exists`). For example, a finite law that is
invariant under the permutations of the index set that move finitely many indices is invariant under
all permutations.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Finite-dimensional laws determine the law of a process.** Let `X` and `Y` be processes over
`(Ω, P)` and `(Ω', Q)`, with `P` finite, whose path maps are almost everywhere measurable. They are
identically distributed on path space if and only if, for every finite set `I` of indices, the laws
of their restrictions to `I` agree. -/
theorem identDistrib_iff_forall_finset_map_restrict_eq {T Ω Ω' : Type*} {𝓧 : T → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ t, MeasurableSpace (𝓧 t)]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : Measure Ω'}
    {X : (t : T) → Ω → 𝓧 t} {Y : (t : T) → Ω' → 𝓧 t}
    (hX : AEMeasurable (fun ω t ↦ X t ω) P) (hY : AEMeasurable (fun ω t ↦ Y t ω) Q) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P Q ↔
      ∀ I : Finset T,
        P.map (fun ω ↦ I.restrict (X · ω)) = Q.map fun ω ↦ I.restrict (Y · ω) := by
  refine ⟨fun h I ↦ (h.comp (Finset.measurable_restrict I)).map_eq, fun h ↦ ⟨hX, hY, ?_⟩⟩
  have (I : Finset T) : IsFiniteMeasure (P.map fun ω ↦ I.restrict (X · ω)) := inferInstance
  refine (isProjectiveLimit_map hX).unique ?_
  rw [funext h]
  exact isProjectiveLimit_map hY

/-- **A test for the law of a process.** Let `X` be a process over `(Ω, P)`, with `P` finite, whose
path map is almost everywhere measurable. If for every finite set `I` of indices some process with
the law of `Y` agrees with `X` almost everywhere at each index in `I`, then `X` has the law of `Y`.
-/
theorem identDistrib_of_forall_finset_exists {T Ω Ω' : Type*} {𝓧 : T → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ t, MeasurableSpace (𝓧 t)]
    {P : Measure Ω} [IsFiniteMeasure P] {Q : Measure Ω'}
    {X : (t : T) → Ω → 𝓧 t} {Y : (t : T) → Ω' → 𝓧 t} (hX : AEMeasurable (fun ω t ↦ X t ω) P)
    (h : ∀ I : Finset T, ∃ Z : (t : T) → Ω → 𝓧 t,
      (∀ t ∈ I, Z t =ᵐ[P] X t) ∧ IdentDistrib (fun ω t ↦ Z t ω) (fun ω t ↦ Y t ω) P Q) :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P Q := by
  have hY : AEMeasurable (fun ω t ↦ Y t ω) Q := (h ∅).choose_spec.2.aemeasurable_snd
  refine (identDistrib_iff_forall_finset_map_restrict_eq hX hY).2 fun I ↦ ?_
  obtain ⟨Z, hZX, hZ⟩ := h I
  refine (Measure.map_congr ?_).trans (hZ.comp (Finset.measurable_restrict I)).map_eq
  filter_upwards [ae_all_iff.2 fun t : I ↦ hZX t t.property] with ω hω
  exact funext fun t ↦ (hω t).symm

end ProbabilityTheory
