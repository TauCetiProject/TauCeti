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

end ProbabilityTheory
