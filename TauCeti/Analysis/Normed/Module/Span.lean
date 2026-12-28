/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.LinearIndependent
import TauCeti.Topology.PiCurry

/-!
# Unions of spans of independent families

In a normed space over a complete normed field, the condition that a finite family is
linearly independent and a point lies outside its span is open in the family and the point.
This follows by adjoining the point to the family and using
`TauCeti.isOpen_setOfPred_linearIndependent`.

Consequently, the union of the spans of a compact set of linearly independent finite
families is closed. This lets one pass to a limit of linear combinations even when both
the vectors and the coefficients vary, as in spectral expansions.
-/

public section

variable {𝕜 E ι : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Finite ι]

namespace TauCeti

/-- Over a complete normed field, linear independence of a finite family and nonmembership
of a point in its span are jointly open in the point and the family. -/
theorem isOpen_setOfPred_linearIndependent_and_notMem_span_range :
    IsOpen {z : E × (ι → E) | LinearIndependent 𝕜 z.2 ∧
      z.1 ∉ Submodule.span 𝕜 (Set.range z.2)} := by
  -- The extra coordinate at none records the point.
  simpa only [Set.preimage_ofPred_eq, linearIndependent_option, Function.comp_def,
    piOptionEquivProdHomeomorph_symm_apply_some,
    piOptionEquivProdHomeomorph_symm_apply_none] using
    (TauCeti.isOpen_setOfPred_linearIndependent (𝕜 := 𝕜)).preimage
      (piOptionEquivProdHomeomorph fun _ : Option ι ↦ E).symm.continuous

end TauCeti

/-- In a normed space over a complete normed field, the vectors spanned by some member
of a compact set of linearly independent finite families form a closed set. -/
theorem IsCompact.isClosed_setOfPred_exists_mem_span_range {s : Set (ι → E)}
    (hs : IsCompact s) (hli : ∀ v ∈ s, LinearIndependent 𝕜 v) :
    IsClosed {x : E | ∃ v ∈ s, x ∈ Submodule.span 𝕜 (Set.range v)} := by
  -- A point outside every span stays outside uniformly over the compact family.
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
  intro x hx
  refine hs.eventually_forall_of_forall_eventually
    (P := fun y v ↦ y ∉ Submodule.span 𝕜 (Set.range v)) fun v hv ↦ ?_
  exact (TauCeti.isOpen_setOfPred_linearIndependent_and_notMem_span_range.eventually_mem
    (x := (x, v)) ⟨hli v hv, hx v hv⟩).mono fun _ hy ↦ hy.2
