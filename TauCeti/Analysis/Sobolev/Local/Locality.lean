/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
import TauCeti.Analysis.Sobolev.Local.Completion

/-!
# Locality of the local Sobolev classes

The planar local Sobolev classes `TauCeti.MemWkpLoc p U k` have the sheaf property:
membership can be checked near each point, and membership on every member of an open cover
gives membership on the union (the corresponding locality results for `TauCeti.MemLpLoc` live in
`TauCeti.MeasureTheory.Function.MemLpLoc`). Concretely, for an arbitrary set `U ⊆ ℂ`, a
function lies in the class on `U` exactly when every point of `U` has a neighbourhood within `U` on
which it lies in the class. The set `U` need not be open: for a set reaching the real axis, such as
a relatively open subset of the closed upper half-plane, the neighbourhoods are relative ones and
the `Lᵖ` bounds reach the boundary, as in the definition.

This is what lets regularity statements be proved one point at a time, for instance in
elliptic bootstrapping, and lets membership in coordinates be assembled from charts.

## Main results

* `TauCeti.memWkpLoc_iff_locally`: membership holds exactly when it holds on a relative
  neighbourhood of each point.
* `TauCeti.memWkpLoc_iff_forall_inter`: membership on `U` is membership on `U ∩ O i` for every
  member of an open cover `O` of `U`.
* `TauCeti.memWkpLoc_iSup_iff`: the sheaf property for open covers of an open set.

For positive order the codomain is assumed complete: an empty cover carries no weak
derivative to supply the completeness that the weak-derivative predicate demands.

## Implementation notes

The gluing for completion-tested derivatives is proved in
`TauCeti.memWkpLocInCompletion_iff_forall_inter`.
The complete-target results follow from `TauCeti.memWkpLocInCompletion_iff_memWkpLoc`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.1 (local Sobolev spaces).
-/

public section

open Set TopologicalSpace Filter
open scoped Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ENNReal} {U : Set ℂ} {f : ℂ → F}

/-- Positive-order local Sobolev membership on `U` can be checked on the traces `U ∩ O i` of an
open cover. The local weak derivatives need not agree; they are glued on the interior of `U`.
Completeness of the codomain is needed for an empty cover. -/
theorem memWkpLoc_iff_forall_inter [CompleteSpace F] {ι : Type*} (O : ι → Opens ℂ)
    (hU : U ⊆ ⋃ i, (O i : Set ℂ)) {k : ℕ} :
    MemWkpLoc p U k f ↔ ∀ i, MemWkpLoc p (U ∩ O i) k f := by
  simpa only [memWkpLocInCompletion_iff_memWkpLoc] using
    (memWkpLocInCompletion_iff_forall_inter (p := p) (k := k) (f := f) O hU)

/-- Local Sobolev membership on the union of open sets is membership on each of them. -/
theorem memWkpLoc_iSup_iff [CompleteSpace F] {ι : Type*} (V : ι → Opens ℂ) {k : ℕ} :
    MemWkpLoc p (⨆ i, V i : Opens ℂ) k f ↔ ∀ i, MemWkpLoc p (V i) k f := by
  simpa only [memWkpLocInCompletion_iff_memWkpLoc] using
    (memWkpLocInCompletion_iSup_iff (p := p) (k := k) (f := f) V)

/-- Local Sobolev membership is a local property: it holds on `U` exactly when every point of
`U` has a neighbourhood within `U` on which it holds. -/
theorem memWkpLoc_iff_locally [CompleteSpace F] {k : ℕ} :
    MemWkpLoc p U k f ↔ ∀ x ∈ U, ∃ V ∈ 𝓝[U] x, MemWkpLoc p V k f := by
  refine ⟨fun hf _ _ => ⟨U, self_mem_nhdsWithin, hf⟩, fun h => ?_⟩
  have hO : ∀ x : U, ∃ O : Opens ℂ, (x : ℂ) ∈ O ∧ MemWkpLoc p (U ∩ O) k f := fun x => by
    obtain ⟨V, hV, hfV⟩ := h x x.property
    obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 hV
    exact ⟨⟨O, hO⟩, hxO, hfV.mono fun z hz => hOV ⟨hz.2, hz.1⟩⟩
  choose O hxO hfO using hO
  exact (memWkpLoc_iff_forall_inter O fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩).2 hfO

end TauCeti
