/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Gallery

/-!
# Wall agreement in a real inner product space

Consider a finite family of bases of a subspace `W`. Suppose each facet of a
dual chamber lies in a facet of an opposite neighbour. For a target chamber
whose interior is disjoint from the other interiors, agreement across adjacent
walls extends to the orthogonal complement of the normals defining a shared face.

Pairing an ambient point with vectors in `W` gives a covector on `W`. This lets us
apply `TauCeti.reflTransGen_of_dualFacet_subset` and `TauCeti.eq_of_reflTransGen_dualFacet`
without losing the directions perpendicular to `W`.
-/

public section

open Module
open scoped RealInnerProductSpace

namespace TauCeti

variable {E F P : Type*} {ι : P → Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Submodule ℝ E} (b : ∀ p, Basis (ι p) ℝ W) (cross : ∀ p, ι p → P) [Finite P]
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i ⊆ (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)
  {d : P → E → F} (hwall : ∀ p i x, ⟪(b p i : E), x⟫ = 0 → d (cross p i) x = d p x)

include hadj hwall

/-- Suppose the open chamber of `q` is disjoint from all other open chambers and
its closed chamber contains the face of `p` indexed by `s`. For a family agreeing on
adjacent walls, `d p` and `d q` then agree on the full subspace perpendicular to
the basis vectors indexed by `s`. -/
theorem eqOn_of_dualFace_subset {p q : P} {s : Set (ι p)}
    (hq : ∀ r (z : Dual ℝ W), (∀ i, 0 < z (b r i)) → (∀ i, 0 < z (b q i)) → r = q)
    (h : ∀ z ∈ (b p).dualFace s, ∀ i, 0 ≤ z (b q i)) :
    Set.EqOn (d p) (d q) {x | ∀ i ∈ s, ⟪(b p i : E), x⟫ = 0} := by
  have hpath := reflTransGen_of_dualFacet_subset b cross hadj ((b p).dualFace s)
    (p := p) hq (fun _ hz ↦ ((b p).mem_dualFace_iff.mp hz).2) h
  intro x hx
  refine eq_of_reflTransGen_dualFacet b cross hpath ((innerₗ E x).comp W.subtype)
    (d := fun r ↦ d r x) (fun i hi ↦ ?_) (fun r i hi ↦ hwall r i x ?_)
  · simpa [real_inner_comm x] using hx i hi
  simpa [real_inner_comm x] using hi

end TauCeti
