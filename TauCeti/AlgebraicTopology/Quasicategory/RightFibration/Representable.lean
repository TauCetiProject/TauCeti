/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
public import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.Span

/-!
# Representable right fibrations

A right fibration over a quasicategory is connected to a slice projection by a span
of trivial fibrations over the base exactly when its total space has a terminal
vertex. A terminal vertex supplies a canonical span via its slice. In the converse
direction, trivial fibrations preserve and reflect terminal vertices, and the
identity edge is terminal in a slice. Splitting one leg gives a single map
over the base inducing a weak homotopy equivalence on each fibre.

The dual criterion for left fibrations uses initial vertices and coslices.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.12 and Proposition 4.4.4.5. We give the
  slice comparison by a span of trivial fibrations, without assuming straightening.
* J. Lurie, *Kerodon*, §8.2.1 (Tag 043X), the universal object criterion for
  representable couplings, specialized to a point on one side.
-/

public section

open CategoryTheory MorphismProperty Simplicial

universe u

namespace SSet

variable {E S : SSet.{u}}

variable {F : SSet.{u}} {p : E ⟶ S} {q : F ⟶ S}

namespace HasTrivialFibrationSpan

/-- A terminal vertex transfers along the span without changing its image in the base. -/
lemma exists_isTerminalVertex (h : HasTrivialFibrationSpan p q) {e : E _⦋0⦌}
    (he : E.IsTerminalVertex e) :
    ∃ b : F _⦋0⦌, q.app _ b = p.app _ e ∧ F.IsTerminalVertex b := by
  obtain ⟨T, f, g, w, hf, hg⟩ := hasTrivialFibrationSpan_iff.mp h
  obtain ⟨t, rfl⟩ := exists_app_eq_of_rlp hf e
  refine ⟨g.app _ t, congrArg (fun a ↦ a.app _ t) w.symm, ?_⟩
  rw [← isInitialVertex_op_iff] at he ⊢
  exact (isInitialVertex_app_iff_of_rlp_monomorphisms
    ((rlp_monomorphisms_opFunctor_map_iff g).2 hg) (T.opObjEquiv.symm t)).2
    ((isInitialVertex_app_iff_of_rlp_monomorphisms
      ((rlp_monomorphisms_opFunctor_map_iff f).2 hf) (T.opObjEquiv.symm t)).1 he)

/-- An initial vertex transfers along the span without changing its image in the base. -/
lemma exists_isInitialVertex (h : HasTrivialFibrationSpan p q) {e : E _⦋0⦌}
    (he : E.IsInitialVertex e) :
    ∃ b : F _⦋0⦌, q.app _ b = p.app _ e ∧ F.IsInitialVertex b := by
  obtain ⟨T, f, g, w, hf, hg⟩ := hasTrivialFibrationSpan_iff.mp h
  obtain ⟨t, rfl⟩ := exists_app_eq_of_rlp hf e
  exact ⟨g.app _ t, congrArg (fun a ↦ a.app _ t) w.symm,
    (isInitialVertex_app_iff_of_rlp_monomorphisms hg t).2
      ((isInitialVertex_app_iff_of_rlp_monomorphisms hf t).1 he)⟩

end HasTrivialFibrationSpan

/-- Over any base, a terminal vertex of the total space of a right fibration
gives a comparison with the slice at its image. Both maps from the slice of
the total space are trivial fibrations (cf. HTT Proposition 4.4.4.5). -/
theorem IsTerminalVertex.hasTrivialFibrationSpan_sliceModelπ {e : E _⦋0⦌}
    (he : E.IsTerminalVertex e) (p : E ⟶ S) [RightFibration p] :
    HasTrivialFibrationSpan p (sliceModelπ S (p.app _ e)) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm e ≫ p = yonedaEquiv.symm (p.app _ e) := by
    apply yonedaEquiv.injective
    simp
  refine hasTrivialFibrationSpan_iff.mpr ⟨_,
    slice.π (yonedaEquiv.symm e), slice.map (𝟙 _) p h ≫
    (sliceModelIso (p.app _ e)).hom, ?_, (isTerminalVertex_iff_rlp_monomorphisms_π e).1 he, ?_⟩
  · rw [Category.assoc, sliceModelIso_hom_sliceModelπ, slice.map_π]
  · rw [cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact slice.rlp_map_of_rightFibration p _ h

/-- A map represented by `s` over a quasicategory has a terminal vertex over `s`.
The map itself need not be a right fibration (cf. HTT Proposition 4.4.4.5). -/
theorem HasTrivialFibrationSpan.exists_isTerminalVertex_of_sliceModelπ
    [S.Quasicategory] {s : S _⦋0⦌} (h : HasTrivialFibrationSpan p (sliceModelπ S s)) :
    ∃ e : E _⦋0⦌, p.app _ e = s ∧ E.IsTerminalVertex e := by
  obtain ⟨e, he, he'⟩ := h.symm.exists_isTerminalVertex (isTerminalVertex_sliceModelVertex s)
  refine ⟨e, he.trans ?_, he'⟩
  simpa only [yonedaEquiv_comp, yonedaEquiv_const] using
    congrArg yonedaEquiv (const_sliceModelVertex_sliceModelπ (y := s) (Z := Δ[0]))

/-- Over any base, an initial vertex of the total space of a left fibration
gives a comparison with the coslice at its image. Both maps from the coslice of
the total space are trivial fibrations (cf. HTT Proposition 4.4.4.5). -/
theorem IsInitialVertex.hasTrivialFibrationSpan_cosliceModelπ {e : E _⦋0⦌}
    (he : E.IsInitialVertex e) (p : E ⟶ S) [LeftFibration p] :
    HasTrivialFibrationSpan p (cosliceModelπ S (p.app _ e)) := by
  have h : 𝟙 Δ[0] ≫ yonedaEquiv.symm e ≫ p = yonedaEquiv.symm (p.app _ e) := by
    apply yonedaEquiv.injective
    simp
  refine hasTrivialFibrationSpan_iff.mpr ⟨_,
    coslice.π (yonedaEquiv.symm e), coslice.map (𝟙 _) p h ≫
    (cosliceModelIso (p.app _ e)).hom, ?_, (isInitialVertex_iff_rlp_monomorphisms_π e).1 he, ?_⟩
  · rw [Category.assoc, cosliceModelIso_hom_cosliceModelπ, coslice.map_π]
  · rw [cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp]
    exact coslice.rlp_map_of_leftFibration p _ h

/-- A map corepresented by `s` over a quasicategory has an initial vertex over `s`.
The map itself need not be a left fibration (dual of HTT Proposition 4.4.4.5). -/
theorem HasTrivialFibrationSpan.exists_isInitialVertex_of_cosliceModelπ
    [S.Quasicategory] {s : S _⦋0⦌} (h : HasTrivialFibrationSpan p (cosliceModelπ S s)) :
    ∃ e : E _⦋0⦌, p.app _ e = s ∧ E.IsInitialVertex e := by
  obtain ⟨e, he, he'⟩ := h.symm.exists_isInitialVertex (isInitialVertex_cosliceModelVertex s)
  refine ⟨e, he.trans ?_, he'⟩
  simpa only [yonedaEquiv_comp, yonedaEquiv_const] using
    congrArg yonedaEquiv (const_cosliceModelVertex_cosliceModelπ (x := s) (Z := Δ[0]))

end SSet
