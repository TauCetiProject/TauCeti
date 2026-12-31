/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Twisted.Envelope.Basic

/-!
# Graded decompositions of twisted complexes

The identity on a twisted complex factors term by term through the original DG category.
This is a statement about homogeneous maps. The twist changes the differential, so the
individual factors need not be closed.
-/

public section

open CategoryTheory

namespace TauCeti.DGTwistedObject

universe v u

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

open DGShiftClosure DGAdditiveClosure
open DGPretriangulatedEnvelope renaming embedding → envelopeEmbedding

private theorem exists_summand_factors
    (T : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))
    (i : T.obj.ι) :
    let X := T.obj.X i
    ∃ (p : DGHom R X.shift T ((envelopeEmbedding R C).obj X.obj).obj)
      (s : DGHom R (-X.shift) ((envelopeEmbedding R C).obj X.obj).obj T),
      DGTwistedObject.dgHomEquiv R T T 0 (dgComp R p s (add_neg_cancel _)) =
        dgComp R (proj R T.obj i) (single R T.obj i) (add_zero 0) := by
  let M := T.obj
  let X := M.X i
  obtain ⟨a, b, hab⟩ := exists_shift_factors R X
  let A := DGAdditiveClosure.embedding R (C := DGShiftClosure C)
  have h : ∀ Y : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)),
      Y = ofObj R (A.obj ((ι R).obj X.obj)) →
      ∃ (p : DGHom R X.shift T Y) (s : DGHom R (-X.shift) Y T),
        DGTwistedObject.dgHomEquiv R T T 0 (dgComp R p s (add_neg_cancel _)) =
          dgComp R (proj R M i) (single R M i) (add_zero 0) := by
    rintro _ rfl
    refine ⟨(DGTwistedObject.dgHomEquiv R _ _ _).symm
      (dgComp R (proj R M i) (A.dgMap _ a) (zero_add _)),
      (DGTwistedObject.dgHomEquiv R _ _ _).symm
      (dgComp R (A.dgMap _ b) (single R M i) (add_zero _)), ?_⟩
    rw [DGTwistedObject.dgHomEquiv_dgComp, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    -- The additive embedding computes to a singleton family in the projection formulas.
    erw [← dgComp_assoc R _ (A.dgMap _ b) (single R M i) (add_neg_cancel X.shift)
        (add_zero _) (by omega : X.shift + -X.shift + 0 = 0),
      dgComp_assoc R (proj R M i) (A.dgMap _ a) (A.dgMap _ b) (zero_add _)
        (add_neg_cancel _) (by omega : 0 + X.shift + -X.shift = 0),
      ← A.dgMap_dgComp, hab, A.dgMap_dgId, dgComp_dgId]
    rfl
  obtain ⟨p, s, e⟩ := h _ (DGPretriangulatedEnvelope.embedding_obj_obj R C X.obj)
  exact ⟨p, s, e⟩

/-- The identity of a twisted complex is a sum of homogeneous composites through
the embedded unshifted terms. For a summand `X[n]`, the factor from the twisted complex to
the embedded unshifted `X` has degree `n`. -/
theorem exists_sum_dgComp_eq_dgId
    (T : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))) :
    ∃ (p : ∀ i, DGHom R (T.obj.X i).shift T
        ((envelopeEmbedding R C).obj (T.obj.X i).obj).obj)
      (s : ∀ i, DGHom R (-(T.obj.X i).shift)
        ((envelopeEmbedding R C).obj (T.obj.X i).obj).obj T),
      ∑ i, dgComp R (p i) (s i) (add_neg_cancel _) = dgId R T := by
  choose p s h using exists_summand_factors R T
  refine ⟨p, s, ?_⟩
  apply (DGTwistedObject.dgHomEquiv R T T 0).injective
  rw [map_sum, DGTwistedObject.dgHomEquiv_dgId]
  exact (Finset.sum_congr rfl fun i _ ↦ h i).trans (sum_dgComp_proj_single R T.obj)

end TauCeti.DGTwistedObject
