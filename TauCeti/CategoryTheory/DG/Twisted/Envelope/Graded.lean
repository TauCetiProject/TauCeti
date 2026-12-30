/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.Twisted.Envelope.Basic

/-!
# Graded decompositions in the pretriangulated envelope

The identity on a twisted complex factors term by term through the original DG category.
This is a statement about homogeneous maps. The twist changes the differential, so the
individual factors need not be closed.
-/

public section

open CategoryTheory

namespace TauCeti.DGPretriangulatedEnvelope

universe v u

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

open DGShiftClosure DGAdditiveClosure DGTwistedObject

private theorem exists_shift_factors (X : DGShiftClosure C) :
    ∃ (p : DGHom R X.shift X ((ι R).obj X.obj))
      (s : DGHom R (-X.shift) ((ι R).obj X.obj) X),
      dgComp R p s (add_neg_cancel _) = dgId R X := by
  obtain ⟨Y, n⟩ := X
  have e : (DGShiftClosure.shiftFunctor R n).obj ((ι R).obj Y) = ⟨Y, n⟩ := by
    simp only [ι_obj, zero_add]
  -- Fix the degrees before transporting the endpoints along the shift equality.
  suffices ∀ Z : DGShiftClosure C, Z = ⟨Y, n⟩ →
      ∃ (p : DGHom R n Z ((ι R).obj Y)) (s : DGHom R (-n) ((ι R).obj Y) Z),
        dgComp R p s (add_neg_cancel _) = dgId R Z from this _ rfl
  rw [← e]
  rintro _ rfl
  exact ⟨DGShiftClosure.fromShift R _ n, DGShiftClosure.toShift R _ n,
    DGShiftClosure.dgComp_fromShift_toShift R _ n⟩

private theorem exists_summand_factors (T : DGPretriangulatedEnvelope R C)
    (i : T.obj.obj.ι) :
    let X := T.obj.obj.X i
    ∃ (p : DGHom R X.shift T ((embedding R C).obj X.obj))
      (s : DGHom R (-X.shift) ((embedding R C).obj X.obj) T),
      DGTwistedObject.dgHomEquiv R T.obj T.obj 0 (dgComp R p s (add_neg_cancel _)) =
        dgComp R (proj R T.obj.obj i) (single R T.obj.obj i) (add_zero 0) := by
  let M := T.obj.obj
  let X := M.X i
  obtain ⟨a, b, hab⟩ := exists_shift_factors R X
  let A := DGAdditiveClosure.embedding R (C := DGShiftClosure C)
  have h : ∀ Y : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)),
      Y = ofObj R (A.obj ((ι R).obj X.obj)) →
      ∃ (p : DGHom R X.shift T.obj Y) (s : DGHom R (-X.shift) Y T.obj),
        DGTwistedObject.dgHomEquiv R T.obj T.obj 0 (dgComp R p s (add_neg_cancel _)) =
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
  obtain ⟨p, s, e⟩ := h _ (embedding_obj_obj R C X.obj)
  exact ⟨p, s, e⟩

/-- The identity of a one-sided twisted complex is a sum of homogeneous composites through
the embedded unshifted terms. The projection to a term shifted by `n` has degree `n`. -/
theorem exists_sum_dgComp_eq_dgId (T : DGPretriangulatedEnvelope R C) :
    ∃ (p : ∀ i, DGHom R (T.obj.obj.X i).shift T ((embedding R C).obj (T.obj.obj.X i).obj))
      (s : ∀ i, DGHom R (-(T.obj.obj.X i).shift) ((embedding R C).obj (T.obj.obj.X i).obj) T),
      ∑ i, dgComp R (p i) (s i) (add_neg_cancel _) = dgId R T := by
  choose p s h using exists_summand_factors R T
  refine ⟨p, s, ?_⟩
  apply (DGTwistedObject.dgHomEquiv R T.obj T.obj 0).injective
  rw [map_sum, DGFullSubcategory.dgId_eq, DGTwistedObject.dgHomEquiv_dgId]
  simp only [DGFullSubcategory.dgComp_eq]
  exact (Finset.sum_congr rfl fun i _ ↦ h i).trans (sum_dgComp_proj_single R T.obj.obj)

end TauCeti.DGPretriangulatedEnvelope
