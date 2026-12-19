/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.GradedObject
public import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Internal gradings and graded objects

This file compares two presentations of a graded module.
An `InternalGrading R M ι` presents all degrees inside one total module `M`, while a
`CategoryTheory.GradedObject ι (ModuleCat R)` presents the homogeneous modules separately.

The categorical total of the graded-object presentation of an internal grading is
canonically isomorphic to the original module. Conversely, a graded object has a canonical
internal grading on the external direct sum of its components, and recovering its graded-object
presentation gives the original object degreewise.

## Main definitions

* `InternalGrading.toGradedObject`: the family of homogeneous pieces as a Mathlib graded object.
* `InternalGrading.totalIso`: the canonical isomorphism from its categorical total to the
  original module.
* `InternalGrading.ofGradedObject`: the canonical internal grading on the external direct sum of
  a graded object.
* `InternalGrading.ofGradedObjectToGradedObjectIso`: the degreewise comparison with the original
  graded object.
-/

public section

open CategoryTheory Limits
open scoped DirectSum

namespace TauCeti

universe u v w

namespace InternalGrading

variable {ι : Type w} [DecidableEq ι]

section ToGradedObject

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The homogeneous pieces of an internal grading, regarded as a Mathlib graded object. -/
abbrev toGradedObject (G : InternalGrading R M ι) :
    GradedObject ι (ModuleCat.{v} R) :=
  fun p ↦ ModuleCat.of R (G.piece p)

variable {M : Type (max v w)} [AddCommGroup M] [Module R M]

/-- The categorical total of the graded-object presentation is the original total module.
The module universe contains the index universe, as required for the categorical direct sum. -/
noncomputable def totalIso (G : InternalGrading R M ι) :
    ∐ G.toGradedObject ≅ ModuleCat.of R M :=
  ModuleCat.coprodIsoDirectSum G.toGradedObject ≪≫
    (DirectSum.decomposeLinearEquiv G.piece).symm.toModuleIso

/-- On a homogeneous piece, the total comparison is the inclusion into the original module. -/
@[reassoc (attr := simp)]
theorem ι_totalIso_hom (G : InternalGrading R M ι) (p : ι) :
    Sigma.ι G.toGradedObject p ≫ G.totalIso.hom = ModuleCat.ofHom (G.piece p).subtype := by
  rw [totalIso, Iso.trans_hom, ← Category.assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  ext x
  exact DirectSum.decomposeLinearEquiv_symm_lof G.piece p x

end ToGradedObject

section OfGradedObject

variable (R : Type u) [Ring R] (X : GradedObject ι (ModuleCat.{v} R))

/-- The copy of the degree-`p` component inside the external direct sum of a graded object. -/
abbrev gradedObjectPiece (p : ι) : Submodule R (⨁ q : ι, X q) :=
  LinearMap.range (DirectSum.lof R ι (fun q ↦ X q) p)

/-- A component of a graded object is linearly equivalent to its copy in the external direct sum. -/
noncomputable def gradedObjectPieceEquiv (p : ι) : X p ≃ₗ[R] gradedObjectPiece R X p :=
  LinearEquiv.ofInjective (DirectSum.lof R ι (fun q ↦ X q) p) (DirectSum.of_injective _)

/-- The canonical component equivalence agrees with the direct-sum inclusion. -/
@[simp]
theorem gradedObjectPieceEquiv_apply (p : ι) (x : X p) :
    ((gradedObjectPieceEquiv R X p x : gradedObjectPiece R X p) : ⨁ q : ι, X q) =
      DirectSum.lof R ι (fun q ↦ X q) p x := by
  rw [gradedObjectPieceEquiv]
  exact LinearEquiv.ofInjective_apply _ x

private noncomputable def gradedObjectPiecesEquiv :
    (⨁ p : ι, X p) ≃ₗ[R] (⨁ p : ι, gradedObjectPiece R X p) :=
  DirectSum.congrLinearEquiv fun p ↦ gradedObjectPieceEquiv R X p

private theorem gradedObjectPiecesEquiv_lof (p : ι) (x : X p) :
    gradedObjectPiecesEquiv R X (DirectSum.lof R ι (fun q ↦ X q) p x) =
      DirectSum.lof R ι (fun q ↦ gradedObjectPiece R X q) p
        ((gradedObjectPieceEquiv R X p).toLinearMap x) := by
  -- Expose the bundled linear map so Mathlib's direct-sum application lemmas can rewrite it.
  change (gradedObjectPiecesEquiv R X).toLinearMap
    (DirectSum.lof R ι (fun q ↦ X q) p x) = _
  rw [gradedObjectPiecesEquiv, DirectSum.congrLinearEquiv_toLinearMap, DirectSum.lmap_lof]

private theorem gradedObjectPiecesEquiv_symm_eq_coeLinearMap :
    (gradedObjectPiecesEquiv R X).symm.toLinearMap =
      DirectSum.coeLinearMap (gradedObjectPiece R X) := by
  apply DirectSum.linearMap_ext R
  intro p
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
  apply (LinearEquiv.symm_apply_eq (gradedObjectPiecesEquiv R X)).2
  obtain ⟨y, hy⟩ := x.property
  have hx : x = gradedObjectPieceEquiv R X p y := by
    apply Subtype.ext
    rw [gradedObjectPieceEquiv_apply]
    exact hy.symm
  rw [← hy, hx]
  exact (gradedObjectPiecesEquiv_lof R X p y).symm

/-- The external direct sum of a graded object carries the internal grading by its canonical
component copies. -/
noncomputable def ofGradedObject : InternalGrading R (⨁ p : ι, X p) ι where
  piece := gradedObjectPiece R X
  isInternal := by
    -- `IsInternal` uses additive recomposition; its linear version has the same underlying map.
    change Function.Bijective (DirectSum.coeLinearMap (gradedObjectPiece R X))
    rw [← gradedObjectPiecesEquiv_symm_eq_coeLinearMap]
    exact (gradedObjectPiecesEquiv R X).symm.bijective

@[simp]
theorem ofGradedObject_piece (p : ι) :
    (ofGradedObject R X).piece p = gradedObjectPiece R X p :=
  (rfl)

/-- Membership in a canonical homogeneous piece is membership in the image of its inclusion.
This is not `@[simp]`: `simp` already normalizes it via `ofGradedObject_piece` and
`LinearMap.mem_range`. -/
theorem mem_ofGradedObject_piece_iff {p : ι} {x : ⨁ q : ι, X q} :
    x ∈ (ofGradedObject R X).piece p ↔ ∃ y, DirectSum.lof R ι (fun q ↦ X q) p y = x := by
  rw [ofGradedObject_piece, LinearMap.mem_range]

/-- The canonical inclusion of a component lands in its homogeneous piece.
For explicit use: `simp` already finds the inclusion witness after reducing membership to
`LinearMap.mem_range`. -/
theorem lof_mem_ofGradedObject_piece (p : ι) (y : X p) :
    DirectSum.lof R ι (fun q ↦ X q) p y ∈ (ofGradedObject R X).piece p :=
  (mem_ofGradedObject_piece_iff R X).2 ⟨y, rfl⟩

variable (X : GradedObject ι (ModuleCat.{max v w} R))

/-- Recovering the graded-object presentation of the canonical internal grading returns the
original graded object degreewise. -/
noncomputable def ofGradedObjectToGradedObjectIso :
    (ofGradedObject R X).toGradedObject ≅ X := by
  apply GradedObject.isoMk
  intro p
  exact (gradedObjectPieceEquiv R X p).symm.toModuleIso

/-- The underlying element of the inverse comparison is the canonical direct-sum inclusion. -/
@[simp]
theorem ofGradedObjectToGradedObjectIso_inv_apply (p : ι) (x : X p) :
    ((ofGradedObjectToGradedObjectIso R X).inv p x : ⨁ q : ι, X q) =
      DirectSum.lof R ι (fun q ↦ X q) p x := by
  rw [ofGradedObjectToGradedObjectIso]
  exact gradedObjectPieceEquiv_apply R X p x

/-- Applying the forward comparison and then including its component recovers the original
element of the external direct sum. -/
@[simp]
theorem ofGradedObjectToGradedObjectIso_hom_apply (p : ι)
    (x : (ofGradedObject R X).toGradedObject p) :
    DirectSum.lof R ι (fun q ↦ X q) p
        ((ofGradedObjectToGradedObjectIso R X).hom p x) = x := by
  have hx : (ofGradedObjectToGradedObjectIso R X).inv p
      ((ofGradedObjectToGradedObjectIso R X).hom p x) = x := by
    rw [← ModuleCat.comp_apply]
    calc
      _ = (𝟙 _ : (ofGradedObject R X).toGradedObject p ⟶
          (ofGradedObject R X).toGradedObject p) x :=
        congrArg (fun f ↦ f x)
          ((ofGradedObjectToGradedObjectIso R X).hom_inv_id_eval p)
      _ = x := ModuleCat.id_apply _ x
  calc
    _ = ((ofGradedObjectToGradedObjectIso R X).inv p
        ((ofGradedObjectToGradedObjectIso R X).hom p x) : ⨁ q : ι, X q) :=
      (ofGradedObjectToGradedObjectIso_inv_apply R X p _).symm
    _ = x := congrArg Subtype.val hx

end OfGradedObject

end InternalGrading

end TauCeti
