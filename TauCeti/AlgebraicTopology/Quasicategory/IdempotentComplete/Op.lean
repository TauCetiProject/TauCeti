/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.IdempotentComplete
public import Mathlib.AlgebraicTopology.SimplicialSet.Op
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Op
import TauCeti.CategoryTheory.Idempotents.Walking.Op

/-!
# Idempotent completeness of the opposite

A simplicial set `X`, usually a quasicategory, is idempotent complete exactly when its opposite is.
A homotopy-coherent idempotent of `X.op` is the opposite of one of `X`, because the walking
idempotent is self-dual. A splitting passes to the opposite in the same way. So statements about
idempotent complete quasicategories can be dualized.

## Main declarations

* `SSet.isIdempotentComplete_op`: the opposite of an idempotent complete simplicial set is
  idempotent complete.
* `SSet.isIdempotentComplete_op_iff`: a simplicial set is idempotent complete exactly when its
  opposite is.
* `CategoryTheory.Retract.isIdempotentComplete`: a retract of an idempotent complete simplicial set
  is idempotent complete.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5.
-/

public section

universe u

open CategoryTheory Idempotents

namespace SSet

/-- A retract of an idempotent complete simplicial set is idempotent complete. For retracts up to
equivalence of quasicategories, see `SSet.QCat.isIdempotentComplete_of_iso_id`. -/
theorem _root_.CategoryTheory.Retract.isIdempotentComplete {X Y : SSet.{u}} (h : Retract X Y)
    [Y.IsIdempotentComplete] : X.IsIdempotentComplete where
  exists_nerveMap_toKaroubi_comp_eq F := by
    obtain ⟨G, hG⟩ := IsIdempotentComplete.exists_nerveMap_toKaroubi_comp_eq (F ≫ h.i)
    exact ⟨G ≫ h.r, by rw [reassoc_of% hG, h.retract, Category.comp_id]⟩

/-- The opposite of an idempotent complete simplicial set is idempotent complete. -/
instance isIdempotentComplete_op (X : SSet.{u}) [X.IsIdempotentComplete] :
    X.op.IsIdempotentComplete where
  exists_nerveMap_toKaroubi_comp_eq F := by
    -- Up to the duality of the walking idempotent, `F` is the opposite of an idempotent of `X`.
    obtain ⟨F', hF'⟩ := opEquivalence.functor.map_surjective
      ((nerve.opIso _).inv ≫ nerveMap WalkingIdempotent.toOp.leftOp ≫ F)
    obtain ⟨G, hG⟩ := IsIdempotentComplete.exists_nerveMap_toKaroubi_comp_eq F'
    -- The duality extends to the walking split idempotent, whose opposite is idempotent complete.
    obtain ⟨K, hK⟩ := IsIdempotentComplete.exists_nerveMap_toKaroubi_comp_eq
      (nerveMap (WalkingIdempotent.toOp.{u} ⋙ (toKaroubi WalkingIdempotent.{u}).op))
    have hF : (nerve.opIso _).hom ≫ opFunctor.map F' = nerveMap WalkingIdempotent.toOp.leftOp ≫ F :=
      (Iso.eq_inv_comp _).1 hF'
    refine ⟨K ≫ (nerve.opIso _).hom ≫ opFunctor.map G, ?_⟩
    rw [reassoc_of% hK, Functor.nerveMap_comp, Category.assoc, nerve.opIso_hom_naturality_assoc,
      ← Functor.map_comp, hG]
    rw [hF, ← Category.assoc, ← Functor.nerveMap_comp, WalkingIdempotent.toOp_comp_leftOp_toOp,
      TauCeti.nerveMap_id, Category.id_comp]

/-- **Idempotent completeness is self-dual.** A simplicial set is idempotent complete exactly when
its opposite is. -/
@[simp]
theorem isIdempotentComplete_op_iff {X : SSet.{u}} :
    X.op.IsIdempotentComplete ↔ X.IsIdempotentComplete :=
  ⟨fun _ ↦ Retract.isIdempotentComplete (Y := X.op.op)
      (opFunctorCompOpFunctorIso.app X).symm.retract,
    fun _ ↦ inferInstance⟩

end SSet
