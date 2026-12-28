/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.DirectSum
public import TauCeti.Algebra.Module.GradedModule.GradedObject
import TauCeti.CategoryTheory.Limits.Pi

/-!
# Direct sums of internal gradings and coproducts of graded objects

The direct sum of a family of internal gradings has, in each degree `p`, the direct sum of the
pieces of degree `p`. So its homogeneous pieces, as a Mathlib graded object, are the coproduct of
the graded objects of homogeneous pieces of the family, with the inclusions of the summands
restricted to homogeneous pieces as injections. The grading indices may be any type; the module
universe contains the universe of the index type of the family, as for direct sums of modules.

## Main definitions

* `TauCeti.InternalGrading.directSumCofan`: the homogeneous pieces of a direct sum of internal
  gradings, as a cofan over the graded objects of homogeneous pieces of the summands.
* `TauCeti.InternalGrading.directSumCofanEvalIsColimit`: in each degree this cofan is a coproduct
  of modules.
* `TauCeti.InternalGrading.directSumCofanIsColimit`: the cofan is a coproduct of graded objects.
-/

public section

open CategoryTheory Limits
open scoped DirectSum

namespace TauCeti.InternalGrading

universe u v w w'

variable {R : Type u} [Ring R] {J : Type w} [DecidableEq J] {M : J → Type (max w v)}
  [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] {ι : Type w'} [DecidableEq ι]
  (G : ∀ j, InternalGrading R (M j) ι)

/-- The homogeneous pieces of a direct sum of internal gradings, as a cofan in Mathlib's category of
graded objects. The injection of the summand `j` restricts the inclusion of `M j` in the direct sum
to homogeneous pieces. The abbreviation retains the concrete point for computations with elements of
the direct sum. -/
abbrev directSumCofan : Cofan fun j ↦ (G j).toGradedObject :=
  Cofan.mk (directSum G).toGradedObject fun j p ↦ ModuleCat.ofHom <|
    (DirectSum.lof R J M j).restrict fun x hx ↦ by
      rw [directSum_piece]
      exact lof_mem_directSumPiece G p j ⟨x, hx⟩

/-- The point of the cofan is the graded object of homogeneous pieces of the direct sum. -/
@[simp]
theorem directSumCofan_pt : (directSumCofan G).pt = (directSum G).toGradedObject := (rfl)

/-- On underlying elements, the injections of the cofan are the inclusions of the summands in the
direct sum. -/
theorem coe_directSumCofan_inj_apply (j : J) (p : ι) (x : (G j).piece p) :
    Subtype.val ((directSumCofan G).inj j p x) = DirectSum.lof R J M j x := by
  rw [cofan_mk_inj, ModuleCat.ofHom_apply, LinearMap.coe_restrict_apply]

/-- In each degree, the homogeneous piece of a direct sum of internal gradings is the coproduct of
the homogeneous pieces of the summands. -/
noncomputable def directSumCofanEvalIsColimit (p : ι) :
    IsColimit (Cofan.mk ((directSumCofan G).pt p) fun j ↦ (directSumCofan G).inj j p) :=
  (ModuleCat.coproductCoconeIsColimit fun j ↦ (G j).toGradedObject p).ofIsoColimit <|
    Cofan.ext ((directSumPieceEquiv G p).trans
      (LinearEquiv.ofEq _ _ (directSum_piece G p).symm)).toModuleIso fun j ↦ by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
        simp [ModuleCat.coproductCocone]

/-- **The homogeneous pieces of a direct sum of internal gradings are the coproduct, in the category
of graded objects, of the homogeneous pieces of the summands.** -/
noncomputable def directSumCofanIsColimit : IsColimit (directSumCofan G) :=
  Cocone.isColimitOfPiEval (C := fun _ ↦ ModuleCat R) _ fun p ↦
    (Cofan.isColimitMapCoconeEquiv _ _ _).symm (directSumCofanEvalIsColimit G p)

end TauCeti.InternalGrading
