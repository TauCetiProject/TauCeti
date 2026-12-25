/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adjunction.FullyFaithful
public import TauCeti.CategoryTheory.Bicategory.Path.Adjunction.Basic
public import TauCeti.CategoryTheory.Bicategory.Path.Functor
public import TauCeti.CategoryTheory.Bicategory.Adj.Functor

/-!
# Specified adjunctions under path evaluation

An adjunction between arbitrary paths corresponds to an adjunction between their evaluated
1-cells. Evaluation inserts the concatenation comparison in the unit and its inverse in the
counit. Conversely, these comparisons lift a specified adjunction to the paths. Both round
trips recover the full unit and counit, even when one of the paths is empty.

The inverse reflects the adjunction along the locally fully faithful evaluation pseudofunctor.
No strictness of the ambient bicategory is assumed.

Evaluation also lifts to the bicategory of specified path adjunctions, using
`Pseudofunctor.mapAdj`. Its local functors are equivalences on the categories of
specified adjunctions and conjugate pairs, not just on adjunctions with fixed adjoints.
The singleton pseudofunctor's action on specified adjunctions agrees with `toPaths`,
so its identity and composite comparisons apply to transferred singleton adjunctions.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Proposition 2.5 and comparisons 2.7, 2.9–2.10.
-/

public section

open CategoryTheory CategoryTheory.Bicategory Quiver

universe w v u

namespace TauCeti.Bicategory.Paths

variable {B : Type u} [Bicategory.{w, v} B] {a b : Paths B}
  (p : a ⟶ b) (q : b ⟶ a)

/-- Lift an adjunction of evaluated arrows to the given paths by local full faithfulness
of evaluation. The unit and counit insert the concatenation comparisons. -/
def liftAdjunction (adj : p.eval ⊣ q.eval) : p ⊣ q :=
  (evaluation B).liftAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- The lifted unit inserts the inverse concatenation comparison. -/
@[simp]
theorem liftAdjunction_unit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).unit = adj.unit ≫ (Path.evalComp p q).inv :=
  ((evaluation B).map₂_liftAdjunction_unit (fun _ _ ↦ { preimage θ := θ }) adj).trans
    (Category.id_comp (obj := a.as ⟶ a.as) _)

/-- The lifted counit inserts the concatenation comparison. -/
@[simp]
theorem liftAdjunction_counit (adj : p.eval ⊣ q.eval) :
    (liftAdjunction p q adj).counit = (Path.evalComp q p).hom ≫ adj.counit :=
  ((evaluation B).map₂_liftAdjunction_counit (fun _ _ ↦ { preimage θ := θ }) adj).trans
    (congrArg (fun θ ↦ (Path.evalComp q p).hom ≫ θ) (Category.comp_id adj.counit))

/-- Evaluation of a lifted adjunction recovers its specified unit and counit. -/
@[simp]
theorem mapAdjunction_liftAdjunction (adj : p.eval ⊣ q.eval) :
    (evaluation B).mapAdjunction (liftAdjunction p q adj) = adj :=
  (evaluation B).mapAdjunction_liftAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- Lifting an evaluated adjunction recovers its specified unit and counit. -/
@[simp]
theorem liftAdjunction_mapAdjunction (adj : p ⊣ q) :
    liftAdjunction p q ((evaluation B).mapAdjunction adj) = adj :=
  (evaluation B).liftAdjunction_mapAdjunction (fun _ _ ↦ { preimage θ := θ }) adj

/-- Evaluation and lifting are inverse on the full specified adjunction data. -/
def evaluationAdjunctionEquiv : (p ⊣ q) ≃ (p.eval ⊣ q.eval) :=
  (evaluation B).adjunctionEquiv (fun _ _ ↦ { preimage θ := θ })

/-- Evaluation acts by Mathlib's pseudofunctor action on adjunctions. -/
@[simp]
theorem evaluationAdjunctionEquiv_apply (adj : p ⊣ q) :
    evaluationAdjunctionEquiv p q adj = (evaluation B).mapAdjunction adj :=
  (evaluation B).adjunctionEquiv_apply _ adj

/-- The inverse correspondence is the specified lift to the original paths. -/
@[simp]
theorem evaluationAdjunctionEquiv_symm_apply (adj : p.eval ⊣ q.eval) :
    (evaluationAdjunctionEquiv p q).symm adj = liftAdjunction p q adj :=
  (evaluation B).adjunctionEquiv_symm_apply _ adj

variable {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Lifting to singleton paths agrees with the specified singleton transfer. -/
@[simp]
theorem liftAdjunction_toPath (adj : f ⊣ g) :
    liftAdjunction (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath adj = adj.toPaths := by
  apply (evaluation B).mapAdjunction_injective
  refine (mapAdjunction_liftAdjunction (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath adj).trans ?_
  ext
  · simp only [Pseudofunctor.mapAdjunction_unit, evaluation_mapId,
      evaluation_mapComp, Adjunction.toPaths_unit, Iso.refl_inv]
    rw [Path.evalComp_toPath_toPath]
    dsimp only [evaluation, CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp,
      Path.eval]
    simp
  · simp only [Pseudofunctor.mapAdjunction_counit, evaluation_mapId,
      evaluation_mapComp, Adjunction.toPaths_counit, Iso.refl_hom]
    rw [Path.evalComp_toPath_toPath]
    dsimp only [evaluation, CategoryStruct.id, CategoryStruct.comp, Quiver.Hom.toPath, Path.comp,
      Path.eval]
    simp

variable (B)

/-- Evaluation of specified path adjunctions is an equivalence on each hom-category.
Every ambient adjunction is represented by its lift between singleton paths. -/
instance adjunctionEvaluationIsEquivalence (a b : Paths B) :
    ((evaluation B).mapAdj.mapFunctor (Adj.mk a) (Adj.mk b)).IsEquivalence where
  essSurj := {
    mem_essImage f := by
      refine ⟨Adj.Hom.mk (liftAdjunction (a := a) (b := b)
        f.l.toPath f.r.toPath f.adj), ⟨eqToIso ?_⟩⟩
      exact congrArg Adj.Hom.mk (mapAdjunction_liftAdjunction
        (a := a) (b := b) f.l.toPath f.r.toPath f.adj) }

variable {B}

/-- Mapping a specified adjunction by the singleton pseudofunctor agrees with transferring it
to singleton paths. -/
@[simp]
theorem singleton_mapAdjunction {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) :
    (singleton B).mapAdjunction adj = adj.toPaths := by
  apply (evaluation B).mapAdjunction_injective
  have hcomp : HEq ((evaluation B).mapAdjunction ((singleton B).mapAdjunction adj))
      ((Pseudofunctor.id B).mapAdjunction adj) := by
    rw [← Pseudofunctor.comp_mapAdjunction]
    exact congr_arg_heq (fun P : B ⥤ᵖ B ↦ P.mapAdjunction adj) singleton_comp_evaluation
  rw [Pseudofunctor.id_mapAdjunction] at hcomp
  have h₂ := mapAdjunction_liftAdjunction (a := ⟨a⟩) (b := ⟨b⟩) f.toPath g.toPath adj
  rw [liftAdjunction_toPath] at h₂
  exact (eq_of_heq hcomp).trans h₂.symm

end TauCeti.Bicategory.Paths
