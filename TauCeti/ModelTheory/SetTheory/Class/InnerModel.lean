/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class
import TauCeti.ModelTheory.SetTheory.LevyHierarchy.Elementary
import TauCeti.ModelTheory.SetTheory.Ordinal
import TauCeti.SetTheory.ZFC.Rank

/-!
# Inner models

An *inner model* is a transitive class of sets that contains every ordinal and satisfies ZF with
the membership it inherits from the universe. Inner models are the transitive classes as tall as
the universe in which set theory can be carried out. The universe itself is the largest one, and
every transitive class into which an inner model embeds elementarily is one: the embedding does not
lower ranks, so the class contains ordinals above any given one.

## Main declarations

* `ZFClass.IsInnerModel`: a transitive class containing every ordinal and satisfying ZF.
* `ZFClass.isInnerModel_univ`: the universe is an inner model.
* `ZFClass.IsInnerModel.of_elementaryEmbedding`: a transitive class into which an inner model
  embeds elementarily is an inner model.
* `ZFClass.IsTransitive.isInnerModel_of_elementaryEmbedding`: a transitive class into which the
  universe embeds elementarily is an inner model.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 13
  (inner models of ZF).
-/

public section

universe u

open FirstOrder Language

namespace ZFClass

variable {C : ZFClass.{u}}

/-- A class of sets is an *inner model* when it is transitive, contains every von Neumann ordinal
and satisfies ZF with the membership inherited from the universe. -/
structure IsInnerModel (C : ZFClass.{u}) : Prop where
  /-- An inner model is a transitive class. -/
  isTransitive : C.IsTransitive
  /-- An inner model contains every von Neumann ordinal. -/
  toZFSet_mem (a : Ordinal.{u}) : a.toZFSet ∈ C
  /-- An inner model satisfies ZF. -/
  model_zf : C ⊨ Theory.zf

/-- An inner model contains every ordinal. -/
theorem IsInnerModel.mem_of_isOrdinal (hC : C.IsInnerModel) {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    x ∈ C :=
  hx.toZFSet_rank_eq ▸ hC.toZFSet_mem x.rank

/-- The universe of sets is an inner model. -/
theorem isInnerModel_univ : IsInnerModel (Set.univ : ZFClass.{u}) where
  isTransitive := isTransitive_univ
  toZFSet_mem _ := Set.mem_univ _
  model_zf := (Theory.zfc_model_iff.1 model_zfc_univ).2

/-- A transitive class into which an inner model embeds elementarily is an inner model. -/
theorem IsInnerModel.of_elementaryEmbedding {D : ZFClass.{u}} (hD : D.IsInnerModel)
    (hC : C.IsTransitive) (j : D ↪ₑ[Language.set] C) : C.IsInnerModel where
  isTransitive := hC
  toZFSet_mem a := by
    let x : D := ⟨a.toZFSet, hD.toZFSet_mem a⟩
    have hord : (j x : ZFSet.{u}).IsOrdinal := by
      have h := j.map_formula Language.set.isOrdinalFormula fun _ ↦ x
      rw [hC.realize_isOrdinalFormula, hD.isTransitive.realize_isOrdinalFormula] at h
      exact h.2 (ZFSet.isOrdinal_toZFSet a)
    have hrank : a ≤ (j x : ZFSet.{u}).rank := by
      simpa only [x, Ordinal.rank_toZFSet] using
        hD.isTransitive.rank_le_rank_apply (j := fun y ↦ j y) (fun y z hyz ↦ by
          simpa only [relMap_mem, Matrix.cons_val_zero, Matrix.cons_val_one] using
            ((j.isSigmaElementary 0).relMap_mem_iff y z).2 (by simpa using hyz))
          x
    exact hC.isLowerSet_ordinals hrank (by
      rw [Set.mem_ofPred_eq, hord.toZFSet_rank_eq]
      exact (j x).property)
  model_zf := (j.theory_model_iff _).1 hD.model_zf

/-- A transitive class into which the universe of sets embeds elementarily is an inner model. -/
theorem IsTransitive.isInnerModel_of_elementaryEmbedding (hC : C.IsTransitive)
    (j : ZFSet.{u} ↪ₑ[Language.set] C) : C.IsInnerModel :=
  -- The universal class is the structure on the top substructure of the universe.
  isInnerModel_univ.of_elementaryEmbedding hC
    (j.comp (Substructure.topEquiv (L := Language.set)).toElementaryEmbedding)

end ZFClass
