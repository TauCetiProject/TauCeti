/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Splitting covers in a Grothendieck topology

In a category with coproducts of the indicated size, we study when every covering family
of an object admits a section of its coproduct map.

## Main results

* `GrothendieckTopology.coverSplits` and `coverSplits_iff` express the section condition.
* `coverSplits_iff_lifting` tests it by lifting every map into the object.
* `coverSplits.of_le` passes the condition to a coarser topology.
* `coverSplits_bot` and `coverSplits_top_iff` treat the extremal topologies.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), Definition 7.1.
* Mathlib, `CategoryTheory.IsSplitEpi` and `CategoryTheory.Sieve.ofArrows`.
-/

public section

namespace CategoryTheory.GrothendieckTopology

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]

/-- Every covering family indexed by a type in universe `w` has a split coproduct map. -/
def coverSplits (J : GrothendieckTopology C) (X : C) : Prop :=
  ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X),
    Sieve.ofArrows U f ∈ J X → IsSplitEpi (Sigma.desc f)

/-- Splitting all covers means that each covering coproduct map admits a section. -/
theorem coverSplits_iff (J : GrothendieckTopology C) (X : C) :
    J.coverSplits.{w} X ↔
      ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X), Sieve.ofArrows U f ∈ J X →
        ∃ s : X ⟶ ∐ U, s ≫ Sigma.desc f = 𝟙 X := by
  constructor
  · intro h I U f hf
    have := h f hf
    exact ⟨section_ (Sigma.desc f), IsSplitEpi.id _⟩
  · intro h I U f hf
    obtain ⟨s, hs⟩ := h f hf
    exact IsSplitEpi.mk' ⟨s, hs⟩

/-- All covers split exactly when every map into the object lifts through each covering
coproduct map. -/
theorem coverSplits_iff_lifting (J : GrothendieckTopology C) (X : C) :
    J.coverSplits.{w} X ↔
      ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X), Sieve.ofArrows U f ∈ J X →
        ∀ ⦃Y : C⦄ (g : Y ⟶ X), ∃ l : Y ⟶ ∐ U, l ≫ Sigma.desc f = g := by
  rw [coverSplits_iff]
  constructor
  · intro h I U f hf Y g
    obtain ⟨s, hs⟩ := h f hf
    exact ⟨g ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
  · exact fun h _ _ f hf ↦ h f hf (𝟙 X)

/-- If every `K`-cover splits, then every cover for a coarser topology `J` splits. -/
theorem coverSplits.of_le {J K : GrothendieckTopology C} {X : C}
    (h : K.coverSplits.{w} X) (hJK : J ≤ K) : J.coverSplits.{w} X :=
  fun _ _ f hf ↦ h f (le_def.mp hJK X hf)

/-- Every object has split covers for the topology in which only maximal sieves cover. -/
@[simp]
theorem coverSplits_bot (X : C) : (⊥ : GrothendieckTopology C).coverSplits.{w} X := by
  rw [coverSplits_iff]
  intro I U f hf
  have hid : Sieve.ofArrows U f (𝟙 X) := by
    rw [bot_covering.mp hf]
    trivial
  obtain ⟨i, g, hg⟩ := Sieve.ofArrows.exists hid
  exact ⟨g ≫ Sigma.ι U i, by rw [Category.assoc, Sigma.ι_comp_desc, hg]⟩

/-- For the topology in which every sieve covers, all covers of an object split exactly
when the object is initial. -/
theorem coverSplits_top_iff (X : C) :
    (⊤ : GrothendieckTopology C).coverSplits.{w} X ↔ Nonempty (IsInitial X) := by
  rw [coverSplits_iff]
  constructor
  · intro h
    let U : PEmpty.{w + 1} → C := fun _ ↦ X
    obtain ⟨s, hs⟩ := h (U := U) (fun _ ↦ 𝟙 X) top_covering
    refine ⟨IsInitial.ofUniqueHom (fun Y ↦ s ≫ Sigma.desc (f := U) (fun i ↦ i.elim)) ?_⟩
    intro Y g
    rw [← Category.id_comp g, ← hs, Category.assoc]
    congr 1
    apply Sigma.hom_ext
    exact fun i ↦ i.elim
  · rintro ⟨h⟩ I U f _
    exact ⟨h.to _, h.hom_ext _ _⟩

end CategoryTheory.GrothendieckTopology

end

open CategoryTheory CategoryTheory.GrothendieckTopology

example : (⊥ : GrothendieckTopology TopCat.{0}).coverSplits.{0} (TopCat.of Bool) :=
  coverSplits_bot _

example : (⊤ : GrothendieckTopology TopCat.{0}).coverSplits.{0} (TopCat.of PEmpty) :=
  (coverSplits_top_iff _).mpr ⟨TopCat.isInitialPEmpty⟩

example : ¬ (⊤ : GrothendieckTopology TopCat.{0}).coverSplits.{0} (TopCat.of PUnit) := by
  rw [coverSplits_top_iff]
  rintro ⟨h⟩
  exact (h.to (TopCat.of PEmpty) PUnit.unit).elim
