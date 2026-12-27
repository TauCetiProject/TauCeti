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

In Scholze's definition of a totally disconnected perfectoid space, every open cover
`{Uᵢ}` of `X` must admit a section of the map `∐ Uᵢ ⟶ X`. We isolate this condition for
covering families in a Grothendieck topology. We do not compare it with the topological
predicate `TauCeti.OpenCoversSplit`.

## Main results

For a category with coproducts indexed by types in universe `w`:

* `GrothendieckTopology.CoversSplit` requires a split coproduct map for every covering
  family of this size. `coversSplit_iff` expresses this in terms of sections.
* `coversSplit_iff_lifting` tests the condition by lifting every map into the object.
* `coversSplit_iff_of_iso` transports splitting along an isomorphism of objects.
* `CoversSplit.of_le` passes the condition to a coarser topology.
* `coversSplit_iff_nonempty_isInitial` characterizes splitting by initiality when the
  empty sieve covers the object.
* `coversSplit_bot` and `coversSplit_top_iff` treat the extremal topologies.

## References

* P. Scholze, *Étale cohomology of diamonds* (2017), Definition 7.1.
* Mathlib, `CategoryTheory.IsSplitEpi` and `CategoryTheory.Sieve.ofArrows`.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C]

namespace TauCeti.CategoryTheory

/-- If a family generates the maximal sieve and its coproduct exists, its coproduct map
is split epi. -/
theorem isSplitEpi_sigmaDesc_of_ofArrows_eq_top {X : C} {I : Type w} {U : I → C}
    [HasCoproduct U] (f : ∀ i, U i ⟶ X) (h : Sieve.ofArrows U f = ⊤) :
    IsSplitEpi (Sigma.desc f) := by
  obtain ⟨i, g, hg⟩ := Sieve.ofArrows.exists (Sieve.id_mem_iff_eq_top.mpr h)
  exact IsSplitEpi.mk' ⟨g ≫ Sigma.ι U i, by rw [Category.assoc, Sigma.ι_comp_desc, hg]⟩

end TauCeti.CategoryTheory

namespace CategoryTheory.GrothendieckTopology

variable [HasCoproducts.{w} C]

/-- Every covering family indexed by a type in universe `w` has a split coproduct map. -/
def CoversSplit (J : GrothendieckTopology C) (X : C) : Prop :=
  ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X),
    Sieve.ofArrows U f ∈ J X → IsSplitEpi (Sigma.desc f)

/-- All covers split if and only if every covering coproduct map is split epi. -/
theorem coversSplit_def (J : GrothendieckTopology C) (X : C) :
    J.CoversSplit.{w} X ↔
      ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X),
        Sieve.ofArrows U f ∈ J X → IsSplitEpi (Sigma.desc f) :=
  Iff.rfl

/-- If all covers of `X` split, the coproduct map of any covering family is split epi. -/
theorem CoversSplit.isSplitEpi {J : GrothendieckTopology C} {X : C} (h : J.CoversSplit.{w} X)
    {I : Type w} {U : I → C} (f : ∀ i, U i ⟶ X) (hf : Sieve.ofArrows U f ∈ J X) :
    IsSplitEpi (Sigma.desc f) :=
  h f hf

/-- Splitting all covers means that each covering coproduct map admits a section. -/
theorem coversSplit_iff (J : GrothendieckTopology C) (X : C) :
    J.CoversSplit.{w} X ↔
      ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X), Sieve.ofArrows U f ∈ J X →
        ∃ s : X ⟶ ∐ U, s ≫ Sigma.desc f = 𝟙 X := by
  constructor
  · intro h I U f hf
    have := h.isSplitEpi f hf
    exact ⟨section_ (Sigma.desc f), IsSplitEpi.id _⟩
  · intro h I U f hf
    obtain ⟨s, hs⟩ := h f hf
    exact IsSplitEpi.mk' ⟨s, hs⟩

/-- All covers split exactly when every map into the object lifts through each covering
coproduct map. -/
theorem coversSplit_iff_lifting (J : GrothendieckTopology C) (X : C) :
    J.CoversSplit.{w} X ↔
      ∀ ⦃I : Type w⦄ ⦃U : I → C⦄ (f : ∀ i, U i ⟶ X), Sieve.ofArrows U f ∈ J X →
        ∀ ⦃Y : C⦄ (g : Y ⟶ X), ∃ l : Y ⟶ ∐ U, l ≫ Sigma.desc f = g := by
  rw [coversSplit_iff]
  constructor
  · intro h I U f hf Y g
    obtain ⟨s, hs⟩ := h f hf
    exact ⟨g ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
  · exact fun h _ _ f hf ↦ h f hf (𝟙 X)

/-- If every `K`-cover splits, then every cover for a coarser topology `J` splits. -/
theorem CoversSplit.of_le {J K : GrothendieckTopology C} {X : C}
    (h : K.CoversSplit.{w} X) (hJK : J ≤ K) : J.CoversSplit.{w} X :=
  fun _ _ f hf ↦ h f (le_def.mp hJK X hf)

/-- Splitting of all covers passes across an isomorphism of objects. -/
theorem CoversSplit.of_iso {J : GrothendieckTopology C} {X Y : C} (e : X ≅ Y)
    (h : J.CoversSplit.{w} X) : J.CoversSplit.{w} Y := by
  rw [coversSplit_iff]
  intro I U f hf
  have hp := J.pullback_stable e.hom hf
  rw [Sieve.pullback_ofArrows_of_iso] at hp
  obtain ⟨s, hs⟩ := (coversSplit_iff_lifting J X).mp h (fun i ↦ f i ≫ e.inv) hp e.inv
  have hd : Sigma.desc f ≫ e.inv = Sigma.desc (fun i ↦ f i ≫ e.inv) :=
    (colimit.desc_extend (Cofan.mk Y f) e.inv).symm
  exact ⟨s, by rw [← cancel_mono e.inv, Category.assoc, hd, hs, Category.id_comp]⟩

/-- Isomorphic objects have equivalent cover splitting conditions. -/
theorem coversSplit_iff_of_iso (J : GrothendieckTopology C) {X Y : C} (e : X ≅ Y) :
    J.CoversSplit.{w} X ↔ J.CoversSplit.{w} Y :=
  ⟨CoversSplit.of_iso e, CoversSplit.of_iso e.symm⟩

/-- Every object has split covers for the topology in which only maximal sieves cover. -/
@[simp]
theorem coversSplit_bot (X : C) : (⊥ : GrothendieckTopology C).CoversSplit.{w} X :=
  fun _ _ f hf ↦
    TauCeti.CategoryTheory.isSplitEpi_sigmaDesc_of_ofArrows_eq_top f (bot_covering.mp hf)

/-- Every cover of an initial object splits in any Grothendieck topology. -/
theorem coversSplit_of_isInitial (J : GrothendieckTopology C) {X : C} (h : IsInitial X) :
    J.CoversSplit.{w} X :=
  fun _ _ f _ ↦ h.isSplitEpi_to (Sigma.desc f)

/-- If the empty sieve covers `X`, all covers of `X` split exactly when `X` is initial. -/
theorem coversSplit_iff_nonempty_isInitial {J : GrothendieckTopology C} {X : C}
    (h : ⊥ ∈ J X) : J.CoversSplit.{w} X ↔ Nonempty (IsInitial X) := by
  constructor
  · intro hs
    let U : PEmpty.{w + 1} → C := fun _ ↦ X
    let f : ∀ i, U i ⟶ X := fun _ ↦ 𝟙 X
    obtain ⟨s, he⟩ := (coversSplit_iff J X).mp hs f (J.superset_covering bot_le h)
    have hI : IsInitial (∐ U) :=
      isColimitEquivIsInitialOfIsEmpty C _ (colimit.isColimit (Discrete.functor U))
    exact ⟨hI.ofIso ⟨Sigma.desc f, s, hI.hom_ext _ _, he⟩⟩
  · exact fun ⟨hi⟩ ↦ coversSplit_of_isInitial J hi

/-- For the topology in which every sieve covers, all covers of an object split exactly
when the object is initial. -/
@[simp]
theorem coversSplit_top_iff (X : C) :
    (⊤ : GrothendieckTopology C).CoversSplit.{w} X ↔ Nonempty (IsInitial X) :=
  coversSplit_iff_nonempty_isInitial top_covering

end CategoryTheory.GrothendieckTopology

end

open CategoryTheory CategoryTheory.GrothendieckTopology

example : (⊥ : GrothendieckTopology TopCat.{0}).CoversSplit.{0} (TopCat.of Bool) :=
  coversSplit_bot _

example : (⊤ : GrothendieckTopology TopCat.{0}).CoversSplit.{0} (TopCat.of PEmpty) :=
  (coversSplit_top_iff _).mpr ⟨TopCat.isInitialPEmpty⟩

example : ¬ (⊤ : GrothendieckTopology TopCat.{0}).CoversSplit.{0} (TopCat.of PUnit) := by
  rw [coversSplit_top_iff]
  rintro ⟨h⟩
  exact (h.to (TopCat.of PEmpty) PUnit.unit).elim
