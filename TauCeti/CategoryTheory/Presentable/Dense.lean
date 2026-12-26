/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Dense

/-!
# Common stages in canonical diagrams

An accessible functor sends the canonical diagram of an object to a colimit. A small family of
parallel maps into its stages can therefore be equalized after passing to a common later stage,
compatibly with a given wide span in the canonical diagram.
-/

public section

namespace CategoryTheory.Functor

open Limits

universe w

variable {K L : Type*} [Category* K] [Category* L] (G : K ⥤ L) (κ : Cardinal.{w})
  [Fact κ.IsRegular]

/-- Let `G` be a `κ`-accessible functor on a `κ`-accessible category. Given fewer than `κ` stages
above `T` in the canonical diagram of `Y`, and maps from a `κ`-presentable object to their images
under `G` which agree over `G Y`, there is a common later stage at which these maps agree. -/
lemma exists_common_stage [IsCardinalAccessibleCategory K κ] [G.IsCardinalAccessible κ]
    {J : Type w} (hJ : HasCardinalLT J κ) (Y : K)
    {T : CostructuredArrow (isCardinalPresentable K κ).ι Y}
    {T' : J → CostructuredArrow (isCardinalPresentable K κ).ι Y}
    (ν : ∀ j, T ⟶ T' j) {S : L} [IsCardinalPresentable S κ] {s : S ⟶ G.obj Y}
    (σ : ∀ j, S ⟶ G.obj (T' j).left.obj) (hσ : ∀ j, σ j ≫ G.map (T' j).hom = s) :
    ∃ (U : CostructuredArrow (isCardinalPresentable K κ).ι Y) (u : T ⟶ U)
      (a : ∀ j, T' j ⟶ U), (∀ j, ν j ≫ a j = u) ∧
      ∀ j j', σ j ≫ G.map (a j).left.hom = σ j' ≫ G.map (a j').left.hom := by
  let O₀ := isCardinalPresentable K κ
  have : IsFiltered (CostructuredArrow O₀.ι Y) := isFiltered_of_isCardinalFiltered _ κ
  have : PreservesColimitsOfShape (CostructuredArrow O₀.ι Y) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hG := isColimitOfPreserves G (O₀.ι.denseAt Y)
  obtain ⟨T₃, a, u₃, ha⟩ := IsCardinalFiltered.wideSpan ν hJ
  have h (j : J) : (σ j ≫ G.map (a j).left.hom) ≫ G.map T₃.hom = s := by
    rw [Category.assoc, ← G.map_comp, ObjectProperty.CostructuredArrow.left_hom_comp_hom (a j),
      hσ j]
  obtain ⟨T₄, b, hb⟩ := IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT
    κ hG hJ (fun j ↦ σ j ≫ G.map (a j).left.hom) (fun j j' ↦ by
      dsimp
      simp only [Category.id_comp]
      rw [h j, h j'])
  dsimp at b hb
  refine ⟨T₄, u₃ ≫ b, fun j ↦ a j ≫ b, fun j ↦ by rw [← Category.assoc, ha j], fun j j' ↦ ?_⟩
  simpa only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom, G.map_comp,
    Category.assoc] using hb j j'

end CategoryTheory.Functor
