/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.HasLimits

/-!
# Finite products in quasicategories

A quasicategory has finite products if every diagram indexed by a finite set, viewed as a constant
simplicial set, has a limit (`SSet.HasFiniteProducts`). This includes the empty product, that is, a
terminal vertex (`SSet.HasFiniteProducts.exists_isTerminalVertex`). A functor preserves finite
products if it preserves these limits (`SSet.PreservesFiniteProducts`).

## References

* J. Lurie, *Higher Topos Theory*, §4.4.1.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

/-- A simplicial set `C`, typically a quasicategory, *has finite products* if every diagram
`p : J ⟶ C` indexed by a finite set `J` has a limit cone. -/
class HasFiniteProducts (C : SSet.{u}) : Prop where
  exists_isLimit {J : Type u} [Finite J] (p : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ C) :
    ∃ c, slice.IsLimit p c

/-- A simplicial set with all small limits has finite products. -/
instance (C : SSet.{u}) [HasLimitsOfSize.{u, u} C] : HasFiniteProducts C where
  exists_isLimit p := hasLimitsOfSize_iff_forall_exists_isLimit.1 inferInstance p

/-- A map `F : C ⟶ D` *preserves finite products* if, for every diagram `p : J ⟶ C` indexed by a
finite set `J`, pushing cones forward along `F` sends limit cones over `p` to limit cones over
`p ≫ F`. The diagram `q = p ≫ F` is allowed up to equality. -/
class PreservesFiniteProducts {C D : SSet.{u}} (F : C ⟶ D) : Prop where
  isLimit_map {J : Type u} [Finite J] ⦃p : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ C⦄
    ⦃q : (Functor.const SimplexCategoryᵒᵖ).obj J ⟶ D⦄ (h : 𝟙 _ ≫ p ≫ F = q)
    ⦃c : (slice p) _⦋0⦌⦄ (hc : slice.IsLimit p c) :
    slice.IsLimit q ((slice.map (𝟙 _) F h).app _ c)

/-- A map which preserves small limits preserves finite products. -/
instance {C D : SSet.{u}} (F : C ⟶ D) [PreservesLimitsOfSize.{u, u} F] :
    PreservesFiniteProducts F where
  isLimit_map h _ hc :=
    (preservesLimitsOfSize_iff_forall_isLimit_map F).1 inferInstance h hc

/-- The identity preserves finite products. -/
instance PreservesFiniteProducts.id (C : SSet.{u}) : PreservesFiniteProducts (𝟙 C) :=
  inferInstance

/-- A composite of maps which preserve finite products preserves finite products. -/
instance PreservesFiniteProducts.comp {C D E : SSet.{u}} (F : C ⟶ D) (G : D ⟶ E)
    [PreservesFiniteProducts F] [PreservesFiniteProducts G] : PreservesFiniteProducts (F ≫ G) where
  isLimit_map {_ _ p q} h c hc := by
    have h' : 𝟙 _ ≫ (p ≫ F) ≫ G = q := by simpa using h
    have e : slice.map (𝟙 _) (F ≫ G) h =
        slice.map (𝟙 _) F (Category.id_comp _) ≫ slice.map (𝟙 _) G h' := by
      simp
    rw [e, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact isLimit_map h' (isLimit_map _ hc)

/-- A simplicial set with finite products has a terminal vertex, the empty product. -/
lemma HasFiniteProducts.exists_isTerminalVertex (C : SSet.{u}) [HasFiniteProducts C] :
    ∃ x, C.IsTerminalVertex x := by
  let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}
  have hK : ¬ K.Nonempty :=
    fun ⟨x⟩ ↦ x.elim
  obtain ⟨c, hc⟩ := HasFiniteProducts.exists_isLimit ((isInitialOfNotNonempty hK).to C)
  exact ⟨_, (slice.isLimit_iff_isTerminalVertex_π _ hK c).1 hc⟩

end SSet
