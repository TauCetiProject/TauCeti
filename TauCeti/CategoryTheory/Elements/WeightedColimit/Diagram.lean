/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Elements.WeightedColimit.BaseChange

/-!
# Diagrams of weighted colimits over varying categories

Given categories `C i` indexed by a category `I`, base functors `T a : C i ⥤ C j` for the
arrows `a : i ⟶ j`, and weights and coefficient presheaves on each `C i` with transition maps
over these base functors, the stagewise weighted colimits form a diagram `I ⥤ A`. Each arrow
of the diagram is the weighted-colimit base-change map
`CategoryTheory.Functor.Elements.mapWeightedColimit` from
`TauCeti.CategoryTheory.Elements.WeightedColimit.BaseChange`, induced by the base functor,
the weight map and the presheaf map on that arrow.

The base functors are related to identities and composites only through given comparison
natural transformations `T (𝟙 i) ⟶ 𝟭 (C i)` and `T (a ≫ b) ⟶ T a ⋙ T b`. These are not
required to be invertible or to satisfy any coherence laws among themselves: the only
hypotheses are that the weight and presheaf transitions respect identities and composition
through them. The functor laws of the diagram then follow from
`mapWeightedColimit_id`, `mapWeightedColimit_comp` and `mapWeightedColimit_congr_base`.

The diagram assembles the transition maps used in the section comparison of
[Stacks Project, Lemma 7.18.4](https://stacks.math.columbia.edu/tag/09YN).
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Functor.Elements

universe w

variable {I A : Type*} [Category* I] [Category* A]
variable {C : I → Type*} [∀ i, Category (C i)]
variable (T : ∀ ⦃i j : I⦄, (i ⟶ j) → C i ⥤ C j)
variable (idHom : ∀ i, T (𝟙 i) ⟶ 𝟭 (C i))
variable (compHom : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k), T (a ≫ b) ⟶ T a ⋙ T b)
variable (W : ∀ i, C i ⥤ Type w) (P : ∀ i, (C i)ᵒᵖ ⥤ A)
variable (weightMap : ∀ ⦃i j : I⦄ (a : i ⟶ j), W i ⟶ T a ⋙ W j)
variable (presheafMap : ∀ ⦃i j : I⦄ (a : i ⟶ j), P i ⟶ (T a).op ⋙ P j)
variable [∀ i, HasColimit ((Functor.Elements.π (W i)).op ⋙ P i)]

variable
    (weightId : ∀ i, weightMap (𝟙 i) ≫ whiskerRight (idHom i) (W i) = 𝟙 (W i))
    (presheafId : ∀ i, presheafMap (𝟙 i) = whiskerRight (NatTrans.op (idHom i)) (P i))
    (weightComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k),
      weightMap (a ≫ b) ≫ whiskerRight (compHom a b) (W k) =
        weightMap a ≫ whiskerLeft (T a) (weightMap b))
    (presheafComp : ∀ ⦃i j k : I⦄ (a : i ⟶ j) (b : j ⟶ k),
      presheafMap (a ≫ b) =
        (presheafMap a ≫ whiskerLeft (T a).op (presheafMap b)) ≫
          whiskerRight (NatTrans.op (compHom a b)) (P k))

/-- The diagram of stagewise weighted colimits. Its value at `i` is the colimit of `P i`
weighted by `W i`, and its map on `a : i ⟶ j` is the weighted-colimit base-change map
`mapWeightedColimit (T a) (weightMap a) (presheafMap a)`. The hypotheses say that the weight
and presheaf transitions respect identities and composition through the comparisons `idHom`
and `compHom`. -/
@[expose, simps obj map]
def weightedColimitDiagram :
    I ⥤ A where
  obj i := colimit ((Functor.Elements.π (W i)).op ⋙ P i)
  map a := mapWeightedColimit (T a) (weightMap a) (presheafMap a)
  map_id i := by
    rw [presheafId]
    have h := mapWeightedColimit_congr_base (idHom i) (weightMap (𝟙 i)) (𝟙 (P i))
    rw [Category.id_comp, weightId, mapWeightedColimit_id] at h
    exact h
  map_comp a b := by
    rw [mapWeightedColimit_comp, presheafComp]
    have h := mapWeightedColimit_congr_base (compHom a b) (weightMap (a ≫ b))
      (presheafMap a ≫ whiskerLeft (T a).op (presheafMap b))
    rw [weightComp] at h
    exact h

end TauCeti
