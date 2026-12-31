/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Monoidal

/-!
# Tensor units in a filtered 2-colimit

Consider a monoidal pseudofunctor on a filtered or empty category with monoidal stages
and strong monoidal transition functors. Each stage contributes the image of its tensor unit.
At a common later stage the two transition functors identify these images through
the unit there. The comparison is independent of the cospan and respects composition.
Thus one can use the unit from any fixed stage to compare with all the others.

* `TauCeti.CategoryTheory.FilteredTwoColimit.tensorUnitIso` compares the images of two units.
* `TauCeti.CategoryTheory.FilteredTwoColimit.ι_map_ε_comp_ιCompIso_hom_app` identifies the
  comparison along a transition with the unit map followed by the stage comparison.

## References

* The comparison uses the common refinement argument of
  `TauCeti.CategoryTheory.FilteredTwoColimit.exists_homMk₂` and the stage isomorphism
  `TauCeti.CategoryTheory.FilteredTwoColimit.isoMk`.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory IsFiltered
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {J : Type u} [Category.{v} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  [IsFilteredOrEmpty J]

/-- The canonical comparison between the images of the tensor units of two stages. -/
noncomputable def tensorUnitIso (i j : J) :
    (ι F i).obj (𝟙_ (F.obj (.mk i))) ≅ (ι F j).obj (𝟙_ (F.obj (.mk j))) :=
  isoMk (leftToMax i j) (rightToMax i j)
    ((εIso (F.map (leftToMax i j).toLoc).toFunctor).symm ≪≫
      εIso (F.map (rightToMax i j).toLoc).toFunctor)

variable {i j k : J}

-- The two legs of the cospan do not occur on the left, so this is not a simp lemma.
/-- Any common stage computes the same unit comparison. -/
theorem tensorUnitIso_hom_eq_homMk (a : i ⟶ k) (b : j ⟶ k) :
    (tensorUnitIso F i j).hom =
      homMk (X := (ι F i).obj (𝟙_ _)) (Y := (ι F j).obj (𝟙_ _)) a b
        (η (F.map a.toLoc).toFunctor ≫ ε (F.map b.toLoc).toFunctor) := by
  obtain ⟨l, c, d, ha, hb⟩ := IsFiltered.bowtie (leftToMax i j) a (rightToMax i j) b
  simp only [tensorUnitIso, isoMk_hom, Iso.trans_hom, Iso.symm_hom, εIso_inv, εIso_hom]
  exact homMk_eq_homMk_iff.mpr ⟨l, c, d, a ≫ d, b ≫ d, ha, hb, rfl, rfl, by
    rw [pushHom_η_comp_ε, pushHom_η_comp_ε]⟩

/-- The comparison at a single stage is the identity. -/
@[simp]
theorem tensorUnitIso_refl (i : J) : tensorUnitIso F i i = Iso.refl _ := by
  ext
  rw [tensorUnitIso_hom_eq_homMk F (𝟙 i) (𝟙 i), η_ε, Iso.refl_hom]
  exact homMk_id (X := (ι F i).obj (𝟙_ _)) (𝟙 i)

/-- The comparison between two stages factors through any third stage. -/
@[reassoc (attr := simp)]
theorem tensorUnitIso_hom_comp (i j k : J) :
    (tensorUnitIso F i j).hom ≫ (tensorUnitIso F j k).hom = (tensorUnitIso F i k).hom := by
  rw [tensorUnitIso_hom_eq_homMk F (firstToMax₃ i j k) (secondToMax₃ i j k),
    tensorUnitIso_hom_eq_homMk F (secondToMax₃ i j k) (thirdToMax₃ i j k),
    tensorUnitIso_hom_eq_homMk F (firstToMax₃ i j k) (thirdToMax₃ i j k)]
  rw [homMk_comp_homMk, Category.assoc, ε_η_assoc]

/-- Reversing the stages gives the inverse comparison. -/
@[simp]
theorem tensorUnitIso_inv (i j : J) :
    (tensorUnitIso F i j).inv = (tensorUnitIso F j i).hom := by
  rw [← cancel_epi (tensorUnitIso F i j).hom, Iso.hom_inv_id, tensorUnitIso_hom_comp,
    tensorUnitIso_refl, Iso.refl_hom]

/-- Along a transition, the comparison from the later unit to the earlier one
is the image of the transition's unit map followed by the stage comparison. -/
@[reassoc (attr := simp)]
theorem ι_map_ε_comp_ιCompIso_hom_app (a : i ⟶ j) :
    (ι F j).map (ε (F.map a.toLoc).toFunctor) ≫
      (ιCompIso (F := F) a).hom.app (𝟙_ _) = (tensorUnitIso F j i).hom := by
  rw [tensorUnitIso_hom_eq_homMk F (𝟙 j) a, ιCompIso_hom_app, ι_map_eq_homMk _ (𝟙 j)]
  rw [homMk_comp_homMk, compIso_inv, map_ε_comp_mapComp'_inv_app]

end TauCeti.CategoryTheory.FilteredTwoColimit
