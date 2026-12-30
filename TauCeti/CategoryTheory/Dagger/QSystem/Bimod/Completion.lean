/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Completion
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Splitting
public import TauCeti.CategoryTheory.Monoidal.Bimod.Biproduct

/-!
# Orthogonal sums and unitary splittings of dagger Frobenius bimodules

Dagger Frobenius bimodules between two monoid objects of a dagger monoidal category form a dagger
category. This category has unitary splittings when the ambient category does: a self-adjoint
idempotent endomorphism of a bimodule splits in the ambient category, and the actions restrict to
the splitting. It has finite orthogonal sums when the ambient category does, with componentwise
actions. So it is finitely unitarily Cauchy complete when the ambient category is.

## Main declarations

* `Bimod.daggerFrobeniusBimod_ofBicone`: an orthogonal sum of dagger Frobenius bimodules is a
  dagger Frobenius bimodule.
* `TauCeti.DaggerFrobeniusBimod.hasUnitarySplittings`,
  `TauCeti.DaggerFrobeniusBimod.hasFiniteOrthogonalBiproducts`: the two completeness properties,
  from which `TauCeti.IsFinitelyUnitarilyCauchyComplete` follows by instance search.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for bimodules between Q-systems.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits TauCeti
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {P R : Mon C}

namespace Bimod

variable [Preadditive C] [DaggerPreadditive C] [(tensorLeft P.X).Additive]
  [(tensorRight R.X).Additive]

/-- An orthogonal sum of dagger Frobenius bimodules, with the componentwise actions of
`Bimod.ofBicone`, is a dagger Frobenius bimodule. -/
theorem daggerFrobeniusBimod_ofBicone {J : Type*} [Fintype J] (M : J → Bimod P R)
    [∀ j, DaggerFrobeniusBimod (M j)] {b : Bicone fun j => (M j).X} (hb : b.IsBilimit)
    (ho : b.IsOrthogonal) : DaggerFrobeniusBimod (ofBicone M hb) where
  actLeft_comp_dagger_actLeft := by
    have hs {X Y : C} (f : J → (X ⟶ Y)) :
        P.X ◁ ∑ i, f i = ∑ i, P.X ◁ f i := (tensorLeft P.X).map_sum f _
    have h (j : J) : (∑ k, P.X ◁ b.π k ≫ (M k).actLeft ≫ b.ι k) ≫ b.π j =
        P.X ◁ b.π j ≫ (M j).actLeft := by
      simpa only [ofBiconeπ_hom, ofBicone_actLeft] using (ofBiconeπ M hb j).left_act_hom
    dsimp only [ofBicone_X, ofBicone_actLeft]
    simp only [dagger_sum, dagger_comp, DaggerMonoidalCategory.dagger_whiskerLeft, ho.dagger_ι,
      ho.dagger_π, Preadditive.comp_sum, Category.assoc, reassoc_of% h, hs,
      DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [whisker_exchange_assoc, associator_naturality_right_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
  actRight_comp_dagger_actRight := by
    have hs {X Y : C} (f : J → (X ⟶ Y)) :
        (∑ i, f i) ▷ R.X = ∑ i, f i ▷ R.X := (tensorRight R.X).map_sum f _
    have h (j : J) : (∑ k, b.π k ▷ R.X ≫ (M k).actRight ≫ b.ι k) ≫ b.π j =
        b.π j ▷ R.X ≫ (M j).actRight := by
      simpa only [ofBiconeπ_hom, ofBicone_actRight] using (ofBiconeπ M hb j).right_act_hom
    dsimp only [ofBicone_X, ofBicone_actRight]
    simp only [dagger_sum, dagger_comp, DaggerMonoidalCategory.dagger_whiskerRight, ho.dagger_ι,
      ho.dagger_π, Preadditive.comp_sum, Category.assoc, reassoc_of% h, hs,
      DaggerFrobeniusBimod.actRight_comp_dagger_actRight_assoc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight]

end Bimod

namespace TauCeti.DaggerFrobeniusBimod

/-- Dagger Frobenius bimodules have unitary splittings when the ambient category does. -/
instance hasUnitarySplittings [HasUnitarySplittings C] : HasUnitarySplittings
    (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) where
  exists_isometry X p hp hpp := by
    have := X.property
    obtain ⟨W, v, hv, he⟩ := HasUnitarySplittings.exists_isometry X.obj.X p.hom.hom
      (congrArg (fun f => f.hom.hom) hp) (congrArg (fun f => f.hom.hom) hpp)
    refine ⟨⟨_, Bimod.daggerFrobeniusBimod_ofSplitting X.obj p.hom v hv he⟩,
      ObjectProperty.homMk (Bimod.ofSplittingι hv he), ?_, ?_⟩
    · ext
      simpa using hv
    · ext
      simpa using he

/-- Dagger Frobenius bimodules have finite orthogonal sums when the ambient category does. -/
instance hasFiniteOrthogonalBiproducts [Preadditive C] [DaggerPreadditive C]
    [(tensorLeft P.X).Additive] [(tensorRight R.X).Additive] [HasFiniteOrthogonalBiproducts C] :
    HasFiniteOrthogonalBiproducts
      (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) where
  out n F := by
    have hF (i : Fin n) : DaggerFrobeniusBimod (F i).obj := (F i).property
    have hb := (HasOrthogonalBiproduct.limitBicone fun i => (F i).obj.X).isBilimit
    have ho := HasOrthogonalBiproduct.isOrthogonal_limitBicone fun i => (F i).obj.X
    have hs := ho.isOrthogonalSum hb
    let v (i : Fin n) : F i ⟶ ⟨_, Bimod.daggerFrobeniusBimod_ofBicone (fun i => (F i).obj) hb ho⟩ :=
      ObjectProperty.homMk (Bimod.ofBiconeι (fun i => (F i).obj) hb i)
    have hv : IsOrthogonalSum v :=
      { comp_dagger_self i := by
          ext
          simpa [v] using hs.comp_dagger_self i
        comp_dagger_of_ne h := by
          ext
          simpa [v] using hs.comp_dagger_of_ne h
        sum_dagger_comp := by
          ext
          rw [← ObjectProperty.ι_map, Functor.map_sum, Bimod.sum_hom]
          simpa [v] using hs.sum_dagger_comp }
    exact ⟨⟨⟨hv.bicone, hv.isBilimitBicone⟩, hv.isOrthogonal_bicone⟩⟩

end TauCeti.DaggerFrobeniusBimod
