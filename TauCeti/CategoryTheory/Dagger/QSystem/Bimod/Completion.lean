/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Splitting
public import TauCeti.CategoryTheory.Monoidal.Bimod.Biproduct

/-!
# Orthogonal sums and unitary splittings of dagger Frobenius bimodules

Dagger Frobenius bimodules between two monoid objects of a dagger monoidal category form a dagger
category. This category has unitary splittings when the ambient category does: a self-adjoint
idempotent endomorphism of a bimodule splits in the ambient category, and the actions restrict to
the splitting (`TauCeti.CategoryTheory.Dagger.QSystem.Bimod.Splitting`). If the ambient category is
preadditive and tensoring with the two monoid objects is additive, it has finite orthogonal sums
when the ambient category does, with componentwise actions. So under these hypotheses it is finitely
unitarily Cauchy complete when the ambient category is.

## Main declarations

* `Bimod.daggerFrobeniusBimod_ofBicone`: an orthogonal sum of dagger Frobenius bimodules is a
  dagger Frobenius bimodule.
* `TauCeti.DaggerFrobeniusBimod.isOrthogonalSum_ofBiconeι`: it is their orthogonal sum in the
  category of dagger Frobenius bimodules.
* `TauCeti.DaggerFrobeniusBimod.hasFiniteOrthogonalBiproducts`: this category has finite orthogonal
  sums. With `TauCeti.DaggerFrobeniusBimod.hasUnitarySplittings`, instance search finds
  `TauCeti.IsFinitelyUnitarilyCauchyComplete`.

## References

* Q. Chen, R. Hernández Palomares, C. Jones and D. Penneys, *Q-system completion for
  C*-2-categories*, arXiv:2105.12010, Section 3, for bimodules between Q-systems.
-/

public section

universe v u

open CategoryTheory MonoidalCategory Limits TauCeti
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {P R : Mon C}

namespace Bimod

variable [Preadditive C]

/-- If tensoring with `P` preserves a biproduct, the morphisms `P ⊗ π_j` are jointly monic. -/
private theorem eq_of_comp_whiskerLeft_π_eq {J : Type*} {X : J → C} {b : Bicone X}
    (hb : b.IsBilimit) (P : C) [(tensorLeft P).PreservesZeroMorphisms]
    [PreservesBiproduct X (tensorLeft P)] {Z : C} {f g : Z ⟶ P ⊗ b.pt}
    (h : ∀ j, f ≫ P ◁ b.π j = g ≫ P ◁ b.π j) : f = g :=
  -- The image of `b` under `tensorLeft P` has, by definition, the projections `P ◁ b.π j`.
  (isBilimitOfPreserves (tensorLeft P) hb).isLimit.hom_ext fun ⟨j⟩ => h j

/-- If tensoring with `R` preserves a biproduct, the morphisms `π_j ⊗ R` are jointly monic. -/
private theorem eq_of_comp_π_whiskerRight_eq {J : Type*} {X : J → C} {b : Bicone X}
    (hb : b.IsBilimit) (R : C) [(tensorRight R).PreservesZeroMorphisms]
    [PreservesBiproduct X (tensorRight R)] {Z : C} {f g : Z ⟶ b.pt ⊗ R}
    (h : ∀ j, f ≫ b.π j ▷ R = g ≫ b.π j ▷ R) : f = g :=
  -- The image of `b` under `tensorRight R` has, by definition, the projections `b.π j ▷ R`.
  (isBilimitOfPreserves (tensorRight R) hb).isLimit.hom_ext fun ⟨j⟩ => h j

variable [DaggerCategory C]

/-- An orthogonal sum of dagger Frobenius bimodules, with the componentwise actions of
`Bimod.ofBicone`, is a dagger Frobenius bimodule, if tensoring with `P` and with `R` preserves
daggers and this biproduct. -/
theorem daggerFrobeniusBimod_ofBicone {J : Type*} [Fintype J] (M : J → Bimod P R)
    [∀ j, DaggerFrobeniusBimod (M j)] [(tensorLeft P.X).PreservesDagger]
    [(tensorRight R.X).PreservesDagger] [(tensorLeft P.X).PreservesZeroMorphisms]
    [(tensorRight R.X).PreservesZeroMorphisms]
    [PreservesBiproduct (fun j => (M j).X) (tensorLeft P.X)]
    [PreservesBiproduct (fun j => (M j).X) (tensorRight R.X)]
    {b : Bicone fun j => (M j).X} (hb : b.IsBilimit)
    (ho : b.IsOrthogonal) : DaggerFrobeniusBimod (ofBicone M hb) where
  -- Both sides are compared after the projections `P ⊗ π_j` and `π_j ⊗ R`, which are jointly monic.
  -- There `λ†` becomes `λ_j†`, the adjoint of the equivariance of the inclusion `ι_j`.
  actLeft_comp_dagger_actLeft := by
    refine eq_of_comp_whiskerLeft_π_eq hb P.X fun j => ?_
    have hπ : dagger (P.X ◁ b.ι j) = P.X ◁ b.π j := by
      rw [← ho.dagger_ι]
      exact ((tensorLeft P.X).map_dagger (b.ι j)).symm
    have h₁ := (ofBiconeπ M hb j).left_act_hom
    have h₂ := congrArg dagger (ofBiconeι M hb j).left_act_hom
    simp only [dagger_comp, ofBiconeι_hom, ofBiconeπ_hom, ho.dagger_ι] at h₁ h₂
    rw [hπ] at h₂
    simp only [Category.assoc]
    rw [← h₂, reassoc_of% h₁, DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft,
      ← MonoidalCategory.whiskerLeft_comp, h₁, whisker_exchange_assoc,
      MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]
  actRight_comp_dagger_actRight := by
    refine eq_of_comp_π_whiskerRight_eq hb R.X fun j => ?_
    have hπ : dagger (b.ι j ▷ R.X) = b.π j ▷ R.X := by
      rw [← ho.dagger_ι]
      exact ((tensorRight R.X).map_dagger (b.ι j)).symm
    have h₁ := (ofBiconeπ M hb j).right_act_hom
    have h₂ := congrArg dagger (ofBiconeι M hb j).right_act_hom
    simp only [dagger_comp, ofBiconeι_hom, ofBiconeπ_hom, ho.dagger_ι] at h₁ h₂
    rw [hπ] at h₂
    simp only [Category.assoc]
    rw [← h₂, reassoc_of% h₁, DaggerFrobeniusBimod.actRight_comp_dagger_actRight,
      ← comp_whiskerRight, h₁, ← whisker_exchange_assoc, comp_whiskerRight,
      associator_inv_naturality_left_assoc]

end Bimod

namespace TauCeti.DaggerFrobeniusBimod

variable [DaggerCategory C] [DaggerMonoidalCategory C] [Preadditive C] [(tensorLeft P.X).Additive]
  [(tensorRight R.X).Additive]

/-- **The componentwise bimodule is an orthogonal sum.** Let `M j` be a finite family of dagger
Frobenius bimodules and `b` an orthogonal biproduct of the underlying objects. The inclusions of `b`
exhibit the bimodule `Bimod.ofBicone` as an orthogonal sum of the `M j`. -/
theorem isOrthogonalSum_ofBiconeι {J : Type*} [Fintype J] (M : J → Bimod P R)
    [∀ j, DaggerFrobeniusBimod (M j)] {b : Bicone fun j => (M j).X} (hb : b.IsBilimit)
    (ho : b.IsOrthogonal) :
    IsOrthogonalSum (C := ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R)))
      (X := ⟨_, Bimod.daggerFrobeniusBimod_ofBicone M hb ho⟩) (s := fun j => ⟨M j, inferInstance⟩)
      fun j => ObjectProperty.homMk (Bimod.ofBiconeι M hb j) :=
  have hs := ho.isOrthogonalSum hb
  { comp_dagger_self i := by
      ext
      simpa using hs.comp_dagger_self i
    comp_dagger_of_ne h := by
      ext
      simpa using hs.comp_dagger_of_ne h
    sum_dagger_comp := by
      ext
      rw [← ObjectProperty.ι_map, Functor.map_sum, Bimod.sum_hom]
      simpa using hs.sum_dagger_comp }

/-- Dagger Frobenius bimodules have finite orthogonal sums when the ambient category does and
tensoring with the two monoid objects is additive. -/
instance hasFiniteOrthogonalBiproducts [HasFiniteOrthogonalBiproducts C] :
    HasFiniteOrthogonalBiproducts
      (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) where
  out n F :=
    have (i : Fin n) : DaggerFrobeniusBimod (F i).obj := (F i).property
    have hv := isOrthogonalSum_ofBiconeι (fun i => (F i).obj)
      (HasOrthogonalBiproduct.limitBicone fun i => (F i).obj.X).isBilimit
      (HasOrthogonalBiproduct.isOrthogonal_limitBicone fun i => (F i).obj.X)
    ⟨⟨⟨hv.bicone, hv.isBilimitBicone⟩, hv.isOrthogonal_bicone⟩⟩

end TauCeti.DaggerFrobeniusBimod
