/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Biproduct
public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Monoidal.Bimod.Biproduct
import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Orthogonal sums of dagger Frobenius bimodules

Dagger Frobenius bimodules between two monoid objects of a dagger monoidal category form a dagger
category. If the ambient category is preadditive and tensoring with the two monoid objects is
additive, this category has finite orthogonal sums when the ambient category does, with
componentwise actions.

## Main declarations

* `Bimod.daggerFrobeniusBimod_ofBicone`: an orthogonal sum of dagger Frobenius bimodules is a
  dagger Frobenius bimodule.
* `TauCeti.DaggerFrobeniusBimod.isOrthogonalSum_ofBiconeι`: it is their orthogonal sum in the
  category of dagger Frobenius bimodules.
* `TauCeti.DaggerFrobeniusBimod.hasFiniteOrthogonalBiproducts`: this category has finite orthogonal
  sums.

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

variable [Preadditive C] [DaggerCategory C]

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
    (ho : b.IsOrthogonal) : DaggerFrobeniusBimod (ofBicone M hb) :=
  have := preservesProduct_of_preservesBiproduct (tensorLeft P.X) (f := fun j => (M j).X)
  have := preservesProduct_of_preservesBiproduct (tensorRight R.X) (f := fun j => (M j).X)
  daggerFrobeniusBimod_of_jointlyMono (ofBiconeπ M hb) (ofBiconeι M hb)
    (fun j => by rw [ofBiconeι_hom, ofBiconeπ_hom, ← ho.dagger_ι, dagger_dagger])
    -- The legs of the limit cone of `b` are, by definition, its projections.
    (fun h => hb.isLimit.hom_ext_whiskerLeft fun ⟨j⟩ => by
      have hj := h j
      rw [ofBiconeπ_hom] at hj
      exact hj)
    fun h => hb.isLimit.hom_ext_whiskerRight fun ⟨j⟩ => by
      have hj := h j
      rw [ofBiconeπ_hom] at hj
      exact hj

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
