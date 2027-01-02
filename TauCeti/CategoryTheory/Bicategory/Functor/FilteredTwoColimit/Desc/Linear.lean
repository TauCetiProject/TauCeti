/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Map

/-!
# Additive and linear functors on a filtered 2-colimit

For a filtered diagram of preadditive categories and additive functors, the functor that a
pseudo-cocone induces on the 2-colimit is additive exactly when the functors of the pseudo-cocone
are. The same holds for linear functors. So a strong transformation with additive, respectively
linear, components induces an additive, respectively linear, functor of the 2-colimits.

## Main results

* `TauCeti.CategoryTheory.FilteredTwoColimit.additive_desc_iff`,
  `TauCeti.CategoryTheory.FilteredTwoColimit.linear_desc_iff`: the criteria for the induced functor.
* `CategoryTheory.Pseudofunctor.StrongTrans.additive_map`,
  `CategoryTheory.Pseudofunctor.StrongTrans.linear_map`: the functor that a strong transformation
  induces.
-/

public section

universe w' w v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

variable {J : Type u} [Category.{v} J] [IsFilteredOrEmpty J]
  {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} [∀ j : J, Preadditive (F.obj (.mk j))]
  [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Additive]

section Desc

variable {D : Type w} [Category.{w'} D] [Preadditive D] (c : Cocone F D)

/-- The functor induced by a pseudo-cocone of additive functors is additive. -/
instance additive_desc [∀ j, (c.app j).Additive] : (desc c).Additive where
  map_add {X Y f g} := by
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
    rw [← homMk_add]
    simp only [desc_map_homMk, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The functor induced by a pseudo-cocone is additive exactly when the functors on the stages
are. -/
theorem additive_desc_iff : (desc c).Additive ↔ ∀ j, (c.app j).Additive :=
  ⟨fun _ j ↦ Functor.additive_of_iso (ιCompDescIso c j), fun _ ↦ inferInstance⟩

variable (R : Type*) [Semiring R] [∀ j : J, Linear R (F.obj (.mk j))]
  [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Linear R] [Linear R D]

/-- The functor induced by a pseudo-cocone of linear functors is linear. -/
instance linear_desc [∀ j, (c.app j).Linear R] : (desc c).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [← homMk_smul]
    simp only [desc_map_homMk, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

/-- The functor induced by a pseudo-cocone is linear exactly when the functors on the stages
are. -/
theorem linear_desc_iff : (desc c).Linear R ↔ ∀ j, (c.app j).Linear R :=
  ⟨fun _ j ↦ Functor.linear_of_iso R (ιCompDescIso c j), fun _ ↦ inferInstance⟩

end Desc

section Map

variable {G : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}} [∀ j : J, Preadditive (G.obj (.mk j))]
  [∀ {i j : J} (a : i ⟶ j), (G.map a.toLoc).toFunctor.Additive] (σ : StrongTrans F G)

/-- The functor induced by a strong transformation with additive components is additive. -/
instance _root_.CategoryTheory.Pseudofunctor.StrongTrans.additive_map
    [∀ j : J, (σ.app (.mk j)).toFunctor.Additive] : (FilteredTwoColimit.map σ).Additive :=
  (additive_desc_iff (mapCocone σ)).2 fun j ↦
    inferInstanceAs ((σ.app (.mk j)).toFunctor ⋙ ι G j).Additive

/-- The functor induced by a strong transformation with linear components is linear. -/
instance _root_.CategoryTheory.Pseudofunctor.StrongTrans.linear_map (R : Type*) [Semiring R]
    [∀ j : J, Linear R (F.obj (.mk j))]
    [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Linear R]
    [∀ j : J, Linear R (G.obj (.mk j))]
    [∀ {i j : J} (a : i ⟶ j), (G.map a.toLoc).toFunctor.Linear R]
    [∀ j : J, (σ.app (.mk j)).toFunctor.Linear R] : (FilteredTwoColimit.map σ).Linear R :=
  (linear_desc_iff (mapCocone σ) R).2 fun j ↦
    inferInstanceAs (((σ.app (.mk j)).toFunctor ⋙ ι G j).Linear R)

end Map

end TauCeti.CategoryTheory.FilteredTwoColimit
