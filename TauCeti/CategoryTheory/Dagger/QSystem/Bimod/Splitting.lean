/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Monoidal.Bimod.Splitting

/-!
# Splitting dagger Frobenius bimodules by isometries

Let `B` be a dagger Frobenius bimodule over monoid objects of a dagger monoidal category, and let
`v : W ⟶ B` be an isometry, `v†v = 1`, whose range projection `vv†` is a bimodule endomorphism of
`B`. Then the bimodule structure on `W` with actions `v†(λ)(1 ⊗ v)` and `v†(ρ)(v ⊗ 1)`
(`Bimod.ofSplitting`) is again a dagger Frobenius bimodule. So the category of dagger Frobenius
bimodules has unitary splittings when the ambient category does.

## Main declarations

* `Bimod.daggerFrobeniusBimod_ofSplitting`: splitting a dagger Frobenius bimodule by an isometry
  gives a dagger Frobenius bimodule.
* `TauCeti.DaggerFrobeniusBimod.hasUnitarySplittings`: dagger Frobenius bimodules have unitary
  splittings when the ambient category does.
-/

public section

universe v u

open CategoryTheory MonoidalCategory

namespace Bimod

open TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
variable {P R : Mon C}

variable [DaggerMonoidalCategory C] (B : Bimod P R) [DaggerFrobeniusBimod B] (e : B ⟶ B) {W : C}
  (v : W ⟶ B.X) (hv : v ≫ dagger v = 𝟙 W) (he : dagger v ≫ v = e.hom)

include hv he in
/-- Splitting a dagger Frobenius bimodule `B` along an isometry `v : W ⟶ B` whose range projection
`v v†` is a bimodule endomorphism `e` of `B` gives a dagger Frobenius bimodule structure on `W`. -/
theorem daggerFrobeniusBimod_ofSplitting :
    DaggerFrobeniusBimod (B.ofSplitting e (dagger v) v hv he) := by
  have hve : v ≫ e.hom = v := by rw [← he, reassoc_of% hv]
  constructor
  · dsimp only [ofSplitting_X, ofSplitting_actLeft]
    simp only [dagger_comp, dagger_dagger, DaggerMonoidalCategory.dagger_whiskerLeft,
      Category.assoc]
    rw [reassoc_of% he, Hom.left_act_hom_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hve,
      DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
  · dsimp only [ofSplitting_X, ofSplitting_actRight]
    simp only [dagger_comp, dagger_dagger, DaggerMonoidalCategory.dagger_whiskerRight,
      Category.assoc]
    rw [reassoc_of% he, Hom.right_act_hom_assoc, ← comp_whiskerRight_assoc, hve,
      DaggerFrobeniusBimod.actRight_comp_dagger_actRight_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight]

end Bimod

namespace TauCeti.DaggerFrobeniusBimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {P R : Mon C}

/-- Dagger Frobenius bimodules have unitary splittings when the ambient category does. -/
instance hasUnitarySplittings [HasUnitarySplittings C] : HasUnitarySplittings
    (ObjectProperty.FullSubcategory (DaggerFrobeniusBimod (P := P) (Q := R))) where
  exists_isometry X p hp hpp := by
    have := X.property
    obtain ⟨W, v, hv, he⟩ := HasUnitarySplittings.exists_isometry X.obj.X p.hom.hom
      (by simpa using congrArg (fun f => f.hom.hom) hp)
      (by simpa using congrArg (fun f => f.hom.hom) hpp)
    refine ⟨⟨_, Bimod.daggerFrobeniusBimod_ofSplitting X.obj p.hom v hv he⟩,
      ObjectProperty.homMk (Bimod.ofSplittingι hv he), ?_, ?_⟩
    · ext
      simpa using hv
    · ext
      simpa using he

end TauCeti.DaggerFrobeniusBimod
