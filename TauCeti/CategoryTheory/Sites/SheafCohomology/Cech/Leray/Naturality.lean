/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Pullback

/-!
# Naturality of Leray's comparison

The identity-site instance of the pullback comparison gives naturality in the coefficient sheaf.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] {ι : Type v} (U : ι → C) {T : C} (hT : IsTerminal T)
  (hU : J.CoversTop U)

/-- Leray's comparison is natural in morphisms of sheaves satisfying the Leray condition. -/
@[reassoc]
theorem homologyMap_comp_homologyCechComplexIsoH_hom
    {F G : Sheaf J AddCommGrpCat.{v}} (hF : IsLerayCovering U F) (hG : IsLerayCovering U G)
    (f : F ⟶ G) (n : ℕ) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.hom) n ≫
        (homologyCechComplexIsoH U hT hU G hG n).hom =
      (homologyCechComplexIsoH U hT hU F hF n).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) := by
  -- Specialize the pullback comparison to the identity of the site.
  let e := Functor.sheafPullbackId' (Iso.refl (𝟭 C)) AddCommGrpCat.{v} J
  let : PreservesFiniteLimits ((𝟭 C).sheafPullback AddCommGrpCat.{v} J J) :=
    preservesFiniteLimits_of_natIso e.symm
  let hp : ∀ (m : ℕ) (a : Fin (m + 1) → ι),
      IsIso (piComparison (𝟭 C) fun j ↦ U (a j)) := fun _ _ ↦ inferInstance
  let φ := e.hom.app F ≫ f
  have hα : Functor.adjointPresheafMap AddCommGrpCat (𝟭 C) φ = f.hom :=
    Functor.adjointPresheafMap_sheafPullbackId'_hom_app_comp AddCommGrpCat f
  have hC : cechPullbackMap U (𝟭 C) hp φ = (cechComplexFunctor U).map f.hom := by
    rw [cechPullbackMap_id, hα]
  have hconst : ((𝟭 C).sheafPullbackConstantSheafIso AddCommGrpCat.{v} J J
      (AddCommGrpCat.of (ULift ℤ))).inv ≫ e.hom.app _ = 𝟙 _ := by
    have he := Functor.sheafPullbackId'_hom_app_constantSheaf (Iso.refl (𝟭 C))
      AddCommGrpCat.{v} J (AddCommGrpCat.of (ULift ℤ))
    -- The identity functor on sheaves acts by the identity on objects.
    change e.hom.app ((constantSheaf J AddCommGrpCat.{v}).obj _) = _ at he
    rw [he, ← Functor.sheafPullbackConstantSheafIso_hom, Iso.inv_hom_id]
  have hH : AddCommGrpCat.ofHom ((_root_.CategoryTheory.Sheaf.H.map φ n).comp
      (_root_.CategoryTheory.Sheaf.H.pullback ((𝟭 C).sheafPullback AddCommGrpCat.{v} J J)
        ((𝟭 C).sheafPullbackConstantSheafIso AddCommGrpCat.{v} J J
          (AddCommGrpCat.of (ULift ℤ))).inv F n)) =
      AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map f n) := by
    ext x
    simp only [AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply, φ,
      _root_.CategoryTheory.Sheaf.H.map_comp_apply]
    rw [_root_.CategoryTheory.Sheaf.H.map_app_pullback _ _ e.hom, hconst,
      _root_.CategoryTheory.Sheaf.H.pullback_id_apply]
  have h := homologyMap_cechPullbackMap_comp_homologyCechComplexIsoH_hom U hT hU
    (𝟭 C) hp hT n hF hG φ
  rw [hC, hH] at h
  exact h

end TauCeti.CategoryTheory
