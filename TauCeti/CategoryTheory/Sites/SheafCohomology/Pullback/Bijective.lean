/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Map
import TauCeti.Algebra.Homology.Ext.Map.Adjunction

/-!
# Bijectivity of the pullback of sheaf cohomology

Let `pb` be an exact additive functor between the categories of abelian sheaves on two sites, with
an exact right adjoint, and let `c : ℤ ≅ pb ℤ` identify the constant sheaves. If the unit
`G ⟶ pb_* (pb G)` is an isomorphism, then the pullback `Hⁿ(G) → Hⁿ(pb G)` is bijective in every
degree (`CategoryTheory.Sheaf.H.pullback_bijective_of_isIso_unit_app`). This holds for every
sheaf `G` if `pb` is an equivalence of categories (`CategoryTheory.Sheaf.H.pullback_bijective`), and
then the map of covers `CategoryTheory.Sheaf.H.coverMap` along `pb` is bijective too
(`CategoryTheory.Sheaf.H.coverMap_bijective`).
-/

public section

open CategoryTheory Abelian Limits AddCommGrpCat

universe w w₁ w₂

namespace CategoryTheory.Sheaf.H

section Map

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})]

/-- An isomorphism of abelian sheaves induces a bijection on cohomology in every degree. -/
theorem map_bijective_of_isIso {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G) [IsIso φ] (n : ℕ) :
    Function.Bijective (H.map φ n) :=
  Function.bijective_iff_has_inverse.2
    ⟨H.map (inv φ) n, fun x ↦ by rw [← H.map_comp_apply, IsIso.hom_inv_id, H.map_id_apply],
      fun x ↦ by rw [← H.map_comp_apply, IsIso.inv_hom_id, H.map_id_apply]⟩

end Map

section Pullback

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]
  (pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ)))) [IsIso c]

/-- If `pb` has an exact right adjoint and the unit of the adjunction is an isomorphism at the
sheaf `G`, then the pullback `Hⁿ(G) → Hⁿ(pb G)` is bijective. -/
theorem pullback_bijective_of_isIso_unit_app
    {pf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} [PreservesFiniteColimits pf]
    (adj : pb ⊣ pf) (G : Sheaf J AddCommGrpCat.{w}) [IsIso (adj.unit.app G)] (n : ℕ) :
    Function.Bijective (pullback pb c G n) := by
  have hc : Function.Bijective ((Ext.mk₀ c).precomp (pb.obj G) (zero_add n)) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨(Ext.mk₀ (inv c)).precomp (pb.obj G) (zero_add n), fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp
  have h : pullback pb c G n =
      ((Ext.mk₀ c).precomp (pb.obj G) (zero_add n)).comp (pb.mapExtAddHom _ G n) := by
    ext x
    simp [pullback_apply]
  rw [h]
  exact hc.comp (adj.mapExt_bijective_of_isIso_unit_app _ G n)

/-- The pullback of sheaf cohomology along an equivalence of categories of abelian sheaves is
bijective in every degree. -/
theorem pullback_bijective [pb.IsEquivalence] (G : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (pullback pb c G n) :=
  pullback_bijective_of_isIso_unit_app pb c pb.asEquivalence.toAdjunction G n

end Pullback

section CoverMap

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  {C' : Type*} [Category* C'] {J' : GrothendieckTopology C'}
  {D' : Type*} [Category* D'] {K' : GrothendieckTopology D'}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasSheafify J' AddCommGrpCat.{w}] [HasSheafify K' AddCommGrpCat.{w}]
  [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K' AddCommGrpCat.{w})]
  (P : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w})
  (ε : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (P' : Sheaf J' AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w})
  (ε' : (constantSheaf K' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    P'.obj ((constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (G : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf J' AddCommGrpCat.{w})
  (εG : (constantSheaf J' AddCommGrpCat.{w}).obj (of (ULift ℤ)) ≅
    G.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))
  (Hf : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf K' AddCommGrpCat.{w}) [Hf.Additive]
  [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf] (e : P ⋙ Hf ≅ G ⋙ P')

/-- The map of covers `Hⁿ(Y, P F) → Hⁿ(Y', P' (G F))` along an equivalence `Hf` of categories of
abelian sheaves is bijective in every degree. -/
theorem coverMap_bijective [Hf.IsEquivalence] (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Function.Bijective (coverMap P ε P' ε' G εG Hf e F n) := by
  have h : coverMap P ε P' ε' G εG Hf e F n = (H.map (e.hom.app F) n).comp
      (pullback Hf (ε'.hom ≫ P'.map εG.hom ≫ e.inv.app _ ≫ Hf.map ε.inv) (P.obj F) n) := by
    ext x
    rw [coverMap_apply, AddMonoidHom.comp_apply]
  rw [h]
  exact (map_bijective_of_isIso _ n).comp (pullback_bijective Hf _ (P.obj F) n)

end CoverMap

end CategoryTheory.Sheaf.H
