/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

/-!
# The tautological line of a projective bundle

The dual of the universal quotient is a monomorphism from the inverse tautological
line into the pullback of the dual bundle. The map stays monic after every pullback.
For the projective bundle of a dual, the bidual is identified with the original bundle.
The classifying-map formula identifying its pullback with the dual of the chosen quotient
is in `ProjectiveBundle/Classifying.lean`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle

open _root_.AlgebraicGeometry
open FiniteLocallyFreeSheaf

universe u

variable {S : Scheme.{u}} (F : FiniteLocallyFreeSheaf S)

local notation "P" => projectiveBundle S F.obj
local notation "π" => projection S F.obj
local notation "𝒯" => twistingSheaf S F.obj 1
local notation "G" => Scheme.Modules.pullback π

/-- The dual of the universal quotient, expressed as a map into the pullback of the dual bundle. -/
def tautologicalLineInclusion : (𝒯).dual.obj ⟶ (G).obj (dual F).obj :=
  eqToHom (C := (P).Modules) (𝒯).dual_obj ≫
    (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) ≫
    (pullbackInternalDualIso π F).inv ≫ eqToHom (congrArg (G).obj (dual_obj F).symm)

/-- The inclusion dualizes the universal quotient and uses the inverse dual-pullback comparison. -/
theorem tautologicalLineInclusion_def :
    tautologicalLineInclusion F =
      eqToHom (C := (P).Modules) (𝒯).dual_obj ≫
        (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) ≫
        (pullbackInternalDualIso π F).inv ≫ eqToHom (congrArg (G).obj (dual_obj F).symm) :=
  (rfl)

/-- The internal dual comparison sends the inclusion to precomposition by the universal
quotient. -/
@[reassoc]
theorem tautologicalLineInclusion_comp_pullbackInternalDualIso_hom :
    tautologicalLineInclusion F ≫ eqToHom (congrArg (G).obj (dual_obj F)) ≫
      (pullbackInternalDualIso π F).hom =
      eqToHom (C := (P).Modules) (𝒯).dual_obj ≫
        (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) := by
  rw [tautologicalLineInclusion_def]
  let s : (𝒯).dual.obj ≅ (ihom (𝒯).obj).obj (𝟙_ (P).Modules) := eqToIso (𝒯).dual_obj
  let a := (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules)
  let b := pullbackInternalDualIso π F
  let h := congrArg (G).obj (dual_obj F)
  -- `Category.assoc` cannot match through the semireducible `Scheme.Modules` in `dual_obj`.
  change (s.hom ≫ a ≫ b.inv ≫ eqToHom h.symm) ≫ eqToHom h ≫ b.hom = s.hom ≫ a
  simp only [Category.assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- The tautological line inclusion is monic after arbitrary pullback. -/
theorem mono_pullback_map_tautologicalLineInclusion {T : Scheme.{u}} (g : T ⟶ P) :
    Mono ((Scheme.Modules.pullback g).map (tautologicalLineInclusion F)) := by
  let a := universalQuotient S F.obj
  let Gg := Scheme.Modules.pullback g
  have : Epi (Gg.map a) := Gg.map_epi a
  have hpre := Gg.mono_map_pre_app a (𝟙_ (P).Modules)
  rw [tautologicalLineInclusion_def]
  let s : (𝒯).dual.obj ≅ (ihom (𝒯).obj).obj (𝟙_ (P).Modules) := eqToIso (𝒯).dual_obj
  let h := congrArg (G).obj (dual_obj F)
  -- `Functor.map_comp` requires all factors in `Scheme.Modules`, including the dual transport.
  change Mono (Gg.map (s.hom ≫ (pre a).app (𝟙_ (P).Modules) ≫
    (pullbackInternalDualIso π F).inv ≫ eqToHom h.symm))
  simp only [Functor.map_comp]
  exact mono_comp' (IsIso.mono_of_iso _)
    (mono_comp' hpre (mono_comp' (IsIso.mono_of_iso _) (IsIso.mono_of_iso _)))

/-- The tautological line is a submodule of the pullback of the dual bundle. -/
instance mono_tautologicalLineInclusion : Mono (tautologicalLineInclusion F) := by
  have : (Scheme.Modules.pullback (𝟙 P)).ReflectsMonomorphisms :=
    Functor.ReflectsMonomorphisms.of_iso (Scheme.Modules.pullbackId P).symm
  exact (Scheme.Modules.pullback (𝟙 P)).mono_of_mono_map
    (mono_pullback_map_tautologicalLineInclusion F (𝟙 P))

local notation "Fᵛ" => ObjectProperty.FullSubcategory.obj (dual F)
local notation "πᵛ" => projection S Fᵛ
local notation "𝒯ᵛ" => twistingSheaf S Fᵛ 1

/-- The tautological line on the projective bundle of the dual embeds into the pullback of
the original bundle via the inverse bidual isomorphism. -/
def tautologicalLineInclusionOfDual :
    (𝒯ᵛ).dual.obj ⟶ (Scheme.Modules.pullback πᵛ).obj F.obj :=
  tautologicalLineInclusion (dual F) ≫ (Scheme.Modules.pullback πᵛ).map (evalIso F).inv.hom

/-- The tautological inclusion on the projective bundle of the dual composes the dual
quotient with the inverse bidual comparison. -/
theorem tautologicalLineInclusionOfDual_def :
    tautologicalLineInclusionOfDual F =
      tautologicalLineInclusion (dual F) ≫ (Scheme.Modules.pullback πᵛ).map (evalIso F).inv.hom :=
  (rfl)

/-- The tautological line on the projective bundle of the dual is a submodule of the
pullback of the original bundle. -/
instance mono_tautologicalLineInclusionOfDual : Mono (tautologicalLineInclusionOfDual F) := by
  rw [tautologicalLineInclusionOfDual_def]
  exact mono_comp' (mono_tautologicalLineInclusion (dual F)) (IsIso.mono_of_iso _)

/-- The tautological inclusion on the projective bundle of the dual remains monic after any
pullback. -/
theorem mono_pullback_map_tautologicalLineInclusionOfDual {T : Scheme.{u}}
    (g : T ⟶ projectiveBundle S Fᵛ) :
    Mono ((Scheme.Modules.pullback g).map (tautologicalLineInclusionOfDual F)) := by
  rw [tautologicalLineInclusionOfDual_def, Functor.map_comp]
  exact mono_comp' (mono_pullback_map_tautologicalLineInclusion (dual F) g) (IsIso.mono_of_iso _)

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
