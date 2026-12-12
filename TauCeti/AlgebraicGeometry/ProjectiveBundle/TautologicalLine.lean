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

/-- The inverse twist as the internal dual of the tautological quotient line. -/
def tautologicalLineSourceIso :
    (𝒯).dual.obj ≅ (ihom (𝒯).obj).obj (𝟙_ (P).Modules) :=
  eqToIso (𝒯).dual_obj

/-- The internal dual of the pulled-back ambient bundle as the pullback of its dual. -/
def tautologicalLineTargetIso :
    (ihom ((Scheme.Modules.pullback π).obj F.obj)).obj (𝟙_ (P).Modules) ≅
      (Scheme.Modules.pullback π).obj (dual F).obj :=
  eqToIso (congrArg (fun M : (P).Modules ↦ (ihom M).obj (𝟙_ (P).Modules))
      (pullback_obj_obj π F).symm) ≪≫
    (Scheme.Modules.isFiniteLocallyFree P).ι.mapIso (pullbackDualIso π F).symm ≪≫
    eqToIso (pullback_obj_obj π (dual F))

/-- The source comparison is the underlying-object transport for the dual line. -/
@[simp]
theorem tautologicalLineSourceIso_hom :
    (tautologicalLineSourceIso F).hom = eqToHom (𝒯).dual_obj :=
  (rfl)

/-- The target comparison is the inverse dual-pullback comparison on underlying modules. -/
@[reassoc]
theorem tautologicalLineTargetIso_hom :
    (tautologicalLineTargetIso F).hom =
      eqToHom (congrArg (fun M : (P).Modules ↦ (ihom M).obj (𝟙_ (P).Modules))
        (pullback_obj_obj π F).symm) ≫ (pullbackDualIso π F).inv.hom ≫
        eqToHom (pullback_obj_obj π (dual F)) := by
  simp only [tautologicalLineTargetIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom,
    Iso.symm_hom, ObjectProperty.ι_map]

/-- The dual of the universal quotient, expressed as a map into the pullback of the dual bundle. -/
def tautologicalLineInclusion : (𝒯).dual.obj ⟶ (Scheme.Modules.pullback π).obj (dual F).obj :=
  (tautologicalLineSourceIso F).hom ≫ (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) ≫
    (tautologicalLineTargetIso F).hom

/-- Removing the target transport leaves the precomposition map of the universal quotient. -/
@[reassoc]
theorem tautologicalLineInclusion_comp_targetIso_inv :
    tautologicalLineInclusion F ≫ (tautologicalLineTargetIso F).inv =
      (tautologicalLineSourceIso F).hom ≫
        (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) := by
  simp only [tautologicalLineInclusion, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inclusion dualizes the universal quotient and uses the inverse dual-pullback comparison. -/
theorem tautologicalLineInclusion_eq :
    tautologicalLineInclusion F =
      eqToHom (𝒯).dual_obj ≫ (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) ≫
        eqToHom (congrArg (fun M : (P).Modules ↦ (ihom M).obj (𝟙_ (P).Modules))
          (pullback_obj_obj π F).symm) ≫ (pullbackDualIso π F).inv.hom ≫
        eqToHom (pullback_obj_obj π (dual F)) := by
  rw [tautologicalLineInclusion, tautologicalLineSourceIso_hom]
  exact congrArg (eqToHom (𝒯).dual_obj ≫
    (pre (universalQuotient S F.obj)).app (𝟙_ (P).Modules) ≫ ·)
    (tautologicalLineTargetIso_hom F)

/-- The tautological line inclusion is monic after arbitrary pullback. -/
theorem mono_pullback_map_tautologicalLineInclusion {T : Scheme.{u}} (g : T ⟶ P) :
    Mono ((Scheme.Modules.pullback g).map (tautologicalLineInclusion F)) := by
  let a := universalQuotient S F.obj
  let G := Scheme.Modules.pullback g
  have : Epi (G.map a) := G.map_epi a
  let L := (InvertibleSheaf.toFiniteLocallyFree P).obj 𝒯
  have hcomparison : IsIso ((G.ihomComparison (𝒯).obj).app (𝟙_ (P).Modules)) :=
    NatIso.isIso_app_of_isIso (G.ihomComparison L.obj) _
  have hpre := G.mono_map_pre_app a (𝟙_ (P).Modules)
  rw [tautologicalLineInclusion, (Scheme.Modules.pullback g).map_comp,
    (Scheme.Modules.pullback g).map_comp]
  exact mono_comp' (IsIso.mono_of_iso _) (mono_comp' hpre (IsIso.mono_of_iso _))

/-- The tautological line is a submodule of the pullback of the dual bundle. -/
instance mono_tautologicalLineInclusion : Mono (tautologicalLineInclusion F) := by
  have : (Scheme.Modules.pullback (𝟙 P)).ReflectsMonomorphisms :=
    Functor.ReflectsMonomorphisms.of_iso (Scheme.Modules.pullbackId P).symm
  exact (Scheme.Modules.pullback (𝟙 P)).mono_of_mono_map
    (mono_pullback_map_tautologicalLineInclusion F (𝟙 P))

end TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle
