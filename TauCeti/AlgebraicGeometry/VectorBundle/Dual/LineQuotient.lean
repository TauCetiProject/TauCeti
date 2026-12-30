/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module


public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.Modules.Reflexive.Pullback

/-!
# Invertible dual quotients of fibrewise nonzero lines

A map from a line bundle to a finite locally free sheaf that is nonzero on every residue
field gives a quotient of the dual. The bidual comparison recovers the original map,
including when the finite locally free sheaf is pulled back from the base.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry Scheme.Modules

universe u

/-- A line in a finite locally free sheaf which is nonzero at every residue field
gives an invertible quotient of its dual. -/
theorem epi_pre_app_of_forall_pullback_map_fromSpecResidueField_ne_zero {T : Scheme.{u}}
    (N : InvertibleSheaf T) (F : FiniteLocallyFreeSheaf T) (a : N.obj ⟶ F.obj)
    (h : ∀ t : T, (Scheme.Modules.pullback (T.fromSpecResidueField t)).map a ≠ 0) :
    Epi ((pre a).app (𝟙_ T.Modules)) := by
  -- View the target dual as an actual line bundle for the residue-field test.
  let D := N.dual
  let d : (ihom N.obj).obj (𝟙_ T.Modules) ≅ D.obj := eqToIso N.dual_obj.symm
  let p : (ihom F.obj).obj (𝟙_ T.Modules) ⟶ D.obj :=
    (pre a).app (𝟙_ T.Modules) ≫ d.hom
  have hp : Epi p := by
    apply InvertibleSheaf.epi_of_forall_epi_pullback_fromSpecResidueField D p
    intro t
    let k := T.fromSpecResidueField t
    let G := Scheme.Modules.pullback k
    have : ((Scheme.Modules.pullback (T.fromSpecResidueField t)).obj
        ((ihom F.obj).obj (𝟙_ T.Modules))).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_pullback k (FiniteLocallyFreeSheaf.dual F).obj
    apply InvertibleSheaf.epi_of_ne_zero_of_isField
      (Field.toIsField (T.residueField t)) ((InvertibleSheaf.pullback k).obj D)
    intro hz'
    have hpre : G.map ((pre a).app (𝟙_ T.Modules)) = 0 := by
      -- Expose the composition in the pulled-back dual sheaf presentation.
      change G.map (((pre a).app (𝟙_ T.Modules)) ≫ d.hom) = 0 at hz'
      rw [Functor.map_comp, comp_eq_zero_iff_of_mono] at hz'
      exact hz'
    have := Scheme.Modules.isFiniteLocallyFree_pullback k F.property
    exact h t (k.pullback_map_eq_zero_of_map_pre_app_eq_zero a hpre)
  exact (epi_comp_iff_of_isIso _ d.hom).mp hp

/-- A fibrewise nonzero line in the dual gives an invertible quotient recovering that line. -/
theorem exists_epi_pre_app_eq_of_forall_pullback_map_fromSpecResidueField_ne_zero {T : Scheme.{u}}
    (N : InvertibleSheaf T) (R : FiniteLocallyFreeSheaf T)
    (a : N.obj ⟶ (FiniteLocallyFreeSheaf.dual R).obj)
    (ha : ∀ t : T, (Scheme.Modules.pullback (T.fromSpecResidueField t)).map a ≠ 0) :
    ∃ (p : R.obj ⟶ N.dual.obj), Epi p ∧
      ∃ h : N.obj ≅ (ihom N.dual.obj).obj (𝟙_ T.Modules),
        h.hom ≫ (pre p).app (𝟙_ T.Modules) = a := by
  let d : N.dual.obj ≅ (ihom N.obj).obj (𝟙_ T.Modules) := eqToIso N.dual_obj
  let e := Scheme.Modules.IsReflexive.doubleDualIso R.obj
  let c := Scheme.Modules.IsReflexive.doubleDualIso N.obj
  let p : R.obj ⟶ N.dual.obj := e.hom ≫ (pre a).app (𝟙_ T.Modules) ≫ d.inv
  let h : N.obj ≅ (ihom N.dual.obj).obj (𝟙_ T.Modules) :=
    c ≪≫ d.symm.ihomCongrLeft.app (𝟙_ T.Modules)
  have he : Epi ((pre a).app (𝟙_ T.Modules)) :=
    epi_pre_app_of_forall_pullback_map_fromSpecResidueField_ne_zero N
      (FiniteLocallyFreeSheaf.dual R) a ha
  refine ⟨p, inferInstanceAs (Epi (e.hom ≫ (pre a).app (𝟙_ T.Modules) ≫ d.inv)), h, ?_⟩
  simp only [h, p, e, c, Iso.trans_hom, Iso.app_hom, Iso.ihomCongrLeft_hom,
    Iso.symm_inv, Category.assoc, Scheme.Modules.IsReflexive.doubleDualIso_hom, pre_map,
    NatTrans.comp_app]
  have hcancel : (pre d.hom).app (𝟙_ T.Modules) ≫ (pre d.inv).app (𝟙_ T.Modules) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, d.inv_hom_id, pre_id, NatTrans.id_app]
  rw [reassoc_of% hcancel,
    ← reassoc_of% (doubleDualMap_naturality a),
    doubleDualMap_comp_pre_doubleDualMap, Category.comp_id]

/-- The pullback of a finite locally free sheaf is the dual of its pulled-back dual. -/
noncomputable def pullbackBidualIso {S T : Scheme.{u}} (E : FiniteLocallyFreeSheaf S) (b : T ⟶ S) :
    (Scheme.Modules.pullback b).obj E.obj ≅
      (ihom ((Scheme.Modules.pullback b).obj (dual E).obj)).obj (𝟙_ T.Modules) :=
  (Scheme.Modules.pullback b).mapIso ((ObjectProperty.ι _).mapIso (evalIso E) ≪≫
    eqToIso (dual_obj (dual E))) ≪≫ pullbackInternalDualIso b (dual E)

/-- The hom of the pulled-back bidual comparison is evaluation followed by dual comparison. -/
theorem pullbackBidualIso_hom {S T : Scheme.{u}} (E : FiniteLocallyFreeSheaf S) (b : T ⟶ S) :
    (pullbackBidualIso E b).hom =
      (Scheme.Modules.pullback b).map ((evalIso E).hom.hom ≫ eqToHom (dual_obj (dual E))) ≫
        b.pullbackInternalDualComparison (dual E).obj := by
  simp only [pullbackBidualIso, Iso.trans_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
    eqToIso.hom, pullbackInternalDualIso_hom]

/-- A fibrewise nonzero line in a pulled-back bundle gives a quotient of its pulled-back dual. -/
theorem exists_epi_pullback_dual_of_forall_pullback_map_fromSpecResidueField_ne_zero
    {S T : Scheme.{u}} (E : FiniteLocallyFreeSheaf S) (b : T ⟶ S) (N : InvertibleSheaf T)
    (a : N.obj ⟶ (Scheme.Modules.pullback b).obj E.obj)
    (ha : ∀ t : T, (Scheme.Modules.pullback (T.fromSpecResidueField t)).map a ≠ 0) :
    ∃ (p : ((QuasicoherentSheaf.pullback b).obj
        ((FiniteLocallyFreeSheaf.toQuasicoherent S).obj
          (FiniteLocallyFreeSheaf.dual E))).obj ⟶ N.dual.obj),
      Epi p ∧ ∃ h : N.obj ≅ (ihom N.dual.obj).obj (𝟙_ T.Modules),
        h.hom ≫ (pre (C := T.Modules) (eqToHom (QuasicoherentSheaf.pullback_obj_obj b
          ((FiniteLocallyFreeSheaf.toQuasicoherent S).obj
            (FiniteLocallyFreeSheaf.dual E))).symm ≫ p)).app
          (𝟙_ T.Modules) =
        a ≫ (Scheme.Modules.pullback b).map ((FiniteLocallyFreeSheaf.evalIso E).hom.hom ≫
          eqToHom (FiniteLocallyFreeSheaf.dual_obj (FiniteLocallyFreeSheaf.dual E))) ≫
          b.pullbackInternalDualComparison (FiniteLocallyFreeSheaf.dual E).obj := by
  let G := Scheme.Modules.pullback b
  let R : FiniteLocallyFreeSheaf T := ⟨G.obj (FiniteLocallyFreeSheaf.dual E).obj,
    Scheme.Modules.isFiniteLocallyFree_pullback b (FiniteLocallyFreeSheaf.dual E).property⟩
  let j : G.obj E.obj ≅ (ihom R.obj).obj (𝟙_ T.Modules) := pullbackBidualIso E b
  let a' : N.obj ⟶ (FiniteLocallyFreeSheaf.dual R).obj :=
    a ≫ j.hom ≫ eqToHom (FiniteLocallyFreeSheaf.dual_obj R).symm
  have ha' : ∀ t : T, (Scheme.Modules.pullback (T.fromSpecResidueField t)).map a' ≠ 0 := by
    intro t hz
    apply ha t
    dsimp only [a'] at hz
    rwa [Functor.map_comp, Functor.map_comp, comp_eq_zero_iff_of_mono] at hz
  obtain ⟨p, hp, h, hh⟩ :=
    exists_epi_pre_app_eq_of_forall_pullback_map_fromSpecResidueField_ne_zero N R a' ha'
  let c' : ((QuasicoherentSheaf.pullback b).obj
      ((FiniteLocallyFreeSheaf.toQuasicoherent S).obj (FiniteLocallyFreeSheaf.dual E))).obj ≅
      G.obj (FiniteLocallyFreeSheaf.dual E).obj :=
    eqToIso (QuasicoherentSheaf.pullback_obj_obj b _)
  have : IsIso c'.hom := Iso.isIso_hom c'
  refine ⟨c'.hom ≫ p, epi_comp' (IsIso.epi_of_iso _) hp, h, ?_⟩
  -- Use the explicit quasicoherent pullback transport to cancel the source comparison.
  change h.hom ≫ (pre (C := T.Modules) (c'.inv ≫ c'.hom ≫ p)).app (𝟙_ T.Modules) = _
  have hcanc : c'.inv ≫ c'.hom ≫ p = p := Iso.inv_hom_id_assoc c' p
  calc
    _ = h.hom ≫ (pre (C := T.Modules) p).app (𝟙_ T.Modules) :=
      congrArg (fun k ↦ h.hom ≫ (pre (C := T.Modules) k).app (𝟙_ T.Modules)) hcanc
    _ = a' := hh
    _ = _ := ?_
  simp only [a', j, pullbackBidualIso_hom, eqToHom_refl, Category.comp_id]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
