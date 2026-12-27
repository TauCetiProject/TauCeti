/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic

/-!
# Pullback coherence for rigidified line bundles

Compare composite pullbacks of rigidified bundles and factorizations of their rigidifications.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

/-- Changing the base map by an equality gives the canonical rigidified isomorphism. -/
def pullbackBaseCongr {W X Y Z : Scheme.{u}} {s : W ⟶ X} {t : Y ⟶ Z}
    {a : X ⟶ Z} {b b' : W ⟶ Y} (e : b = b') (w : s ≫ a = b ≫ t)
    (w' : s ≫ a = b' ≫ t) (L : RigidifiedLineBundle t) :
    RigidifiedIso (L.pullback w) (L.pullback w') := by
  subst b'
  exact .refl _

/-- The comparison does not change the underlying bundle. -/
@[simp]
theorem pullbackBaseCongr_iso {W X Y Z : Scheme.{u}} {s : W ⟶ X} {t : Y ⟶ Z}
    {a : X ⟶ Z} {b b' : W ⟶ Y} (e : b = b') (w : s ≫ a = b ≫ t)
    (w' : s ≫ a = b' ≫ t) (L : RigidifiedLineBundle t) :
    (pullbackBaseCongr e w w' L).iso = Iso.refl _ := by
  subst b'
  simp [pullbackBaseCongr]

/-- Factoring a rigidification pullback through the composite gives the same map. -/
theorem pullbackRigidification_factor {A B X Y : Scheme.{u}} {s : B ⟶ X}
    {σ : X ⟶ Y} {j : B ⟶ A} {a : A ⟶ Y} (w : s ≫ σ = j ≫ a) (L : Y.Modules)
    (e : (Scheme.Modules.pullback a).obj L ≅ 𝟙_ A.Modules) :
    let α := (pullbackCongr w).app L ≪≫ ((pullbackComp j a).app L).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e ≪≫ pullbackObjUnitIso j
    (RigidifiedLineBundle.pullbackRigidification (Category.id_comp (s ≫ σ)).symm L α).hom =
      (RigidifiedLineBundle.pullbackRigidification w L e).hom := by
  let k := s ≫ σ
  let α := (pullbackCongr w).app L ≪≫ ((pullbackComp j a).app L).symm ≪≫
    (Scheme.Modules.pullback j).mapIso e ≪≫ pullbackObjUnitIso j
  let w' : s ≫ σ = 𝟙 B ≫ k := (Category.id_comp _).symm
  let w'' : k ≫ 𝟙 Y = j ≫ a := (Category.comp_id _).trans w
  have hα : (Scheme.Modules.pullback k).map ((pullbackId Y).hom.app L) ≫ α.hom =
      (RigidifiedLineBundle.pullbackRigidification w'' L e).hom := by
    rw [RigidifiedLineBundle.pullbackRigidification_hom]
    -- The square uses `rfl` to identify `s ≫ σ` with the local name `k`.
    erw [← pullbackComp_id_hom_assoc k L α.hom]
    simp only [α, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  have hn := RigidifiedLineBundle.pullbackRigidification_naturality w'
    ((pullbackId Y).hom.app L) (RigidifiedLineBundle.pullbackRigidification w'' L e) α hα
  have hc := RigidifiedLineBundle.pullbackRigidification_comp_of_eq w' w''
    (Category.comp_id σ) (Category.id_comp j) L e
  rw [pullbackComp_id_hom] at hc
  exact (cancel_epi ((Scheme.Modules.pullback s).map
    ((Scheme.Modules.pullback σ).map ((pullbackId Y).hom.app L)))).mp (hn.trans hc.symm)

/-- Compare the two composite pullbacks of a rigidified bundle in a commuting diagram. -/
def comparePullbackRoutes {W X Y Z W' X' Y' Z' : Scheme.{u}}
    {s : Z' ⟶ Z} {t : Y' ⟶ Y} {v : X' ⟶ X} {r : W' ⟶ W}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : X' ⟶ Z'} {c' : W' ⟶ Y'} {d' : Y' ⟶ Z'}
    (ha : r ≫ a = a' ≫ v) (hb : v ≫ b = b' ≫ s)
    (hc : r ≫ c = c' ≫ t) (hd : t ≫ d = d' ≫ s)
    (h : a ≫ b = c ≫ d) (h' : a' ≫ b' = c' ≫ d') (L : RigidifiedLineBundle s) :
    RigidifiedIso ((L.pullback hb).pullback ha) ((L.pullback hd).pullback hc) := by
  have hab : r ≫ a ≫ b = (a' ≫ b') ≫ s := by
    rw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]
  have hcd : r ≫ c ≫ d = (c' ≫ d') ≫ s := by
    rw [← Category.assoc, hc, Category.assoc, hd, Category.assoc]
  have he : r ≫ c ≫ d = (a' ≫ b') ≫ s := hcd.trans (congrArg (· ≫ s) h'.symm)
  exact (RigidifiedIso.pullbackComp hb ha hab L).trans
    ((RigidifiedIso.pullbackCongr h hab he L).trans
      ((pullbackBaseCongr h' he hcd L).trans (RigidifiedIso.pullbackComp hd hc hcd L).symm))


/-- The underlying map compares the two pullbacks around the target square. -/
@[simp]
theorem comparePullbackRoutes_iso {W X Y Z W' X' Y' Z' : Scheme.{u}}
    {s : Z' ⟶ Z} {t : Y' ⟶ Y} {v : X' ⟶ X} {r : W' ⟶ W}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    {a' : W' ⟶ X'} {b' : X' ⟶ Z'} {c' : W' ⟶ Y'} {d' : Y' ⟶ Z'}
    (ha : r ≫ a = a' ≫ v) (hb : v ≫ b = b' ≫ s)
    (hc : r ≫ c = c' ≫ t) (hd : t ≫ d = d' ≫ s)
    (h : a ≫ b = c ≫ d) (h' : a' ≫ b' = c' ≫ d') (L : RigidifiedLineBundle s) :
    (comparePullbackRoutes ha hb hc hd h h' L).iso =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk h)).app L.lineBundle.obj := by
  ext1
  simp only [comparePullbackRoutes, RigidifiedIso.trans_iso, RigidifiedIso.pullbackComp_iso,
    RigidifiedIso.pullbackCongr_iso, pullbackBaseCongr_iso, RigidifiedIso.symm_iso,
    Iso.app_hom, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
  erw [Iso.refl_trans]
  rfl

end

end TauCeti.AlgebraicGeometry
