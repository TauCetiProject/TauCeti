/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData

public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidity
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Descent
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Prestack
import TauCeti.CategoryTheory.Sites.Over.Pullback
import TauCeti.CategoryTheory.Comma.Over.ChosenPullback
import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Automorphisms
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-!
# Fpqc descent of rigidified Picard classes

Trivial rigidified automorphisms on every base change make the overlap isomorphisms unique.
This provides descent data from a compatible family of rigidified Picard classes.
`existsUnique_rigidifiedLineBundleClass_amalgamation` gives a unique amalgamation for such
a family over an fpqc cover.

## References

* The Stacks Project, Tag 0B9N.
* S. Kleiman, *The Picard scheme*, Section 9.2.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

noncomputable section

section BaseChange

namespace RigidifiedPicardDescent

open Descent Pseudofunctor.LocallyDiscreteOpToCat

variable {S X : Scheme.{u}} (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)

private abbrev baseChangeMap {T U : Over S} (a : T ⟶ U) : pullback T.hom f ⟶ pullback U.hom f :=
  (Over.pullback f ⋙ Over.forget X).map a

private theorem baseChangeMap_id (T : Over S) : baseChangeMap f (𝟙 T) = 𝟙 _ := by
  exact congrArg Over.Hom.left ((Over.pullback f).map_id T)

private theorem baseChangeMap_comp {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V) :
    baseChangeMap f (a ≫ b) = baseChangeMap f a ≫ baseChangeMap f b := by
  exact (Over.pullback f ⋙ Over.forget X).map_comp a b

private abbrev bundle (T : Over S) :=
  RigidifiedLineBundle (baseChangeSection f s hs T)

private abbrev restrict {T U : Over S} (a : T ⟶ U) (P : bundle f s hs U) :
    bundle f s hs T :=
  P.pullback (baseChangeSection_comp_pullback_map f s hs a)

private def restrictComp {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V)
    (P : bundle f s hs V) :
    RigidifiedIso (restrict f s hs a (restrict f s hs b P)) (restrict f s hs (a ≫ b) P) := by
  have h : baseChangeSection f s hs T ≫ (baseChangeMap f a ≫ baseChangeMap f b) =
      (a.left ≫ b.left) ≫ baseChangeSection f s hs V := by
    rw [← baseChangeMap_comp]
    exact baseChangeSection_comp_pullback_map f s hs (a ≫ b)
  let e := RigidifiedIso.pullbackComp (baseChangeSection_comp_pullback_map f s hs b)
    (baseChangeSection_comp_pullback_map f s hs a) h P
  exact e.trans (RigidifiedIso.pullbackCongr (baseChangeMap_comp f a b).symm h
    (baseChangeSection_comp_pullback_map f s hs (a ≫ b)) P)

private theorem restrictComp_hom {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V)
    (L : bundle f s hs V) :
    (restrictComp f s hs a b L).iso.hom =
      (Scheme.Modules.pullbackComp (baseChangeMap f a) (baseChangeMap f b)).hom.app
        L.lineBundle.obj ≫
      (Scheme.Modules.pullbackCongr (baseChangeMap_comp f a b).symm).hom.app L.lineBundle.obj := by
  rw [restrictComp, RigidifiedIso.trans_iso, Iso.trans_hom]
  simp only [RigidifiedIso.pullbackComp_iso, RigidifiedIso.pullbackCongr_iso, Iso.app_hom]
  -- The underlying module of `restrict f s hs a P` is definitionally
  -- `(Scheme.Modules.pullback (baseChangeMap f a)).obj P.lineBundle.obj`.
  rfl

private theorem restrictComp_inv {T U V : Over S} (a : T ⟶ U) (b : U ⟶ V)
    (L : bundle f s hs V) :
    (restrictComp f s hs a b L).iso.inv =
      (Scheme.Modules.pullbackCongr (baseChangeMap_comp f a b).symm).inv.app
        L.lineBundle.obj ≫
      (Scheme.Modules.pullbackComp (baseChangeMap f a) (baseChangeMap f b)).inv.app
        L.lineBundle.obj := by
  let e := (Scheme.Modules.pullbackComp (baseChangeMap f a) (baseChangeMap f b)).app
      L.lineBundle.obj ≪≫
    (Scheme.Modules.pullbackCongr (baseChangeMap_comp f a b).symm).app L.lineBundle.obj
  have he : (restrictComp f s hs a b L).iso.hom = e.hom := by
    simpa only [e, Iso.trans_hom, Iso.app_hom] using restrictComp_hom f s hs a b L
  simpa only [e, Iso.trans_inv, Iso.app_inv] using (Iso.inv_eq_inv _ _).2 he

variable {T : Over S} {ι : Type v} {U : ι → Over S} (g : ∀ i : ι, U i ⟶ T)

private abbrev Compatible
    (P : ∀ i : ι, RigidifiedLineBundle (baseChangeSection f s hs (U i))) : Prop :=
    ∀ (V : Over S) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j), a ≫ g i = b ≫ g j →
      RigidifiedLineBundleClass.mk (restrict f s hs a (P i)) =
        RigidifiedLineBundleClass.mk (restrict f s hs b (P j))

variable (P : ∀ i : ι, RigidifiedLineBundle (baseChangeSection f s hs (U i)))

private def transition (h : Compatible f s hs g P)
    {V : Over S} (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j) (e : a ≫ g i = b ≫ g j) :
    RigidifiedIso (restrict f s hs a (P i)) (restrict f s hs b (P j)) := by
  have H := RigidifiedLineBundleClass.mk_eq_mk_iff.mp (h V i j a b e)
  exact Classical.choice H

private def pullTransition {V W A B : Over S} (r : W ⟶ V) (a : V ⟶ A) (b : V ⟶ B)
    (L : bundle f s hs A) (M : bundle f s hs B)
    (e : RigidifiedIso (restrict f s hs a L) (restrict f s hs b M)) :
    RigidifiedIso (restrict f s hs (r ≫ a) L) (restrict f s hs (r ≫ b) M) :=
  (restrictComp f s hs r a L).symm.trans
    ((e.pullback (baseChangeSection_comp_pullback_map f s hs r)).trans (restrictComp f s hs r b M))

private abbrev qcoh {T : Over S} (L : bundle f s hs T) :
    qcohPseudofunctor.obj (.mk (op (pullback T.hom f))) :=
  (InvertibleSheaf.toQuasicoherent _).obj L.lineBundle

private def qcohTransition {V A B : Over S} (a : V ⟶ A) (b : V ⟶ B)
    (L : bundle f s hs A) (M : bundle f s hs B)
    (e : RigidifiedIso (restrict f s hs a L) (restrict f s hs b M)) :
    (qcohPseudofunctor.map (baseChangeMap f a).op.toLoc).toFunctor.obj (qcoh f s hs L) ≅
      (qcohPseudofunctor.map (baseChangeMap f b).op.toLoc).toFunctor.obj (qcoh f s hs M) :=
  ObjectProperty.isoMk _ e.iso

private theorem qcohTransition_hom_hom {V A B : Over S} (a : V ⟶ A) (b : V ⟶ B)
    (L : bundle f s hs A) (M : bundle f s hs B)
    (e : RigidifiedIso (restrict f s hs a L) (restrict f s hs b M)) :
    (qcohTransition f s hs a b L M e).hom.hom = e.iso.hom := rfl

private theorem pullTransition_hom {V W A B : Over S} (r : W ⟶ V)
    (a : V ⟶ A) (b : V ⟶ B) (L : bundle f s hs A) (M : bundle f s hs B)
    (e : RigidifiedIso (restrict f s hs a L) (restrict f s hs b M)) :
    (pullTransition f s hs r a b L M e).iso.hom =
      (Scheme.Modules.pullbackCongr (baseChangeMap_comp f r a).symm).inv.app L.lineBundle.obj ≫
      (Scheme.Modules.pullbackComp (baseChangeMap f r) (baseChangeMap f a)).inv.app
        L.lineBundle.obj ≫
      (Scheme.Modules.pullback (baseChangeMap f r)).map e.iso.hom ≫
      (Scheme.Modules.pullbackComp (baseChangeMap f r) (baseChangeMap f b)).hom.app
        M.lineBundle.obj ≫
      (Scheme.Modules.pullbackCongr (baseChangeMap_comp f r b).symm).hom.app
        M.lineBundle.obj := by
  rw [pullTransition, RigidifiedIso.trans_iso, Iso.trans_hom,
    RigidifiedIso.trans_iso, Iso.trans_hom]
  simp only [RigidifiedIso.symm_iso, RigidifiedIso.pullback_iso, Iso.symm_hom,
    Functor.mapIso_hom, restrictComp_hom, restrictComp_inv]
  exact Category.assoc _ _ _

private theorem pullQcohTransition_hom {V W A B : Over S} (r : W ⟶ V)
    (a : V ⟶ A) (b : V ⟶ B) (L : bundle f s hs A) (M : bundle f s hs B)
    (e : RigidifiedIso (restrict f s hs a L) (restrict f s hs b M)) :
    (pullHom (qcohTransition f s hs a b L M e).hom (baseChangeMap f r)
      (baseChangeMap f (r ≫ a)) (baseChangeMap f (r ≫ b))
      (baseChangeMap_comp f r a).symm (baseChangeMap_comp f r b).symm).hom =
        (pullTransition f s hs r a b L M e).iso.hom := by
  have hq := qcohPseudofunctor_pullHom_hom_eq (qcohTransition f s hs a b L M e).hom
    (baseChangeMap f r) (baseChangeMap f (r ≫ a)) (baseChangeMap f (r ≫ b))
    (baseChangeMap_comp f r a).symm (baseChangeMap_comp f r b).symm
  rw [qcohTransition_hom_hom] at hq
  exact hq.trans (pullTransition_hom f s hs r a b L M e).symm

private theorem transition_self
    (h : Compatible f s hs g P)
    {V : Over S} (i : ι) (a : V ⟶ U i)
    (hV : ∀ L : bundle f s hs V, L.autSubgroup = ⊥) :
    transition f s hs g P h i i a a rfl = RigidifiedIso.refl _ :=
  RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _ (hV _) _ _

private theorem transition_comp
    (h : Compatible f s hs g P)
    {V : Over S} (i j k : ι) (a : V ⟶ U i) (b : V ⟶ U j) (c : V ⟶ U k)
    (hab : a ≫ g i = b ≫ g j) (hbc : b ≫ g j = c ≫ g k)
    (hV : ∀ L : bundle f s hs V, L.autSubgroup = ⊥) :
    (transition f s hs g P h i j a b hab).trans (transition f s hs g P h j k b c hbc) =
      transition f s hs g P h i k a c (hab.trans hbc) :=
  RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _ (hV _) _ _

private theorem pullTransition_eq_transition
    (h : Compatible f s hs g P)
    {V W : Over S} (r : W ⟶ V) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j)
    (hab : a ≫ g i = b ≫ g j) (hW : ∀ L : bundle f s hs W, L.autSubgroup = ⊥) :
    pullTransition f s hs r a b (P i) (P j) (transition f s hs g P h i j a b hab) =
      transition f s hs g P h i j (r ≫ a) (r ≫ b)
        (by simpa only [Category.assoc] using congrArg (r ≫ ·) hab) :=
  RigidifiedLineBundle.rigidifiedIso_eq_of_autSubgroup_eq_bot _ (hW _) _ _

private abbrev overlapHom (h : Compatible f s hs g P) (i j : ι) :
    (qcohPseudofunctor.map (Over.chosenPullback f (g i) (g j)).p₁.op.toLoc).toFunctor.obj
        (qcoh f s hs (P i)) ⟶
      (qcohPseudofunctor.map (Over.chosenPullback f (g i) (g j)).p₂.op.toLoc).toFunctor.obj
        (qcoh f s hs (P j)) :=
  (qcohTransition f s hs (pullback.fst (g i) (g j)) (pullback.snd (g i) (g j)) (P i) (P j)
    (transition f s hs g P h i j _ _ pullback.condition)).hom

private theorem pullOverlapHom (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {V : Over S} (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j) (hab : a ≫ g i = b ≫ g j) :
    (Pseudofunctor.DescentData'.pullHom' (sq := fun i j ↦ Over.chosenPullback f (g i) (g j))
      (overlapHom f s hs g P h) (baseChangeMap f (a ≫ g i)) (baseChangeMap f a) (baseChangeMap f b)
      (baseChangeMap_comp f a (g i)).symm
      (by rw [← baseChangeMap_comp, hab])).hom =
        (transition f s hs g P h i j a b hab).iso.hom := by
  let r := pullback.lift a b hab
  have ha : r ≫ pullback.fst (g i) (g j) = a := pullback.lift_fst _ _ _
  have hb : r ≫ pullback.snd (g i) (g j) = b := pullback.lift_snd _ _ _
  have hp₁ {a' : V ⟶ U i} (h₁ : r ≫ pullback.fst (g i) (g j) = a') :
      baseChangeMap f r ≫ (Over.chosenPullback f (g i) (g j)).p₁ = baseChangeMap f a' :=
    (congrArg (baseChangeMap f r ≫ ·) (Over.chosenPullback_p₁ f (g i) (g j))).trans
      ((baseChangeMap_comp f r (pullback.fst (g i) (g j))).symm.trans
        (congrArg (baseChangeMap f) h₁))
  have hp₂ {b' : V ⟶ U j} (h₂ : r ≫ pullback.snd (g i) (g j) = b') :
      baseChangeMap f r ≫ (Over.chosenPullback f (g i) (g j)).p₂ = baseChangeMap f b' :=
    (congrArg (baseChangeMap f r ≫ ·) (Over.chosenPullback_p₂ f (g i) (g j))).trans
      ((baseChangeMap_comp f r (pullback.snd (g i) (g j))).symm.trans
        (congrArg (baseChangeMap f) h₂))
  have e₁ := Pseudofunctor.DescentData'.pullHom'_eq_pullHom
    (sq := fun i j ↦ Over.chosenPullback f (g i) (g j)) (overlapHom f s hs g P h)
    (baseChangeMap f (a ≫ g i)) (baseChangeMap f a) (baseChangeMap f b) (baseChangeMap f r)
    ((baseChangeMap_comp f a (g i)).symm) (by rw [← baseChangeMap_comp, hab])
    (hp₁ ha) (hp₂ hb)
  have hp {a' : V ⟶ U i} {b' : V ⟶ U j}
      (h₁ : r ≫ pullback.fst (g i) (g j) = a') (h₂ : r ≫ pullback.snd (g i) (g j) = b')
      (h' : a' ≫ g i = b' ≫ g j) :
      (pullHom (overlapHom f s hs g P h i j) (baseChangeMap f r)
        (baseChangeMap f a') (baseChangeMap f b')
        (hp₁ h₁) (hp₂ h₂)).hom =
        (transition f s hs g P h i j a' b' h').iso.hom := by
    subst a' b'
    exact (pullQcohTransition_hom f s hs r (pullback.fst (g i) (g j))
      (pullback.snd (g i) (g j)) (P i) (P j)
      (transition f s hs g P h i j _ _ pullback.condition)).trans
        (congrArg (fun e ↦ e.iso.hom) (pullTransition_eq_transition f s hs g P h r i j _ _
          pullback.condition (hRigid.autSubgroup_eq_bot V)))
  exact (congrArg InducedCategory.Hom.hom e₁).trans (hp ha hb hab)

private theorem pullOverlapHomAt (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {V : Over S} (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j) (hab : a ≫ g i = b ≫ g j)
    (q : pullback V.hom f ⟶ pullback T.hom f) (hq : baseChangeMap f (a ≫ g i) = q) :
    (Pseudofunctor.DescentData'.pullHom' (sq := fun i j ↦ Over.chosenPullback f (g i) (g j))
      (overlapHom f s hs g P h) q (baseChangeMap f a) (baseChangeMap f b)
      (by rw [← baseChangeMap_comp, hq])
      (by rw [← baseChangeMap_comp, ← hab, hq])).hom =
        (transition f s hs g P h i j a b hab).iso.hom := by
  subst q
  exact pullOverlapHom f s hs g P h hRigid i j a b hab

private theorem pullOverlapHom_self (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    (i : ι) (v : pullback (U i).hom f ⟶ pullback (U i).hom f)
    (hv : baseChangeMap f (𝟙 (U i)) = v)
    (q : pullback (U i).hom f ⟶ pullback T.hom f) (hq : v ≫ baseChangeMap f (g i) = q) :
    Pseudofunctor.DescentData'.pullHom' (sq := fun a b ↦ Over.chosenPullback f (g a) (g b))
      (overlapHom f s hs g P h) q v v hq hq = 𝟙 _ := by
  subst q v
  apply ObjectProperty.hom_ext
  have e := pullOverlapHom f s hs g P h hRigid i i (𝟙 (U i)) (𝟙 (U i)) rfl
  have hself := transition_self f s hs g P h i (𝟙 (U i)) (hRigid.autSubgroup_eq_bot (U i))
  have ehom := congrArg (fun i ↦ i.iso.hom) hself
  rw [RigidifiedIso.refl_iso, Iso.refl_hom] at ehom
  exact e.trans ehom

-- Checking the three transition equations at generic objects keeps the pullback
-- endpoints from being unfolded together during kernel checking.
private theorem qcoh_comp_of_hom_eq {V : Scheme.{u}}
    {A B C : qcohPseudofunctor.obj (.mk (op V))}
    {x : A ⟶ B} {y : B ⟶ C} {z : A ⟶ C}
    {p : A.obj ⟶ B.obj} {q : B.obj ⟶ C.obj} {r : A.obj ⟶ C.obj}
    (hx : x.hom = p) (hy : y.hom = q) (hz : z.hom = r)
    (hpqr : p ≫ q = r) : x ≫ y = z := by
  apply ObjectProperty.hom_ext
  exact (InducedCategory.comp_hom x y).trans
    ((congrArg₂ (· ≫ ·) hx hy).trans (hpqr.trans hz.symm))

private theorem pullOverlapHom_comp_of_projections (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {V : Over S} (i j k : ι) (a : V ⟶ U i) (b : V ⟶ U j) (c : V ⟶ U k)
    (hab : a ≫ g i = b ≫ g j) (hbc : b ≫ g j = c ≫ g k) :
    let m := Pseudofunctor.DescentData'.pullHom'
      (sq := fun i j ↦ Over.chosenPullback f (g i) (g j)) (overlapHom f s hs g P h)
    let q := baseChangeMap f (a ≫ g i)
    let ha : baseChangeMap f a ≫ baseChangeMap f (g i) = q :=
      (baseChangeMap_comp f a (g i)).symm
    let hb : baseChangeMap f b ≫ baseChangeMap f (g j) = q := by
      rw [← baseChangeMap_comp, ← hab]
    let hc : baseChangeMap f c ≫ baseChangeMap f (g k) = q := by
      rw [← baseChangeMap_comp, ← hbc, ← hab]
    m q (baseChangeMap f a) (baseChangeMap f b) ha hb ≫
      m q (baseChangeMap f b) (baseChangeMap f c) hb hc =
        m q (baseChangeMap f a) (baseChangeMap f c) ha hc := by
  exact qcoh_comp_of_hom_eq
    (pullOverlapHom f s hs g P h hRigid i j a b hab)
    (pullOverlapHomAt f s hs g P h hRigid j k b c hbc
      (baseChangeMap f (a ≫ g i)) (congrArg (baseChangeMap f) hab.symm))
    (pullOverlapHom f s hs g P h hRigid i k a c (hab.trans hbc))
    (by
      have ehom := congrArg (fun e ↦ e.iso.hom) (transition_comp f s hs g P h i j k a b c
        hab hbc (hRigid.autSubgroup_eq_bot V))
      rw [RigidifiedIso.trans_iso, Iso.trans_hom] at ehom
      exact ehom)

private def descentDataOnOverlaps (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    qcohPseudofunctor.DescentData' (fun i j ↦ Over.chosenPullback f (g i) (g j))
      (fun i j k ↦ Over.chosenPullback₃ f (g i) (g j) (g k)) where
  obj i := qcoh f s hs (P i)
  hom := overlapHom f s hs g P h
  pullHom'_hom_self i :=
    pullOverlapHom_self f s hs g P h hRigid i _ (baseChangeMap_id f (U i))
      _ (Category.id_comp (baseChangeMap f (g i)))
  pullHom'_hom_comp i j k := by
    let r := pullback.fst (pullback.snd (g i) (g j)) (pullback.fst (g j) (g k))
    let t := pullback.snd (pullback.snd (g i) (g j)) (pullback.fst (g j) (g k))
    let a := r ≫ pullback.fst (g i) (g j)
    let b := r ≫ pullback.snd (g i) (g j)
    let c := t ≫ pullback.snd (g j) (g k)
    have hab : a ≫ g i = b ≫ g j := by
      simp only [a, b, Category.assoc, pullback.condition]
    have hbc : b ≫ g j = c ≫ g k := by
      simp only [b, c, r, t, Category.assoc, pullback.condition]
    exact pullOverlapHom_comp_of_projections f s hs g P h hRigid i j k a b c hab hbc

section Effectivity


private def rigidifiedDescentData (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    qcohPseudofunctor.DescentData (fun i ↦ baseChangeMap f (g i)) :=
  (descentDataOnOverlaps f s hs g P h hRigid).descentData

private lemma rigidifiedDescentData_obj (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) (i : ι) :
    (rigidifiedDescentData f s hs g P h hRigid).obj i = qcoh f s hs (P i) :=
  rfl

private lemma rigidifiedDescentData_hom_eq_pullHom' (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {W : Scheme.{u}} {i j : ι} (q : W ⟶ pullback T.hom f)
    (a : W ⟶ pullback (U i).hom f) (b : W ⟶ pullback (U j).hom f)
    (ha : a ≫ baseChangeMap f (g i) = q) (hb : b ≫ baseChangeMap f (g j) = q) :
    (rigidifiedDescentData f s hs g P h hRigid).hom q a b ha hb =
      Pseudofunctor.DescentData'.pullHom' (sq := fun i j ↦ Over.chosenPullback f (g i) (g j))
        (overlapHom f s hs g P h) q a b ha hb :=
  rfl

private def descentTrivialization (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) (i : ι) :
    (Scheme.Modules.pullback (baseChangeSection f s hs (U i))).obj
      ((rigidifiedDescentData f s hs g P h hRigid).obj i).obj ≅
        MonoidalCategoryStruct.tensorUnit (U i).left.Modules :=
  (P i).rigidification

private lemma descentTrivialization_eq (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) (i : ι) :
    descentTrivialization f s hs g P h hRigid i = (P i).rigidification :=
  rfl

private lemma rigidifiedDescentData_hom
    (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {V : Over S} {i j : ι} (a : V ⟶ U i) (b : V ⟶ U j) (q : V ⟶ T)
    (ha : a ≫ g i = q) (hb : b ≫ g j = q) :
    ((rigidifiedDescentData f s hs g P h hRigid).hom (baseChangeMap f q) (baseChangeMap f a)
      (baseChangeMap f b) ((baseChangeMap_comp f _ _).symm.trans (congrArg (baseChangeMap f) ha))
      ((baseChangeMap_comp f _ _).symm.trans (congrArg (baseChangeMap f) hb))).hom =
        (transition f s hs g P h i j a b (ha.trans hb.symm)).iso.hom := by
  rw [rigidifiedDescentData_hom_eq_pullHom']
  exact pullOverlapHomAt f s hs g P h hRigid i j a b (ha.trans hb.symm) (baseChangeMap f q)
    (congrArg (baseChangeMap f) ha)

private lemma rigidifiedDescentData_trivializations
    (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    {V : Over S} {i j : ι} (a : V ⟶ U i) (b : V ⟶ U j) (q : V ⟶ T)
    (ha : a ≫ g i = q) (hb : b ≫ g j = q) :
    let r := baseChangeSection f s hs V
    let D := rigidifiedDescentData f s hs g P h hRigid
    let α := descentTrivialization f s hs g P h hRigid
    let ha' := (baseChangeMap_comp f a (g i)).symm.trans (congrArg (baseChangeMap f) ha)
    let hb' := (baseChangeMap_comp f b (g j)).symm.trans (congrArg (baseChangeMap f) hb)
    (Scheme.Modules.pullback r).map
        (D.hom (baseChangeMap f q) (baseChangeMap f a) (baseChangeMap f b) ha' hb').hom ≫
      (RigidifiedLineBundle.pullbackRigidification
        (baseChangeSection_comp_pullback_map f s hs b) (D.obj j).obj (α j)).hom =
      (RigidifiedLineBundle.pullbackRigidification
        (baseChangeSection_comp_pullback_map f s hs a) (D.obj i).obj (α i)).hom := by
  dsimp only
  rw [rigidifiedDescentData_hom f s hs g P h hRigid a b q ha hb]
  simp only [descentTrivialization_eq, rigidifiedDescentData_obj]
  -- The restricted bundle carries the same underlying module and pulled-back rigidification.
  change (Scheme.Modules.pullback (baseChangeSection f s hs V)).map
      (transition f s hs g P h i j a b (ha.trans hb.symm)).iso.hom ≫
        (restrict f s hs b (P j)).rigidification.hom =
      (restrict f s hs a (P i)).rigidification.hom
  exact (transition f s hs g P h i j a b (ha.trans hb.symm)).comm

private lemma sectionTransitions_respect_rigidifications
    (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    CompatibleTrivializations (fun i ↦ baseChangeMap f (g i)) (fun i ↦ (g i).left)
      (baseChangeSection f s hs T) (fun i ↦ baseChangeSection f s hs (U i))
      (fun i ↦ baseChangeSection_comp_pullback_map f s hs (g i))
      (rigidifiedDescentData f s hs g P h hRigid) (descentTrivialization f s hs g P h hRigid) := by
  apply (compatibleTrivializations_iff _ _ _ _ _ _ _).mpr
  intro W q i j a b ha hb
  let V := Over.mk (q ≫ T.hom)
  let qV : V ⟶ T := Over.homMk q rfl
  let ai : V ⟶ U i := Over.homMk a (by rw [← Over.w (g i), ← Category.assoc, ha]; rfl)
  let bj : V ⟶ U j := Over.homMk b (by rw [← Over.w (g j), ← Category.assoc, hb]; rfl)
  have hqa : ai ≫ g i = qV := Over.OverMorphism.ext ha
  have hqb : bj ≫ g j = qV := Over.OverMorphism.ext hb
  let D := rigidifiedDescentData f s hs g P h hRigid
  let w := fun i ↦ baseChangeSection_comp_pullback_map f s hs (g i)
  let α := descentTrivialization f s hs g P h hRigid
  let r := baseChangeSection f s hs V
  have ha' : baseChangeMap f ai ≫ baseChangeMap f (g i) = baseChangeMap f qV :=
    (baseChangeMap_comp f _ _).symm.trans (congrArg (baseChangeMap f) hqa)
  have hb' : baseChangeMap f bj ≫ baseChangeMap f (g j) = baseChangeMap f qV :=
    (baseChangeMap_comp f _ _).symm.trans (congrArg (baseChangeMap f) hqb)
  have wa := baseChangeSection_comp_pullback_map f s hs ai
  have wb := baseChangeSection_comp_pullback_map f s hs bj
  exact trivializationsCompatibleAt_of_lift (fun i ↦ baseChangeMap f (g i))
    (fun i ↦ (g i).left) (baseChangeSection f s hs T) (fun i ↦ baseChangeSection f s hs (U i))
    w D α r (baseChangeMap f qV) q
    (baseChangeMap f ai) (baseChangeMap f bj) ha' hb' a b ha hb wa wb
    (rigidifiedDescentData_trivializations f s hs g P h hRigid ai bj qV hqa hqb)

private lemma amalgamation_exists
    (hcover : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (h : Compatible f s hs g P)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs) :
    ∃ L : bundle f s hs T, ∀ i, RigidifiedLineBundleClass.mk (restrict f s hs (g i) L) =
      RigidifiedLineBundleClass.mk (P i) := by
  let D := rigidifiedDescentData f s hs g P h hRigid
  have hD (i : ι) : SheafOfModules.isInvertible (pullback (U i).hom f) (D.obj i).obj := by
    rw [rigidifiedDescentData_obj]
    exact (P i).lineBundle.property
  obtain ⟨L, ⟨e⟩⟩ := Descent.exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology
    (fun i ↦ baseChangeMap f (g i))
    (Over.ofArrows_pullback_map_mem Scheme.fpqcTopology f g hcover) D
    hD
  let M := (InvertibleSheaf.toQuasicoherent _).obj L
  let d := fun i ↦ baseChangeMap f (g i)
  let d' := fun i ↦ (g i).left
  let σ := baseChangeSection f s hs T
  let σ' := fun i ↦ baseChangeSection f s hs (U i)
  let w := fun i ↦ baseChangeSection_comp_pullback_map f s hs (g i)
  let α := descentTrivialization f s hs g P h hRigid
  have hα := sectionTransitions_respect_rigidifications f s hs g P h hRigid
  let γ := glueTrivialization d' hcover _ (sectionTrivializationData d d' σ σ' w D α hα M e)
  refine ⟨⟨L, γ⟩, ?_⟩
  intro i
  apply RigidifiedLineBundleClass.mk_eq_mk_iff.mpr
  let ei := Pseudofunctor.DescentData.isoApp e i
  let ei' := (SheafOfModules.isQuasicoherent (pullback (U i).hom f).ringCatSheaf).ι.mapIso ei
  refine ⟨⟨ei', ?_⟩⟩
  have he : ei'.hom = (e.hom.hom i).hom :=
    congrArg InducedCategory.Hom.hom (Pseudofunctor.DescentData.isoApp_hom e i)
  have hh := pullbackRigidification_glueTrivialization d d' σ σ' w D α hα M e hcover i
  exact (congrArg (fun v ↦ (Scheme.Modules.pullback (σ' i)).map v ≫ (α i).hom) he).trans hh

end Effectivity

section Uniqueness

private def sectionOnChosenOverlap
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    (i j : ι) :
    SectionOnOverlap (d := fun k ↦ baseChangeMap f (g k))
      (fun k ↦ (g k).left) (baseChangeSection f s hs T)
      (fun k ↦ baseChangeSection f s hs (U k)) (i := i) (j := j)
      (Over.chosenPullback f (g i) (g j)) where
  scheme := (pullback (g i) (g j)).left
  sectionMap := baseChangeSection f s hs (pullback (g i) (g j))
  rigid := hRigid.autSubgroup_eq_bot (pullback (g i) (g j))
  first := (pullback.fst (g i) (g j)).left
  second := (pullback.snd (g i) (g j)).left
  condition := congrArg Over.Hom.left (pullback.condition (f := g i) (g := g j))
  first_comm := baseChangeSection_comp_pullback_map f s hs (pullback.fst (g i) (g j))
  second_comm := baseChangeSection_comp_pullback_map f s hs (pullback.snd (g i) (g j))

private theorem amalgamation_unique
    (hcover : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    (L M : bundle f s hs T)
    (h : ∀ i, RigidifiedLineBundleClass.mk (restrict f s hs (g i) L) =
      RigidifiedLineBundleClass.mk (restrict f s hs (g i) M)) :
    RigidifiedLineBundleClass.mk L = RigidifiedLineBundleClass.mk M := by
  let d := fun i ↦ baseChangeMap f (g i)
  let sq : ∀ i j, ChosenPullback (d i) (d j) := fun i j ↦ Over.chosenPullback f (g i) (g j)
  let sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k) :=
    fun i j k ↦ Over.chosenPullback₃ f (g i) (g j) (g k)
  let w := fun i ↦ baseChangeSection_comp_pullback_map f s hs (g i)
  have e (i : ι) : Nonempty (RigidifiedIso (L.pullback (w i)) (M.pullback (w i))) := by
    exact RigidifiedLineBundleClass.mk_eq_mk_iff.mp (h i)
  exact RigidifiedLineBundleClass.mk_eq_mk_of_cover
    d (fun i ↦ (g i).left) (baseChangeSection f s hs T)
    (fun i ↦ baseChangeSection f s hs (U i)) w sq sq₃ (sectionOnChosenOverlap f s hs g hRigid)
    (Over.ofArrows_pullback_map_mem Scheme.fpqcTopology f g hcover) hcover L M
    (fun i ↦ Classical.choice (e i))
end Uniqueness

/-- Compatible classes of rigidified line bundles on an fpqc covering family admit a unique
glued class when rigidified automorphisms are trivial on every base change. -/
theorem existsUnique_rigidifiedLineBundleClass_amalgamation
    (hRigid : HasTrivialRigidifiedAutomorphisms f s hs)
    (hcover : Sieve.ofArrows (fun i ↦ (U i).left) (fun i ↦ (g i).left) ∈
      Scheme.fpqcTopology T.left)
    (hcompat : ∀ (V : Over S) (i j : ι) (a : V ⟶ U i) (b : V ⟶ U j),
      a ≫ g i = b ≫ g j →
        RigidifiedLineBundleClass.mk
          ((P i).pullback (baseChangeSection_comp_pullback_map f s hs a)) =
          RigidifiedLineBundleClass.mk
            ((P j).pullback (baseChangeSection_comp_pullback_map f s hs b))) :
    ∃! x : RigidifiedLineBundleClass (baseChangeSection f s hs T),
      ∀ i, (rigidifiedPicardFunctor f s hs).map (g i).op x =
        RigidifiedLineBundleClass.mk (P i) := by
  obtain ⟨L, hL⟩ := amalgamation_exists f s hs g P hcover hcompat hRigid
  refine ⟨RigidifiedLineBundleClass.mk L, fun i ↦ ?_, ?_⟩
  · exact (rigidifiedPicardFunctor_map_mk f s hs (g i).op L).trans (hL i)
  · intro x hx
    obtain ⟨M, rfl⟩ := RigidifiedLineBundleClass.mk_surjective x
    have hEq (i : ι) : RigidifiedLineBundleClass.mk (restrict f s hs (g i) M) =
        RigidifiedLineBundleClass.mk (restrict f s hs (g i) L) :=
      ((rigidifiedPicardFunctor_map_mk f s hs (g i).op M).symm.trans (hx i)).trans (hL i).symm
    exact amalgamation_unique f s hs g hcover hRigid M L hEq

end RigidifiedPicardDescent

end BaseChange

end

end TauCeti.AlgebraicGeometry
