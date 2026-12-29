/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Rank
public import TauCeti.AlgebraicGeometry.GroupScheme.InvariantDifferentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Base change of invariant differentials

Let `G` be a monoid scheme over `S` and `G'` a monoid scheme over `S'`. Given a cartesian square
with top morphism `p : G'.left ⟶ G.left` and bottom morphism `g : S' ⟶ S` over which the unit
section of `G'` is the base change of the unit section of `G`, the pullback of the invariant
differentials of `G` along `g` is the module of invariant differentials of `G'`.

## Main declarations

* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso`: the base-change isomorphism of
  invariant differentials, with its hom formula
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_hom`.
* `TauCeti.GroupScheme.invariantDifferentialsBundleBaseChangeIso` and
  `TauCeti.GroupScheme.invariantDifferentialsDetBaseChangeIso`: the base-change isomorphisms of
  invariant-differential bundles and of their determinants.
* `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_id` and
  `TauCeti.GroupScheme.invariantDifferentialsBaseChangeIso_comp`: base change of invariant
  differentials is compatible with the identity square and with composition of squares.
* `TauCeti.GroupScheme.rank_invariantDifferentialsBundle_baseChange`: base change preserves the
  rank at corresponding points.

## References

* The Stacks Project, Tag 01V0, base change of relative differentials.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj MonObj

namespace TauCeti.GroupScheme

universe u

noncomputable section

variable {S S' : Scheme.{u}}

/-- Base change of invariant differentials along a cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (Scheme.Modules.pullback g).obj (invariantDifferentials G) ≅ invariantDifferentials G' :=
  (Scheme.Modules.pullback g).mapIso (invariantDifferentialsIso G).symm ≪≫
    (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).app
        G.hom.relativeDifferentials ≪≫
    (Scheme.Modules.pullback η[G'].left).mapIso H.relativeDifferentialsBaseChangeIso ≪≫
    invariantDifferentialsIso G'

/-- On underlying modules, the base-change isomorphism of invariant differentials is the
comparison of composite pullbacks around the square followed by the base change of relative
differentials. -/
theorem invariantDifferentialsBaseChangeIso_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom =
      (Scheme.Modules.pullback g).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq ⟨hunit.symm⟩).hom.app
            G.hom.relativeDifferentials ≫
          (Scheme.Modules.pullback η[G'].left).map H.relativeDifferentialsBaseChangeIso.hom ≫
            (invariantDifferentialsIso G').hom :=
  (rfl)

/-- Base change of invariant differentials along the identity square is the identity pullback
comparison. -/
@[simp]
theorem invariantDifferentialsBaseChangeIso_id (G : Over S) [MonObj G] :
    (invariantDifferentialsBaseChangeIso (𝟙 S) G G (𝟙 G.left)
      IsPullback.of_id_fst (by simp)).hom =
      (Scheme.Modules.pullbackId S).hom.app (invariantDifferentials G) := by
  rw [invariantDifferentialsBaseChangeIso_hom]
  have key : ∀ (sq : CommSq (𝟙 S) (η[G].left) (η[G].left) (𝟙 G.left)),
      (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app
          G.hom.relativeDifferentials =
        (Scheme.Modules.pullbackId S).hom.app
            ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) ≫
          (Scheme.Modules.pullback (η[G].left)).map
            ((Scheme.Modules.pullbackId G.left).inv.app G.hom.relativeDifferentials) := by
    intro sq
    let C : CommSq (η[G].left) (𝟙 S) (𝟙 G.left) (η[G].left) :=
      ⟨by simp⟩
    have hsq : sq = C.flip := Subsingleton.elim _ _
    rw [hsq, ← Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip C
      G.hom.relativeDifferentials]
    exact Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app (η[G].left) (by simp)
      G.hom.relativeDifferentials
  rw [key]
  have hrel : (IsPullback.of_id_fst (f := G.hom)).relativeDifferentialsBaseChangeIso.hom =
      (Scheme.Modules.pullbackId G.left).hom.app G.hom.relativeDifferentials := by
    rw [IsPullback.relativeDifferentialsBaseChangeIso_hom]
    exact CommSq.relativeDifferentialsPullbackHom_id _
  rw [hrel]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  simp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc, (Scheme.Modules.pullbackId S).hom.naturality
    (invariantDifferentialsIso G).inv]
  simp only [CategoryTheory.Functor.id_map]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Base change of invariant differentials is compatible with pasting two unit-compatible
cartesian squares. -/
theorem invariantDifferentialsBaseChangeIso_comp {S'' : Scheme.{u}}
    (g₂ : S'' ⟶ S') (g₁ : S' ⟶ S) (G : Over S) [MonObj G]
    (G' : Over S') [MonObj G'] (G'' : Over S'') [MonObj G'']
    (p₁ : G'.left ⟶ G.left) (H₁ : IsPullback p₁ G'.hom G.hom g₁)
    (hunit₁ : η[G'].left ≫ p₁ = g₁ ≫ η[G].left)
    (p₂ : G''.left ⟶ G'.left) (H₂ : IsPullback p₂ G''.hom G'.hom g₂)
    (hunit₂ : η[G''].left ≫ p₂ = g₂ ≫ η[G'].left) :
    (invariantDifferentialsBaseChangeIso (g₂ ≫ g₁) G G'' (p₂ ≫ p₁)
        (H₂.paste_horiz H₁)
        (by rw [← Category.assoc, hunit₂, Category.assoc, hunit₁, ← Category.assoc])).hom =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map
          (invariantDifferentialsBaseChangeIso g₁ G G' p₁ H₁ hunit₁).hom ≫
        (invariantDifferentialsBaseChangeIso g₂ G' G'' p₂ H₂ hunit₂).hom := by
  simp only [invariantDifferentialsBaseChangeIso_hom,
    IsPullback.relativeDifferentialsBaseChangeIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (Scheme.Modules.pullback g₂)
    (invariantDifferentialsIso G').hom (invariantDifferentialsIso G').inv, Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  have hnat :
      (Scheme.Modules.pullback (g₂ ≫ g₁)).map (invariantDifferentialsIso G).inv ≫
        (Scheme.Modules.pullbackComp g₂ g₁).inv.app
          ((Scheme.Modules.pullback (η[G].left)).obj G.hom.relativeDifferentials) =
      (Scheme.Modules.pullbackComp g₂ g₁).inv.app (invariantDifferentials G) ≫
        (Scheme.Modules.pullback g₂).map ((Scheme.Modules.pullback g₁).map
          (invariantDifferentialsIso G).inv) := by
    simpa only [Functor.comp_map] using
      (Scheme.Modules.pullbackComp g₂ g₁).inv.naturality (invariantDifferentialsIso G).inv
  rw [← reassoc_of% hnat]
  apply (cancel_epi ((Scheme.Modules.pullback (g₂ ≫ g₁)).map
    (invariantDifferentialsIso G).inv)).mpr
  have hH : (H₂.paste_horiz H₁).toCommSq.relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackComp p₂ p₁).inv.app G.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback p₂).map
          H₁.toCommSq.relativeDifferentialsPullbackHom ≫
        H₂.toCommSq.relativeDifferentialsPullbackHom := by
    exact CommSq.relativeDifferentialsPullbackHom_comp H₂.toCommSq H₁.toCommSq
  rw [hH]
  simp only [Functor.map_comp]
  simp only [Category.assoc]
  let C₁ : CommSq g₁ (η[G'].left) (η[G].left) p₁ := ⟨hunit₁.symm⟩
  let C₂ : CommSq g₂ (η[G''].left) (η[G'].left) p₂ := ⟨hunit₂.symm⟩
  have hsq : (⟨(by
      rw [Category.assoc, ← hunit₁, ← Category.assoc, ← hunit₂, Category.assoc])⟩ :
      CommSq (g₂ ≫ g₁) (η[G''].left) (η[G].left) (p₂ ≫ p₁)) =
      C₂.horiz_comp C₁ := Subsingleton.elim _ _
  rw [hsq, reassoc_of% (Scheme.Modules.pullbackCompIsoOfCommSq_horiz_comp_hom_app C₂ C₁
    G.hom.relativeDifferentials)]
  have hnat₂ := (Scheme.Modules.pullbackCompIsoOfCommSq C₂).hom.naturality
    H₁.toCommSq.relativeDifferentialsPullbackHom
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat₂
  rw [reassoc_of% hnat₂]

section

open Scheme.Modules

/-- Naturality of the invariant-differential base-change isomorphism with respect to change of the
monoid scheme. -/
theorem invariantDifferentialsBaseChangeIso_pullbackMap
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (G H : Over S) [MonObj G] [MonObj H] (f : G ⟶ H)
    (hleft : η[G].left ≫ f.left = η[H].left)
    (G' H' : Over S') [MonObj G'] [MonObj H']
    (p : G'.left ⟶ G.left) (Hp : IsPullback p G'.hom G.hom g)
    (hp : η[G'].left ≫ p = g ≫ η[G].left)
    (q : H'.left ⟶ H.left) (Hq : IsPullback q H'.hom H.hom g)
    (hq : η[H'].left ≫ q = g ≫ η[H].left)
    (f' : G' ⟶ H') (hleft' : η[G'].left ≫ f'.left = η[H'].left)
    (hf : p ≫ f.left = f'.left ≫ q) :
    (Scheme.Modules.pullback g).map (pullbackMap G H f hleft) ≫
        (invariantDifferentialsBaseChangeIso g G G' p Hp hp).hom =
      (invariantDifferentialsBaseChangeIso g H H' q Hq hq).hom ≫
        pullbackMap G' H' f' hleft' := by
  simp only [pullbackMap_def, invariantDifferentialsBaseChangeIso_hom,
    IsPullback.relativeDifferentialsBaseChangeIso_hom, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (Scheme.Modules.pullback g)
    (invariantDifferentialsIso G).hom (invariantDifferentialsIso G).inv, Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Category.assoc (invariantDifferentialsIso H').hom,
    Iso.hom_inv_id, Category.id_comp]
  apply (cancel_epi ((Scheme.Modules.pullback g).map (invariantDifferentialsIso H).inv)).mpr
  simp only [← Category.assoc]
  rw [cancel_mono (invariantDifferentialsIso G').hom]
  simp only [Category.assoc, Scheme.Modules.baseChangeHom_def, Functor.map_comp]
  let CG : CommSq g (η[G'].left) (η[G].left) p := ⟨hp.symm⟩
  let M := H.hom.relativeDifferentials
  let α := (Over.hom_commSq G H f).relativeDifferentialsPullbackHom
  let α' := (Over.hom_commSq G' H' f').relativeDifferentialsPullbackHom
  let θ := Hq.toCommSq.relativeDifferentialsPullbackHom
  have hrel := CategoryTheory.CommSq.relativeDifferentialsPullbackHom_baseChange
    Hp.toCommSq Hq.toCommSq hf (Over.hom_commSq G H f) (Over.hom_commSq G' H' f')
  have hnatCmp := (Scheme.Modules.pullbackCompIsoOfCommSq CG).hom.naturality α
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnatCmp
  rw [reassoc_of% hnatCmp, ← Functor.map_comp, hrel, Functor.map_comp]
  have hnat1 := (pullbackCongr hleft').inv.naturality θ
  have hnat2 := (pullbackComp (η[G'].left) f'.left).inv.naturality θ
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat1 hnat2
  rw [reassoc_of% hnat1, reassoc_of% hnat2, ← Functor.map_comp]
  have hsplit : (pullbackComp p f.left).hom.app M ≫
      ((pullbackCongr hf).hom.app M ≫
        (pullbackComp f'.left q).inv.app M ≫
          (Scheme.Modules.pullback f'.left).map θ ≫ α') =
      (pullbackCompIsoOfCommSq (⟨hf⟩ : CommSq p f'.left f.left q)).hom.app M ≫
        ((Scheme.Modules.pullback f'.left).map θ ≫ α') := by
    rw [pullbackCompIsoOfCommSq_hom_app]
    simp only [Category.assoc]
  rw [← Functor.map_comp, hsplit, Functor.map_comp]
  -- Cancel the canonical pullback comparisons around the cube using the existing coherence law.
  -- This is kept inline rather than factored out: the resulting identity is a rearrangement of
  -- `pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app`.
  let qX := η[G].left
  let qX' := η[G'].left
  let qY := η[H].left
  let qY' := η[H'].left
  let fG := f.left
  let fG' := f'.left
  let CH : CommSq g qY' qY q := ⟨hq.symm⟩
  let hfSq : CommSq p fG' fG q := ⟨hf⟩
  let haSq : CommSq qX' g p qX := ⟨hp⟩
  let Nq := (Scheme.Modules.pullback q).obj M
  let Mf := (Scheme.Modules.pullback fG).obj M
  let eQ := pullbackComp qX' fG' ≪≫ pullbackCongr hleft'
  let eR := pullbackComp qX fG ≪≫ pullbackCongr hleft
  let Qrhs := eQ.hom.app Nq
  let QrhsInv := eQ.inv.app Nq
  let q1 := (Scheme.Modules.pullback qX').map ((pullbackCompIsoOfCommSq hfSq).hom.app M)
  let CGhom := (pullbackCompIsoOfCommSq CG).hom.app Mf
  let CGinv := (pullbackCompIsoOfCommSq CG).inv.app Mf
  let R := (Scheme.Modules.pullback g).map (eR.hom.app M)
  let CHhom := (pullbackCompIsoOfCommSq CH).hom.app M
  let P := (Scheme.Modules.pullback g).map (eR.inv.app M)
  have hQ : Qrhs ≫ QrhsInv = 𝟙 _ := Iso.hom_inv_id_app eQ Nq
  have hPR : P ≫ R =
      𝟙 ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback (η[H].left)).obj M)) := by
    rw [show P ≫ R = (Scheme.Modules.pullback g).map (eR.inv.app M ≫ eR.hom.app M) by
      simp only [P, R, ← Functor.map_comp]]
    rw [Iso.inv_hom_id_app]
    simp
  have hcoher :=
    Scheme.Modules.pullback_map_pullbackCompIsoOfCommSq_hom_app_comp_pullbackComp_hom_app
      q hleft' hleft haSq hfSq CH M
  have hflip : (pullbackCompIsoOfCommSq haSq).hom.app Mf = CGinv := by
    have hEq : haSq = CG.flip := Subsingleton.elim _ _
    rw [hEq, ← pullbackCompIsoOfCommSq_inv_app_eq_flip CG]
  rw [hflip] at hcoher
  have hcoher' : q1 ≫ Qrhs = CGinv ≫ R ≫ CHhom := by
    simpa only [q1, Qrhs, CGinv, R, CHhom, eQ, eR, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app] using hcoher
  have hCG : CGhom ≫ CGinv =
      𝟙 ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback fG ⋙ Scheme.Modules.pullback qX).obj M)) := by
    simpa only [CGhom, CGinv, Functor.comp_obj, Mf] using
      Iso.hom_inv_id_app (pullbackCompIsoOfCommSq CG) Mf
  have hq1 : q1 = CGinv ≫ R ≫ CHhom ≫ QrhsInv := by
    calc
      q1 = (q1 ≫ Qrhs) ≫ QrhsInv := by
            rw [Category.assoc, hQ]; exact (Category.comp_id q1).symm
      _ = (CGinv ≫ R ≫ CHhom) ≫ QrhsInv := by rw [hcoher']
      _ = CGinv ≫ R ≫ CHhom ≫ QrhsInv := by simp only [Category.assoc]
  have hS : (P ≫ CGhom) ≫ q1 = CHhom ≫ QrhsInv := by
    rw [hq1]
    calc
      (P ≫ CGhom) ≫ (CGinv ≫ R ≫ CHhom ≫ QrhsInv)
        = (P ≫ (CGhom ≫ CGinv)) ≫ R ≫ CHhom ≫ QrhsInv := by simp only [Category.assoc]
      _ = (P ≫ 𝟙 _) ≫ R ≫ CHhom ≫ QrhsInv := by rw [hCG]
      _ = P ≫ R ≫ CHhom ≫ QrhsInv := by rw [Category.comp_id]
      _ = (P ≫ R) ≫ (CHhom ≫ QrhsInv) := by simp only [Category.assoc]
      _ = CHhom ≫ QrhsInv := by rw [hPR, Category.id_comp]
  have goal : ((P ≫ CGhom) ≫ q1) ≫
      (Scheme.Modules.pullback qX').map ((Scheme.Modules.pullback fG').map θ ≫ α') =
      (CHhom ≫ QrhsInv) ≫
        (Scheme.Modules.pullback qX').map ((Scheme.Modules.pullback fG').map θ ≫ α') := by
    rw [hS]
  simpa only [qX, qX', qY, qY', fG, fG', P, CGhom, q1, CHhom, QrhsInv, Qrhs, R, CG, CH, hfSq,
    eQ, eR, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp,
    Mf, Nq, M, Category.assoc] using goal

end

/-- The base change of the invariant-differential bundle of a smooth monoid scheme along a
cartesian square respecting the unit sections. -/
noncomputable def invariantDifferentialsBundleBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
        (invariantDifferentialsBundle G) ≅
      invariantDifferentialsBundle G' := by
  letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  let eModule :
      ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback g).obj
          (invariantDifferentialsBundle G)).obj ≅
        (invariantDifferentialsBundle G').obj :=
    eqToIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
        (invariantDifferentialsBundle G)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≪≫
      invariantDifferentialsBaseChangeIso g G G' p H hunit ≪≫
      eqToIso (invariantDifferentialsBundle_obj G').symm
  exact ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree S') eModule

/-- On underlying modules, the base-change isomorphism of invariant-differential bundles is the
base-change isomorphism of invariant differentials. -/
theorem invariantDifferentialsBundleBaseChangeIso_hom_hom
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit).hom.hom =
      eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj g
          (invariantDifferentialsBundle G)) ≫
        eqToHom (congrArg (Scheme.Modules.pullback g).obj (invariantDifferentialsBundle_obj G)) ≫
        (invariantDifferentialsBaseChangeIso g G G' p H hunit).hom ≫
        eqToHom (invariantDifferentialsBundle_obj G').symm :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

/-- Base change of invariant-differential bundles preserves rank at corresponding points. -/
theorem rank_invariantDifferentialsBundle_baseChange
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) (s : S') :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (invariantDifferentialsBundle G').rank s =
      (invariantDifferentialsBundle G).rank (g s) := by
  let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
  rw [← TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_pullback_apply g
    (invariantDifferentialsBundle G) s]
  exact (congrArg (fun r => r s)
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)))).symm

/-- The base change of the determinant of the invariant-differential bundle along a cartesian
square of smooth monoid schemes respecting the unit sections. -/
noncomputable def invariantDifferentialsDetBaseChangeIso
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det
          (invariantDifferentialsBundle G)) ≅
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.det (invariantDifferentialsBundle G') :=
  by
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
      (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit)

/-- `invariantDifferentialsDetBaseChangeIso` is the determinant pullback comparison applied to
the base-change comparison of invariant-differential bundles. -/
theorem invariantDifferentialsDetBaseChangeIso_def
    (g : S' ⟶ S) (G : Over S) [MonObj G] [Smooth G.hom]
    (G' : Over S') [MonObj G']
    (p : G'.left ⟶ G.left) (H : IsPullback p G'.hom G.hom g)
    (hunit : η[G'].left ≫ p = g ≫ η[G].left) :
    letI : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    invariantDifferentialsDetBaseChangeIso g G G' p H hunit =
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDetIsoOfIso g
        (invariantDifferentialsBundleBaseChangeIso g G G' p H hunit) :=
  by
    let _ : Smooth G'.hom := MorphismProperty.of_isPullback (P := @Smooth) H inferInstance
    rfl

end

end TauCeti.GroupScheme
