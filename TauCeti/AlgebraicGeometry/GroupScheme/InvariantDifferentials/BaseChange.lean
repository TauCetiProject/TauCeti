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

/-- The canonical map on relative differentials of a morphism of schemes is compatible with base
change along a morphism of the total spaces. -/
private lemma relativeDifferentialsPullbackHom_baseChange
    {S S' : Scheme.{u}} {g : S' ⟶ S}
    (G H : Over S) (G' H' : Over S') (f : G ⟶ H) (f' : G' ⟶ H')
    (p : G'.left ⟶ G.left) (Hp : IsPullback p G'.hom G.hom g)
    (q : H'.left ⟶ H.left) (Hq : IsPullback q H'.hom H.hom g)
    (hf : p ≫ f.left = f'.left ≫ q) :
    (Scheme.Modules.pullbackComp p f.left).inv.app H.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback p).map
          (Over.hom_commSq G H f).relativeDifferentialsPullbackHom ≫
        Hp.toCommSq.relativeDifferentialsPullbackHom =
      (Scheme.Modules.pullbackCongr hf).hom.app H.hom.relativeDifferentials ≫
        (Scheme.Modules.pullbackComp f'.left q).inv.app H.hom.relativeDifferentials ≫
        (Scheme.Modules.pullback f'.left).map
          Hq.toCommSq.relativeDifferentialsPullbackHom ≫
        (Over.hom_commSq G' H' f').relativeDifferentialsPullbackHom := by
  let sqL : CommSq (p ≫ f.left) G'.hom H.hom g :=
    Hp.toCommSq.horiz_comp (Over.hom_commSq G H f)
  let sqR : CommSq (f'.left ≫ q) G'.hom H.hom g :=
    (Over.hom_commSq G' H' f').horiz_comp Hq.toCommSq
  have hL := CommSq.relativeDifferentialsPullbackHom_comp
    (sq₁ := Hp.toCommSq) (sq₂ := Over.hom_commSq G H f)
  have hR := CommSq.relativeDifferentialsPullbackHom_comp
    (sq₁ := Over.hom_commSq G' H' f') (sq₂ := Hq.toCommSq)
  have hc := CommSq.relativeDifferentialsPullbackHom_congr
    (sq₁ := sqL) (sq₂ := sqR) hf
  rw [← hL]
  change sqL.relativeDifferentialsPullbackHom = _
  rw [← hc]
  rw [← hR]
  rfl

section

open Scheme.Modules

/-- Pulling back the comparison of a commutative square along its base map commutes with the
base-change comparison of the pulled-back module. -/
private lemma pullbackCompIsoOfCommSq_baseChange_hom_comp
    {S S' X X' Y : Scheme.{u}} {g : S' ⟶ S}
    {qX : S ⟶ X} {qX' : S' ⟶ X'} {p : X' ⟶ X}
    (hp : qX' ≫ p = g ≫ qX)
    {qY : S ⟶ Y} {f : X ⟶ Y} (hleft : qX ≫ f = qY)
    {M : Y.Modules} :
    let CG : CommSq g qX' qX p := ⟨hp.symm⟩
    let e : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback qY).obj M) ⟶
        (Scheme.Modules.pullback qX').obj ((Scheme.Modules.pullback (p ≫ f)).obj M) :=
      (pullbackComp g qY).hom.app M ≫
        (pullbackCongr (by rw [← Category.assoc, hp, Category.assoc, hleft] :
          g ≫ qY = qX' ≫ (p ≫ f))).hom.app M ≫
        (pullbackComp qX' (p ≫ f)).inv.app M
    (Scheme.Modules.pullback g).map ((pullbackCongr hleft).inv.app M) ≫
        (Scheme.Modules.pullback g).map ((pullbackComp qX f).inv.app M) ≫
        (pullbackCompIsoOfCommSq CG).hom.app ((Scheme.Modules.pullback f).obj M) ≫
        (Scheme.Modules.pullback qX').map ((pullbackComp p f).hom.app M) =
      e := by
  intro CG e
  dsimp only [e, CG]
  simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app qX' p f M]
  simp only [← Category.assoc]
  rw [cancel_mono ((pullbackComp qX' (p ≫ f)).inv.app M)]
  simp only [Category.assoc]
  have hstep := pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    g qX f (k := qX' ≫ p) (by rw [hp]) M
  rw [← reassoc_of% hstep]
  simp only [Iso.inv_hom_id_app_assoc]
  have hinv : (pullbackCongr hleft).inv = (pullbackCongr hleft.symm).hom := by
    simp [pullbackCongr]
  rw [hinv]
  simp only [← Category.assoc]
  rw [pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app g
    (a := qY) (b := qX ≫ f) (p := hleft.symm) M]
  simp [pullbackCongr]

/-- The two pullback comparisons around a compatible pair of base-change squares agree. -/
private lemma pullbackCongr_baseChange_prefix
    {S S' X X' Y Y' : Scheme.{u}} {g : S' ⟶ S}
    {qX : S ⟶ X} {qX' : S' ⟶ X'} {p : X' ⟶ X}
    (hp : qX' ≫ p = g ≫ qX)
    {qY : S ⟶ Y} {qY' : S' ⟶ Y'} {q : Y' ⟶ Y}
    (hq : qY' ≫ q = g ≫ qY)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : p ≫ f = f' ≫ q)
    (hleft : qX ≫ f = qY) (hleft' : qX' ≫ f' = qY')
    {M : Y.Modules} :
    (pullbackCongr (by rw [← Category.assoc, hp, Category.assoc, hleft] :
        g ≫ qY = qX' ≫ (p ≫ f))).hom.app M ≫
      (pullbackComp qX' (p ≫ f)).inv.app M ≫
      (Scheme.Modules.pullback qX').map ((pullbackCongr hf).hom.app M) ≫
      (Scheme.Modules.pullback qX').map ((pullbackComp f' q).inv.app M) =
    (pullbackCongr hq.symm).hom.app M ≫
      (pullbackComp qY' q).inv.app M ≫
      (pullbackCongr hleft').inv.app ((Scheme.Modules.pullback q).obj M) ≫
      (pullbackComp qX' f').inv.app ((Scheme.Modules.pullback q).obj M) := by
  rw [reassoc_of% (pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app qX' hf M)]
  rw [pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app qX' f' q M]
  simp only [← Category.assoc]
  rw [cancel_mono ((pullbackComp qX' f').inv.app ((Scheme.Modules.pullback q).obj M))]
  simp only [Category.assoc]
  have hR := pullbackCongr_hom_app_comp_pullbackComp_hom_app (p := hleft') (f := q) M
  let J := (pullbackCongr hleft').hom.app ((Scheme.Modules.pullback q).obj M) ≫
    (pullbackComp qY' q).hom.app M
  apply (cancel_mono J).mp
  dsimp only [J]
  conv_lhs => rw [hR]
  simp only [← Category.assoc]
  simp only [Iso.inv_hom_id_app, Category.comp_id, Category.assoc]
  simp [pullbackCongr, eqToHom_trans]

/-- Base change along the base maps is compatible with pulling back a morphism on the total
spaces around a compatible pair of squares. -/
private lemma pullbackCompIsoOfCommSq_baseChange_hom_comp_map
    {S S' X X' Y Y' : Scheme.{u}} {g : S' ⟶ S}
    {qX : S ⟶ X} {qX' : S' ⟶ X'} {p : X' ⟶ X}
    (hp : qX' ≫ p = g ≫ qX)
    {qY : S ⟶ Y} {qY' : S' ⟶ Y'} {q : Y' ⟶ Y}
    (hq : qY' ≫ q = g ≫ qY)
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : p ≫ f = f' ≫ q)
    (hleft : qX ≫ f = qY) (hleft' : qX' ≫ f' = qY')
    {M : Y.Modules} {M' : Y'.Modules} (θ : (Scheme.Modules.pullback q).obj M ⟶ M') :
    let CH : CommSq g qY' qY q := ⟨hq.symm⟩
    let e : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback qY).obj M) ⟶
        (Scheme.Modules.pullback qX').obj ((Scheme.Modules.pullback (p ≫ f)).obj M) :=
      (pullbackComp g qY).hom.app M ≫
        (pullbackCongr (by rw [← Category.assoc, hp, Category.assoc, hleft] :
          g ≫ qY = qX' ≫ (p ≫ f))).hom.app M ≫
        (pullbackComp qX' (p ≫ f)).inv.app M
    (pullbackCompIsoOfCommSq CH).hom.app M ≫
      (Scheme.Modules.pullback qY').map θ ≫
      (pullbackCongr hleft').inv.app M' ≫
      (pullbackComp qX' f').inv.app M' =
    e ≫ (Scheme.Modules.pullback qX').map
      ((pullbackCongr hf).hom.app M ≫
        (pullbackComp f' q).inv.app M ≫
        (Scheme.Modules.pullback f').map θ) := by
  intro CH e
  dsimp only [e, CH]
  simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc]
  apply (cancel_epi ((pullbackComp g qY).hom.app M)).mpr
  have hnat1 : (Scheme.Modules.pullback qY').map θ ≫ (pullbackCongr hleft').inv.app M' =
      (pullbackCongr hleft').inv.app ((Scheme.Modules.pullback q).obj M) ≫
        (Scheme.Modules.pullback (qX' ≫ f')).map θ :=
    (pullbackCongr hleft').inv.naturality θ
  have hnat2 : (Scheme.Modules.pullback (qX' ≫ f')).map θ ≫ (pullbackComp qX' f').inv.app M' =
      (pullbackComp qX' f').inv.app ((Scheme.Modules.pullback q).obj M) ≫
        (Scheme.Modules.pullback qX').map ((Scheme.Modules.pullback f').map θ) :=
    (pullbackComp qX' f').inv.naturality θ
  rw [reassoc_of% hnat1]
  rw [hnat2]
  rw [Functor.map_comp, Functor.map_comp]
  rw [← reassoc_of% (pullbackCongr_baseChange_prefix hp hq hf hleft hleft' (M := M))]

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
  simp only [Category.assoc]
  simp only [Scheme.Modules.baseChangeHom_def, Functor.map_comp]
  let CG : CommSq g (η[G'].left) (η[G].left) p := ⟨hp.symm⟩
  let M := H.hom.relativeDifferentials
  let α := (Over.hom_commSq G H f).relativeDifferentialsPullbackHom
  let α' := (Over.hom_commSq G' H' f').relativeDifferentialsPullbackHom
  let σ := Hp.toCommSq.relativeDifferentialsPullbackHom
  let θ := Hq.toCommSq.relativeDifferentialsPullbackHom
  have hrel := relativeDifferentialsPullbackHom_baseChange
    (S := S) (S' := S') (g := g) G H G' H' f f' p Hp q Hq hf
  have hnatCmp := (Scheme.Modules.pullbackCompIsoOfCommSq CG).hom.naturality α
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnatCmp
  simp only [Category.assoc]
  rw [reassoc_of% hnatCmp]
  rw [← Functor.map_comp]
  have hrel' : (Scheme.Modules.pullback p).map α ≫ σ =
      (Scheme.Modules.pullbackComp p f.left).hom.app M ≫
        ((Scheme.Modules.pullbackCongr hf).hom.app M ≫
          (Scheme.Modules.pullbackComp f'.left q).inv.app M ≫
          (Scheme.Modules.pullback f'.left).map θ ≫ α') := by
    calc (Scheme.Modules.pullback p).map α ≫ σ
        = (Scheme.Modules.pullbackComp p f.left).hom.app M ≫
            ((Scheme.Modules.pullbackComp p f.left).inv.app M ≫
              (Scheme.Modules.pullback p).map α ≫ σ) := by
            simp only [Iso.hom_inv_id_app_assoc]
      _ = _ := by rw [hrel]
  rw [hrel', Functor.map_comp]
  rw [reassoc_of% (pullbackCompIsoOfCommSq_baseChange_hom_comp
    (S := S) (S' := S') (g := g) (qX := η[G].left) (qX' := η[G'].left)
    (p := p) (qY := η[H].left) (f := f.left) hp hleft (M := M))]
  rw [reassoc_of% (pullbackCompIsoOfCommSq_baseChange_hom_comp_map
    (S := S) (S' := S') (g := g) (qX := η[G].left) (qX' := η[G'].left)
    (p := p) (qY := η[H].left) (qY' := η[H'].left) (q := q)
    (f := f.left) (f' := f'.left) hp hq hf hleft hleft' (M := M) (θ := θ))]
  simp only [Functor.map_comp, Category.assoc]
  rfl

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
