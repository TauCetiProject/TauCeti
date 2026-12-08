/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Prestack

/-!
# Extension of compatible transformations to the change-of-band prestack

Let `F` be a gerbe banded by a sheaf of abelian groups `A`, let `φ : A ⟶ B` be a homomorphism of
sheaves of abelian groups, and let `G` be a prestack with a `B`-banding `bG`. This file proves the
universal property of the change-of-band prestack `changeBandPrestack` before stackification.

Every strong transformation `ψ : F ⟶ G` compatible with `φ` extends to a band-preserving
transformation `changeBandLift ψ` out of the change-of-band prestack, restricting to `ψ` along
`toChangeBandPrestack` (`toChangeBandPrestackCompChangeBandLiftIso`). An arrow `z` of the
changed-band fibre is locally a translate `a • p` of an arrow `p` of `F`, because `F` is a gerbe
and the coefficients act simply transitively; the extension `changeBandLiftHom ψ z` is glued in
the prestack `G` from the translates `a • ψ p`, which agree on overlaps by compatibility of `ψ`
with `φ`.

The extension is unique: a band-preserving transformation `θ` out of the change-of-band prestack
is `changeBandLiftHom` of its restriction on arrows
(`changeBandLiftHom_toChangeBandPrestack_comp`). Hence, when `G` has groupoid fibres, every
modification between the restrictions to `F` of band-preserving transformations extends
(`changeBandPrestackHomMk`).

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.AbelianBanding`:

* `changeBandLiftHom`: the extension of `ψ` on arrows, with `map_changeBandLiftHom`,
  `changeBandLiftHom_eq`, `changeBandLiftHom_smul` and `changeBandLiftHom_pullbackHom`.
* `changeBandLift`: the extension of `ψ` as a strong transformation, with
  `toChangeBandPrestackCompChangeBandLiftIso` and `bandPreserving_changeBandLift`.
* `changeBandLiftHom_toChangeBandPrestack_comp`: uniqueness of the extension.
* `changeBandPrestackHomMk`: the extension of modifications.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Theorem 31.7.
-/

public noncomputable section

universe w v u v' u'

open CategoryTheory Opposite Bicategory Pseudofunctor.LocallyDiscreteOpToCat
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

section homAct

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{w}}

/-- A transformation compatible with `φ` carries the action of a coefficient `a` on a local
morphism to the action of `φ a` on its image. -/
lemma BandCompatible.mapPullHom_homAct {bF : F.AbelianBanding J A} (bG : G.AbelianBanding J B)
    (φ : A ⟶ B) (η : StrongTrans F G) [BandCompatible φ bF bG η]
    ⦃X₁ X₂ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃Y : C⦄
    ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄
    (m : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (a : Multiplicative (A.obj.obj (op Y))) :
    η.mapPullHom (bF.homAct m a) =
      bG.homAct (η.mapPullHom m) (.ofAdd (φ.hom.app (op Y) a.toAdd)) := by
  rw [StrongTrans.mapPullHom_def, StrongTrans.mapPullHom_def, AbelianBanding.homAct_def,
    AbelianBanding.homAct_def, Functor.map_comp, BandCompatible.map_mulEquiv_hom bG φ η]
  simp only [Category.assoc]
  congr 2
  exact bG.mulEquiv_hom_comp ((Cat.Hom.toNatIso (η.naturality f₂.op.toLoc)).app M₂) _

end homAct

namespace AbelianBanding

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} {A B : Sheaf J AddCommGrpCat.{v'}}
  (b : F.AbelianBanding J A) [F.IsGerbe J] (φ : A ⟶ B)
  [∀ U : C, HasWeakSheafify (J.over U) (Type v')]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type v')]

namespace ChangeBandFiber

variable {b φ}

/-- The pullback along a composite `g ≫ f = gf` of an arrow of the changed-band fibre is its
iterated pullback, up to the images of the composition isomorphisms of `F`. -/
lemma pullbackHom_eq_pullbackHom_pullbackHom {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    pullbackHom gf z = (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc g.op.toLoc
        gf.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app x.obj) ≫
      pullbackHom g (pullbackHom f z) ≫ (b.toChangeBandFiber φ).map ((F.mapComp' f.op.toLoc
        g.op.toLoc gf.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app y.obj) := by
  have e := (pullbackComp b φ f g gf h).hom.naturality z
  simp only [Functor.comp_map, pullback_map, pullbackComp_hom_app] at e
  exact ((Iso.eq_comp_inv ((b.toChangeBandFiber φ).mapIso ((Cat.Hom.toNatIso
    (F.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← h]; rfl))).app y.obj))).2 e).trans
      (Category.assoc _ _ _)

/-- An arrow of the changed-band fibre is a translate of the image of any parallel arrow of `F`. -/
lemma exists_smul_eq {U : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) (p : x.obj ⟶ y.obj) :
    ∃ a : Multiplicative (B.obj.obj (op U)), a • (b.toChangeBandFiber φ).map p = z :=
  MulAction.exists_smul_eq (Multiplicative (B.obj.obj (op U)))
    ((b.toChangeBandFiber φ).map p : x ⟶ y) z

/-- A translate `a • p` of the image of an arrow `p` of `F` restricts along `g` to the translate
of the image of the restriction of `p` by the restriction of `a`. -/
lemma pullbackHom_eq_smul_pullHom {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (gf : W ⟶ U)
    (h : g ≫ f = gf) {x y : b.ChangeBandFiber φ U} (z : x ⟶ y)
    (p : (F.map f.op.toLoc).toFunctor.obj x.obj ⟶ (F.map f.op.toLoc).toFunctor.obj y.obj)
    (a : Multiplicative (B.obj.obj (op V)))
    (hz : pullbackHom f z = a • (b.toChangeBandFiber φ).map p) :
    pullbackHom gf z = Multiplicative.ofAdd (B.obj.map g.op a.toAdd) •
      (b.toChangeBandFiber φ).map (pullHom p g gf gf h h) := by
  refine (pullbackHom_eq_pullbackHom_pullbackHom f g gf h z).trans ?_
  refine (congrArg (fun t ↦ _ ≫ t ≫ _) ((congrArg (pullbackHom g) hz).trans
    ((pullbackHom_smul g a _).trans (congrArg _ (pullbackHom_toChangeBandFiber_map g p))))).trans ?_
  refine ((congrArg (_ ≫ ·) (changeBandFiber_smul_comp b φ _ _ _)).trans
    (changeBandFiber_comp_smul b φ _ _ _)).trans ?_
  exact congrArg (_ • ·) (((b.toChangeBandFiber φ).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((b.toChangeBandFiber φ).map_comp _ _))).symm

end ChangeBandFiber

open ChangeBandFiber

variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}} (bG : G.AbelianBanding J B)
  [G.IsPrestack J] (ψ : F ⟶ G) [BandCompatible φ b bG ψ]

omit [G.IsPrestack J] in
include b in
/-- Two representatives `a • p` and `a' • p'` of the same arrow of the changed-band fibre have
the same image under a transformation compatible with `φ`. -/
private lemma homAct_mapPullHom_eq {U V : C} (f : V ⟶ U) {x y : F.obj (.mk (op U))}
    {p p' : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj y}
    {a a' : Multiplicative (B.obj.obj (op V))}
    (h : a • (b.toChangeBandFiber φ).map p = a' • (b.toChangeBandFiber φ).map p') :
    bG.homAct (ψ.mapPullHom p) a = bG.homAct (ψ.mapPullHom p') a' := by
  have hp : p' = b.homAct p (b.difference (asIso p) (asIso p')) :=
    (b.homAct_difference_asIso p p').symm
  rw [hp, toChangeBandFiber_map_homAct, smul_smul] at h
  have ha := changeBandFiber_smul_left_injective b φ _ h
  rw [hp, BandCompatible.mapPullHom_homAct bG φ ψ, ← homAct_mul]
  exact congrArg _ ha

private lemma exists_changeBandLiftHom {U : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    ∃ t : (ψ.app (.mk (op U))).toFunctor.obj x.obj ⟶ (ψ.app (.mk (op U))).toFunctor.obj y.obj,
      ∀ ⦃V : C⦄ (f : V ⟶ U)
        (p : (F.map f.op.toLoc).toFunctor.obj x.obj ⟶ (F.map f.op.toLoc).toFunctor.obj y.obj)
        (a : Multiplicative (B.obj.obj (op V))),
        pullbackHom f z = a • (b.toChangeBandFiber φ).map p →
          (G.map f.op.toLoc).toFunctor.map t = bG.homAct (ψ.mapPullHom p) a := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  choose a ha using fun ⦃V : C⦄ (f : V ⟶ U) (hf : R f) ↦
    exists_smul_eq (b := b) (φ := φ) (pullbackHom f z) (hne f hf).some
  obtain ⟨t, ht⟩ := IsPrestack.exists_map_eq (F := G) hR
    (fun T g hg ↦ bG.homAct (ψ.mapPullHom (hne g hg).some) (a g hg))
    fun T g hg T' h g' hg' e ↦ by
      rw [bG.pullHom_homAct, ← ψ.mapPullHom_pullHom]
      apply homAct_mapPullHom_eq b φ bG ψ g'
      rw [ha g' hg']
      exact (pullbackHom_eq_smul_pullHom g h g' e z _ _ (ha g hg).symm).symm
  refine ⟨t, fun V f p c hpc ↦ IsPrestack.hom_ext (J.pullback_stable f hR) fun W g hg ↦ ?_⟩
  have e : pullHom ((G.map f.op.toLoc).toFunctor.map t) g (g ≫ f) (g ≫ f) rfl rfl =
      pullHom (bG.homAct (ψ.mapPullHom p) c) g (g ≫ f) (g ≫ f) rfl rfl := by
    rw [pullHom_map, ht (g ≫ f) hg, bG.pullHom_homAct, ← ψ.mapPullHom_pullHom]
    apply homAct_mapPullHom_eq b φ bG ψ (g ≫ f)
    rw [ha (g ≫ f) hg]
    exact pullbackHom_eq_smul_pullHom f g (g ≫ f) rfl z p c hpc
  rw [map_eq_pullHom _ g (g ≫ f) (g ≫ f) rfl rfl, e, ← map_eq_pullHom]

/-- The extension of a transformation `ψ : F ⟶ G` compatible with `φ` to an arrow `z` of the
changed-band fibre: the arrow of the prestack `G` glued from the translates `a • ψ p` of the
images of the local representatives `a • p` of `z`. -/
def changeBandLiftHom {U : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    (ψ.app (.mk (op U))).toFunctor.obj x.obj ⟶ (ψ.app (.mk (op U))).toFunctor.obj y.obj :=
  (exists_changeBandLiftHom b φ bG ψ z).choose

/-- The pullback of `changeBandLiftHom ψ z` along `f` is `a • ψ p` for every local representative
`a • p` of `z` over `f`. -/
lemma map_changeBandLiftHom {U V : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) (f : V ⟶ U)
    (p : (F.map f.op.toLoc).toFunctor.obj x.obj ⟶ (F.map f.op.toLoc).toFunctor.obj y.obj)
    (a : Multiplicative (B.obj.obj (op V)))
    (h : pullbackHom f z = a • (b.toChangeBandFiber φ).map p) :
    (G.map f.op.toLoc).toFunctor.map (b.changeBandLiftHom φ bG ψ z) =
      bG.homAct (ψ.mapPullHom p) a :=
  (exists_changeBandLiftHom b φ bG ψ z).choose_spec f p a h

/-- `changeBandLiftHom ψ z` is the only arrow whose pullbacks along the arrows of a covering sieve
are the translates `a • ψ p` of the images of local representatives `a • p` of `z`. -/
lemma changeBandLiftHom_eq {U : C} {x y : b.ChangeBandFiber φ U} {z : x ⟶ y}
    {t : (ψ.app (.mk (op U))).toFunctor.obj x.obj ⟶ (ψ.app (.mk (op U))).toFunctor.obj y.obj}
    {R : Sieve U} (hR : R ∈ J U)
    (h : ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ (p : (F.map f.op.toLoc).toFunctor.obj x.obj ⟶ (F.map f.op.toLoc).toFunctor.obj y.obj)
        (a : Multiplicative (B.obj.obj (op V))),
        pullbackHom f z = a • (b.toChangeBandFiber φ).map p ∧
          (G.map f.op.toLoc).toFunctor.map t = bG.homAct (ψ.mapPullHom p) a) :
    b.changeBandLiftHom φ bG ψ z = t :=
  IsPrestack.hom_ext hR fun _ f hf ↦
    let ⟨p, a, hp, ht⟩ := h f hf
    (b.map_changeBandLiftHom φ bG ψ z f p a hp).trans ht.symm

/-- On the translate `a • p` of the image of an arrow `p` of `F`, the extension is `a • ψ p`. -/
lemma changeBandLiftHom_smul_map {U : C} {x y : F.obj (.mk (op U))} (p : x ⟶ y)
    (a : Multiplicative (B.obj.obj (op U))) :
    b.changeBandLiftHom φ bG ψ (a • (b.toChangeBandFiber φ).map p) =
      bG.homAct ((ψ.app (.mk (op U))).toFunctor.map p) a :=
  changeBandLiftHom_eq b φ bG ψ (J.top_mem U) fun _ f _ ↦
    ⟨(F.map f.op.toLoc).toFunctor.map p, .ofAdd (B.obj.map f.op a.toAdd),
      (pullbackHom_smul f a _).trans (congrArg _ (pullbackHom_toChangeBandFiber_map f p)),
      (bG.map_homAct f _ a).trans (congrArg (bG.homAct · _) (ψ.mapPullHom_map p f).symm)⟩

/-- On images of arrows of `F`, the extension is `ψ`. -/
@[simp]
lemma changeBandLiftHom_map {U : C} {x y : F.obj (.mk (op U))} (p : x ⟶ y) :
    b.changeBandLiftHom φ bG ψ ((b.toChangeBandFiber φ).map p) =
      (ψ.app (.mk (op U))).toFunctor.map p := by
  simpa using b.changeBandLiftHom_smul_map φ bG ψ p 1

@[simp]
lemma changeBandLiftHom_id {U : C} (x : b.ChangeBandFiber φ U) :
    b.changeBandLiftHom φ bG ψ (𝟙 x) = 𝟙 _ :=
  (congrArg (b.changeBandLiftHom φ bG ψ) ((b.toChangeBandFiber φ).map_id x.obj).symm).trans
    ((b.changeBandLiftHom_map φ bG ψ (𝟙 x.obj)).trans (Functor.map_id _ _))

/-- The extension carries the translation by a coefficient to the band action of `G`. -/
lemma changeBandLiftHom_smul {U : C} {x y : b.ChangeBandFiber φ U}
    (a : Multiplicative (B.obj.obj (op U))) (z : x ⟶ y) :
    b.changeBandLiftHom φ bG ψ (a • z) = bG.homAct (b.changeBandLiftHom φ bG ψ z) a := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  refine changeBandLiftHom_eq b φ bG ψ hR fun V f hf ↦ ?_
  obtain ⟨c, hc⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom f z) (hne f hf).some
  refine ⟨(hne f hf).some, .ofAdd (B.obj.map f.op a.toAdd) * c, ?_, ?_⟩
  · rw [pullbackHom_smul, ← hc, mul_smul]
    rfl
  · rw [bG.map_homAct, b.map_changeBandLiftHom φ bG ψ z f _ c hc.symm, ← homAct_mul]

@[reassoc]
lemma changeBandLiftHom_comp {U : C} {x y z : b.ChangeBandFiber φ U} (s : x ⟶ y) (t : y ⟶ z) :
    b.changeBandLiftHom φ bG ψ (s ≫ t) =
      b.changeBandLiftHom φ bG ψ s ≫ b.changeBandLiftHom φ bG ψ t := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  obtain ⟨R', hR', hne'⟩ := IsGerbe.exists_covering_hom (J := J) y.obj z.obj
  refine changeBandLiftHom_eq b φ bG ψ (J.intersection_covering hR hR') fun V f ⟨hf, hf'⟩ ↦ ?_
  let p := (hne f hf).some
  let q := (hne' f hf').some
  obtain ⟨c, hc⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom f s) p
  obtain ⟨c', hc'⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom f t) q
  refine ⟨p ≫ q, c * c', ?_, ?_⟩
  · rw [pullbackHom_comp, ← hc, ← hc']
    exact (changeBandFiber_smul_comp_smul b φ _ _ _ _).trans
      (congrArg _ ((b.toChangeBandFiber φ).map_comp p q).symm)
  · have : IsIso (ψ.mapPullHom q) := by
      rw [StrongTrans.mapPullHom_def]
      infer_instance
    rw [Functor.map_comp, b.map_changeBandLiftHom φ bG ψ s f p c hc.symm,
      b.map_changeBandLiftHom φ bG ψ t f q c' hc'.symm, ψ.mapPullHom_comp,
      bG.comp_homAct, ← asIso_hom (ψ.mapPullHom q), bG.homAct_comp_hom, ← homAct_mul,
      mul_comm, asIso_hom]

/-- The extension commutes with pullback along `q : V ⟶ U`, through the naturality isomorphisms
of `ψ`. -/
lemma changeBandLiftHom_pullbackHom {U V : C} (q : V ⟶ U) {x y : b.ChangeBandFiber φ U}
    (z : x ⟶ y) :
    b.changeBandLiftHom φ bG ψ (pullbackHom q z) =
      (ψ.naturalityObjIso q.op.toLoc x.obj).hom ≫
        (G.map q.op.toLoc).toFunctor.map (b.changeBandLiftHom φ bG ψ z) ≫
          (ψ.naturalityObjIso q.op.toLoc y.obj).inv := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  refine changeBandLiftHom_eq b φ bG ψ (J.pullback_stable q hR) fun W g hg ↦ ?_
  let p := (hne (g ≫ q) hg).some
  obtain ⟨c, hc⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom (g ≫ q) z) p
  let e := F.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc (by rw [op_comp]; rfl)
  refine ⟨e.inv.toNatTrans.app x.obj ≫ p ≫ e.hom.toNatTrans.app y.obj, c, ?_, ?_⟩
  · let Ex := (b.toChangeBandFiber φ).mapIso ((Cat.Hom.toNatIso e).app x.obj)
    let Ey := (b.toChangeBandFiber φ).mapIso ((Cat.Hom.toNatIso e).app y.obj)
    have h1 : pullbackHom (g ≫ q) z = Ex.hom ≫ pullbackHom g (pullbackHom q z) ≫ Ey.inv :=
      pullbackHom_eq_pullbackHom_pullbackHom q g (g ≫ q) rfl z
    have h2 : pullbackHom g (pullbackHom q z) = Ex.inv ≫ pullbackHom (g ≫ q) z ≫ Ey.hom :=
      ((Iso.comp_inv_eq Ey).1 ((Iso.inv_comp_eq Ex).2 h1).symm).trans (Category.assoc _ _ _)
    rw [h2, ← hc]
    exact ((congrArg (_ ≫ ·) (changeBandFiber_smul_comp b φ _ _ _)).trans
      (changeBandFiber_comp_smul b φ _ _ _)).trans (congrArg (_ • ·)
        (((b.toChangeBandFiber φ).map_comp _ _).trans
          (congrArg (_ ≫ ·) ((b.toChangeBandFiber φ).map_comp _ _))).symm)
  · have key {X₀ X₁ X₂ X₃ X₄ X₅ : (G.obj (.mk (op W)))} (u₁ : X₀ ⟶ X₁) (u₂ : X₁ ⟶ X₂)
        (m : X₂ ⟶ X₃) (i₁ : X₃ ≅ X₄) (i₂ : X₄ ≅ X₅) :
        u₁ ≫ u₂ ≫ bG.homAct m c ≫ i₁.hom ≫ i₂.hom =
          bG.homAct (u₁ ≫ u₂ ≫ m ≫ i₁.hom ≫ i₂.hom) c := by
      rw [← Iso.trans_hom, bG.homAct_comp_hom, bG.comp_homAct, bG.comp_homAct, Iso.trans_hom]
    rw [Functor.map_comp, Functor.map_comp, map_eq_pullHom ((G.map q.op.toLoc).toFunctor.map
      (b.changeBandLiftHom φ bG ψ z)) g (g ≫ q) (g ≫ q) rfl rfl, pullHom_map,
      b.map_changeBandLiftHom φ bG ψ z (g ≫ q) p c hc.symm, ψ.mapPullHom_comp,
      ψ.mapPullHom_comp, ψ.mapPullHom_mapComp'_inv q g (g ≫ q) rfl,
      ψ.mapPullHom_mapComp'_hom q g (g ≫ q) rfl]
    simp only [Category.assoc, StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_inv]
    exact key _ _ _ ((Cat.Hom.toNatIso (G.mapComp' q.op.toLoc g.op.toLoc (g ≫ q).op.toLoc
      (by rw [op_comp]; rfl))).app _)
        ((G.map g.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (ψ.naturality q.op.toLoc)).app y.obj).symm)

variable (U : C) in
/-- The functor between the fibres over `U` underlying `changeBandLift`: it is `ψ` on objects
and `changeBandLiftHom` on arrows. -/
-- The body is exposed so that the functor is `ψ` on objects by definition.
@[expose] def changeBandLiftFunctor : b.ChangeBandFiber φ U ⥤ G.obj (.mk (op U)) where
  obj x := (ψ.app (.mk (op U))).toFunctor.obj x.obj
  map z := b.changeBandLiftHom φ bG ψ z
  map_id := b.changeBandLiftHom_id φ bG ψ
  map_comp := b.changeBandLiftHom_comp φ bG ψ

@[simp]
lemma changeBandLiftFunctor_obj {U : C} (x : b.ChangeBandFiber φ U) :
    (b.changeBandLiftFunctor φ bG ψ U).obj x = (ψ.app (.mk (op U))).toFunctor.obj x.obj := (rfl)

@[simp]
lemma changeBandLiftFunctor_map {U : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    (b.changeBandLiftFunctor φ bG ψ U).map z = b.changeBandLiftHom φ bG ψ z := (rfl)

/-- The functors `changeBandLiftFunctor` commute with the pullback functors, through the
naturality isomorphisms of `ψ`. -/
def changeBandLiftNatIso {U V : C} (q : V ⟶ U) :
    pullback b φ q ⋙ b.changeBandLiftFunctor φ bG ψ V ≅
      b.changeBandLiftFunctor φ bG ψ U ⋙ (G.map q.op.toLoc).toFunctor :=
  NatIso.ofComponents (fun x ↦ (Cat.Hom.toNatIso (ψ.naturality q.op.toLoc)).app x.obj)
    fun {x y} z ↦ by
      have h := b.changeBandLiftHom_pullbackHom φ bG ψ q z
      simp only [StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_inv] at h
      refine (congrArg (· ≫ (ψ.naturality q.op.toLoc).hom.toNatTrans.app y.obj) h).trans ?_
      simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      exact congrArg _ (Category.comp_id _)

@[simp]
lemma changeBandLiftNatIso_hom_app {U V : C} (q : V ⟶ U) (x : b.ChangeBandFiber φ U) :
    (b.changeBandLiftNatIso φ bG ψ q).hom.app x =
      (ψ.naturality q.op.toLoc).hom.toNatTrans.app x.obj := (rfl)

@[simp]
lemma changeBandLiftNatIso_inv_app {U V : C} (q : V ⟶ U) (x : b.ChangeBandFiber φ U) :
    (b.changeBandLiftNatIso φ bG ψ q).inv.app x =
      (ψ.naturality q.op.toLoc).inv.toNatTrans.app x.obj := (rfl)

/-- **The extension of a compatible transformation to the change-of-band prestack.** A strong
transformation `ψ : F ⟶ G` into a `B`-banded prestack that is compatible with `φ : A ⟶ B` extends
to `changeBandPrestack φ ⟶ G`: it is `ψ` on objects, with the naturality isomorphisms of `ψ`, and
it sends an arrow that is locally `a • p` for arrows `p` of `F` to the arrow glued from the
`a • ψ p`. -/
-- The body is exposed so that the components are `changeBandLiftFunctor` by definition.
@[expose] def changeBandLift : b.changeBandPrestack φ ⟶ G where
  app a := (b.changeBandLiftFunctor φ bG ψ a.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (b.changeBandLiftNatIso φ bG ψ f.as.unop)
  naturality_naturality η :=
    Pseudofunctor.naturality_naturality_of_locallyDiscrete (b.changeBandPrestack φ) G
      (fun a ↦ (b.changeBandLiftFunctor φ bG ψ a.as.unop).toCatHom)
      (fun f ↦ Cat.Hom.isoMk (b.changeBandLiftNatIso φ bG ψ f.as.unop)) η
  -- The unit and composition isomorphisms of the change-of-band prestack are the images of those
  -- of `F`, so the two conditions are those of `ψ`.
  naturality_id a :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_leftUnitor_hom_comp_rightUnitor_inv _ _ _ fun x ↦ by
      have h := StrongTrans.naturality_id'_hom_app_comp_mapId'_hom_app ψ (𝟙 a) rfl x.obj
      rw [mapId'_eq_mapId G] at h
      exact h.trans ((congrArg (b.changeBandLiftHom φ bG ψ)
        (b.changeBandPrestack_mapId_hom_toNatTrans_app φ a x)).trans
          (b.changeBandLiftHom_map φ bG ψ _)).symm
  naturality_comp {a c d} f g :=
    Cat.comp_whiskerLeft_eq_whiskerRight_comp_associators _ _ _ _ _ fun x ↦ by
      have h := congrArg
        (· ≫ (G.mapComp f g).hom.toNatTrans.app ((ψ.app a).toFunctor.obj x.obj))
          (StrongTrans.naturality_comp_hom_app ψ f g x.obj)
      simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] at h
      have e := b.changeBandPrestack_mapComp'_hom_toNatTrans_app φ f g (f ≫ g) rfl x
      simp only [mapComp'_eq_mapComp] at e
      exact h.trans <| congr (congrArg _ ((congrArg (b.changeBandLiftHom φ bG ψ) e).trans
        (b.changeBandLiftHom_map φ bG ψ _)).symm) (congrArg _ (Category.comp_id _))

/-- The components of `changeBandLift ψ` are the functors `changeBandLiftFunctor`. -/
@[simp]
lemma changeBandLift_app_toFunctor (a : LocallyDiscrete Cᵒᵖ) :
    ((b.changeBandLift φ bG ψ).app a).toFunctor = b.changeBandLiftFunctor φ bG ψ a.as.unop :=
  (rfl)

/-- The naturality isomorphisms of `changeBandLift ψ` are those of `ψ`. -/
@[simp]
lemma changeBandLift_naturality_hom_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : b.ChangeBandFiber φ a.as.unop) :
    ((b.changeBandLift φ bG ψ).naturality f).hom.toNatTrans.app x =
      (ψ.naturality f).hom.toNatTrans.app x.obj := (rfl)

/-- The inverse naturality isomorphisms of `changeBandLift ψ` are those of `ψ`. -/
@[simp]
lemma changeBandLift_naturality_inv_toNatTrans_app {a c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ c)
    (x : b.ChangeBandFiber φ a.as.unop) :
    ((b.changeBandLift φ bG ψ).naturality f).inv.toNatTrans.app x =
      (ψ.naturality f).inv.toNatTrans.app x.obj := (rfl)

/-- The extension `changeBandLift ψ` restricts to `ψ` along `toChangeBandPrestack`, through
identities on objects. -/
def toChangeBandPrestackCompChangeBandLiftIso :
    b.toChangeBandPrestack φ ≫ b.changeBandLift φ bG ψ ≅ ψ :=
  StrongTrans.isoMk
    (fun a ↦ Cat.Hom.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun p ↦
      (Category.comp_id _).trans ((b.changeBandLiftHom_map φ bG ψ p).trans
        (Category.id_comp _).symm)))
    fun {a c} f ↦ Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
      -- The naturality isomorphisms of `toChangeBandPrestack` are identities, so those of the
      -- composite are the naturality isomorphisms of `ψ`.
      have h := StrongTrans.comp_naturality_hom_app (b.toChangeBandPrestack φ)
        (b.changeBandLift φ bG ψ) f x
      rw [toChangeBandPrestack_naturality_hom_toNatTrans_app] at h
      have e : _ = (ψ.naturality f).hom.toNatTrans.app x :=
        h.trans ((congr (congrArg _ ((b.changeBandLiftFunctor φ bG ψ c.as.unop).map_id _))
          (b.changeBandLift_naturality_hom_toNatTrans_app φ bG ψ f ⟨x⟩)).trans
            (Category.id_comp _))
      exact (Category.id_comp _).trans (e.symm.trans
        ((congrArg _ ((G.map f).toFunctor.map_id _)).trans (Category.comp_id _)).symm)

@[simp]
lemma toChangeBandPrestackCompChangeBandLiftIso_hom_as_app_toNatTrans_app
    (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a) :
    ((b.toChangeBandPrestackCompChangeBandLiftIso φ bG ψ).hom.as.app a).toNatTrans.app x =
      𝟙 _ := (rfl)

@[simp]
lemma toChangeBandPrestackCompChangeBandLiftIso_inv_as_app_toNatTrans_app
    (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a) :
    ((b.toChangeBandPrestackCompChangeBandLiftIso φ bG ψ).inv.as.app a).toNatTrans.app x =
      𝟙 _ := (rfl)

/-- The band automorphism of a coefficient `a` is the translate of the identity by `a`, as an
arrow of the change-of-band prestack. -/
lemma changeBandPrestackBanding_mulEquiv_asIso_hom {U : C} (x : b.ChangeBandFiber φ U)
    (a : Multiplicative (B.obj.obj (op U))) :
    ((b.changeBandPrestackBanding φ).mulEquiv U x a).asIso.hom = a • 𝟙 x :=
  (congrArg (fun e ↦ (e a).asIso.hom) (b.changeBandPrestackBanding_mulEquiv φ U x)).trans
    (b.changeBandFiberAutEquiv_apply_asIso_hom φ x a)

/-- The translate `a • s` of an arrow of the change-of-band prestack is the action of `a` for the
induced banding. -/
lemma changeBandPrestackBanding_homAct {U : C} {x y : b.ChangeBandFiber φ U} (s : x ⟶ y)
    (a : Multiplicative (B.obj.obj (op U))) :
    (b.changeBandPrestackBanding φ).homAct s a = a • s := by
  erw [homAct_def, b.changeBandPrestackBanding_mulEquiv_asIso_hom φ y a]
  exact (changeBandFiber_comp_smul b φ a s (𝟙 y)).trans (congrArg (a • ·) (Category.comp_id s))

/-- The extension `changeBandLift ψ` carries the induced banding of the change-of-band prestack
to the banding of `G`. -/
instance bandPreserving_changeBandLift :
    BandPreserving (b.changeBandPrestackBanding φ) bG (b.changeBandLift φ bG ψ) :=
  (bandCompatible_id_iff _).1 <| (bandCompatible_iff_map_mulEquiv_hom _ _ _).2 fun U x a ↦ by
    refine (congrArg ((b.changeBandLift φ bG ψ).app (.mk (op U))).toFunctor.map
      (b.changeBandPrestackBanding_mulEquiv_asIso_hom φ x a)).trans ?_
    refine (b.changeBandLiftHom_smul φ bG ψ a (𝟙 x)).trans ?_
    refine (congrArg (bG.homAct · a) (b.changeBandLiftHom_id φ bG ψ x)).trans ?_
    rw [homAct_def, Category.id_comp]
    simp
    rfl

/-- `changeBandLiftHom` is natural in modifications `Γ : ψ ⟶ ψ'` into a prestack with groupoid
fibres. -/
@[reassoc]
lemma changeBandLiftHom_comp_app [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] {ψ' : F ⟶ G}
    [BandCompatible φ b bG ψ'] (Γ : ψ ⟶ ψ') {U : C} {x y : b.ChangeBandFiber φ U} (z : x ⟶ y) :
    b.changeBandLiftHom φ bG ψ z ≫ (Γ.as.app (.mk (op U))).toNatTrans.app y.obj =
      (Γ.as.app (.mk (op U))).toNatTrans.app x.obj ≫ b.changeBandLiftHom φ bG ψ' z := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  refine IsPrestack.hom_ext hR fun V f hf ↦ ?_
  obtain ⟨c, hc⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom f z) (hne f hf).some
  rw [Functor.map_comp, Functor.map_comp, b.map_changeBandLiftHom φ bG ψ z f _ c hc.symm,
    b.map_changeBandLiftHom φ bG ψ' z f _ c hc.symm, bG.comp_homAct,
    ← asIso_hom ((G.map f.op.toLoc).toFunctor.map ((Γ.as.app (.mk (op U))).toNatTrans.app y.obj)),
    bG.homAct_comp_hom, asIso_hom, StrongTrans.map_app_comp_mapPullHom]

variable {bG} in
/-- The composite of `toChangeBandPrestack` with a band-preserving transformation is compatible
with `φ`. -/
instance bandCompatible_toChangeBandPrestack_comp (θ : b.changeBandPrestack φ ⟶ G)
    [BandPreserving (b.changeBandPrestackBanding φ) bG θ] :
    BandCompatible φ b bG (b.toChangeBandPrestack φ ≫ θ) := by
  simpa using BandCompatible.comp (b.changeBandPrestackBanding φ) φ (𝟙 B)
    (b.toChangeBandPrestack φ) θ

/-- **Uniqueness of the extension**: a band-preserving transformation `θ` out of the
change-of-band prestack is determined on arrows by its restriction to `F`, through
`changeBandLiftHom`. -/
lemma changeBandLiftHom_toChangeBandPrestack_comp (θ : b.changeBandPrestack φ ⟶ G)
    [BandPreserving (b.changeBandPrestackBanding φ) bG θ] {U : C} {x y : b.ChangeBandFiber φ U}
    (z : x ⟶ y) :
    b.changeBandLiftHom φ bG (b.toChangeBandPrestack φ ≫ θ) z =
      (θ.app (.mk (op U))).toFunctor.map z := by
  obtain ⟨R, hR, hne⟩ := IsGerbe.exists_covering_hom (J := J) x.obj y.obj
  refine changeBandLiftHom_eq b φ bG _ hR fun V f hf ↦ ?_
  obtain ⟨c, hc⟩ := exists_smul_eq (b := b) (φ := φ) (pullbackHom f z) (hne f hf).some
  refine ⟨_, c, hc.symm, ?_⟩
  have e : (b.toChangeBandPrestack φ).mapPullHom (hne f hf).some =
      (b.toChangeBandFiber φ).map (hne f hf).some := by
    simp only [StrongTrans.mapPullHom_def, toChangeBandPrestack_naturality_hom_toNatTrans_app,
      toChangeBandPrestack_naturality_inv_toNatTrans_app]
    erw [Category.id_comp, Category.comp_id]
    rfl
  have h := (BandCompatible.mapPullHom_homAct (bF := b.changeBandPrestackBanding φ) bG (𝟙 B) θ
    ((b.toChangeBandFiber φ).map (hne f hf).some) c).symm
  have hcoef : (Multiplicative.ofAdd ((𝟙 B : B ⟶ B).hom.app (op V) c.toAdd)) = c := by simp
  rw [hcoef] at h
  rw [StrongTrans.comp_mapPullHom, e]
  refine (StrongTrans.mapPullHom_map θ z f).symm.trans ?_
  refine (congrArg (fun t ↦ θ.mapPullHom t) hc.symm).trans ?_
  exact (congrArg (fun t ↦ θ.mapPullHom t)
    (b.changeBandPrestackBanding_homAct φ _ c).symm).trans h.symm

section Modification

variable [∀ U : C, IsGroupoid (G.obj (.mk (op U)))] {bG} {θ θ' : b.changeBandPrestack φ ⟶ G}
  [BandPreserving (b.changeBandPrestackBanding φ) bG θ]
  [BandPreserving (b.changeBandPrestackBanding φ) bG θ']

variable (bG) in
/-- **Extension of modifications** along `toChangeBandPrestack`: a modification between the
restrictions to `F` of band-preserving transformations `θ θ'` out of the change-of-band prestack,
into a prestack with groupoid fibres, extends to a modification `θ ⟶ θ'` with the same
components. -/
-- The body is exposed so that the components are those of `Γ` by definition.
@[expose] def changeBandPrestackHomMk
    (Γ : b.toChangeBandPrestack φ ≫ θ ⟶ b.toChangeBandPrestack φ ≫ θ') : θ ⟶ θ' where
  as :=
    { app a := ⟨{ app x := (Γ.as.app a).toNatTrans.app x.obj
                  naturality x y z :=
                    (congrArg (· ≫ _)
                      (b.changeBandLiftHom_toChangeBandPrestack_comp φ bG θ z).symm).trans
                      ((b.changeBandLiftHom_comp_app φ bG _ Γ z).trans (congrArg (_ ≫ ·)
                        (b.changeBandLiftHom_toChangeBandPrestack_comp φ bG θ' z))) }⟩
      naturality f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun x ↦ by
        -- The naturality isomorphisms of `toChangeBandPrestack` are identities, so the condition
        -- is the one for `Γ`.
        have h := StrongTrans.app_comp_naturalityObjIso_hom Γ f x.obj
        simp only [StrongTrans.naturalityObjIso_hom, StrongTrans.comp_naturality_hom_app,
          toChangeBandPrestack_naturality_hom_toNatTrans_app] at h
        erw [Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp] at h
        exact h }


end Modification

end AbelianBanding

end CategoryTheory.Pseudofunctor
