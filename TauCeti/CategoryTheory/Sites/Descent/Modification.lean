/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Restriction
public import TauCeti.CategoryTheory.Sites.Descent.Gerbe.LocalCovers
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-!
# The sheaf of modifications between strong transformations

Let `X Y : F ⟶ G` be strong transformations between pseudofunctors
`LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat`. They restrict to every slice of the site, and a modification between
two such restrictions restricts further along the arrows of the site. Restriction respects
identities and composites both of arrows and of modifications, so the modifications between the
slice restrictions of `X` and `Y` form a presheaf. If `G` is a prestack this is a sheaf: the
components of compatible local modifications glue by descent of morphisms in `G`. No object of `F`
is chosen.

If `G` is a prestack and every object of `F` is locally isomorphic to a pullback of an object `x`
over a terminal site object, a modification is determined by its component at `x`.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.StrongTrans`:

* `over`: the restriction of a strong transformation to a slice site.
* `overComponent`: the component of a modification on the slice over `U` at an arrow `T ⟶ U`, with
  `overComponent_id`, `overComponent_comp`, `overComponent_restrictModification`,
  `restrictionIso_hom_overComponent` and `pullHom_overComponent`.
* `restrictModification`: restriction of a modification on a slice along an arrow, with
  `restrictModification_id` and `restrictModification_comp` for the arrow, and
  `restrictModification_id_modification` and `restrictModification_comp_modification` for the
  modification.
* `modificationPresheaf`: the presheaf of modifications between the slice restrictions, with
  restriction maps `modificationPresheaf_map`.
* `isSheaf_modificationPresheaf` and `modificationSheaf`: the sheaf of modifications into a
  prestack.
* `hom_ext_of_isomCover`: a modification into a prestack is determined by its component at an
  object to whose pullbacks all objects of the source are locally isomorphic.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Remark 31.5
-/

public section

universe v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

open LocallyDiscreteOpToCat BandedMorphism

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- The restriction of a strong transformation to the slice site over `U`. Its component at
`T : Over U` is the component of the original transformation at `T.left`. -/
abbrev over (X : F ⟶ G) (U : C) : F.over U ⟶ G.over U :=
  (Over.forget U).op.toPseudofunctor.whiskerLeft X

variable {X Y Z : F ⟶ G}

/-- The component of a modification on the slice over `U` at an arrow `s : T ⟶ U`, as a natural
transformation between the components of the original transformations at `T`. -/
def overComponent {U T : C} (m : over X U ⟶ over Y U) (s : T ⟶ U) :
    (X.app (.mk (op T))).toFunctor ⟶ (Y.app (.mk (op T))).toFunctor :=
  (m.as.app (.mk (op (Over.mk s)))).toNatTrans

/-- The components of a modification on a slice are its values `overComponent`. -/
lemma overComponent_def {U T : C} (m : over X U ⟶ over Y U) (s : T ⟶ U) :
    overComponent m s = (m.as.app (.mk (op (Over.mk s)))).toNatTrans :=
  (rfl)

/-- Modifications on a slice are determined by their components at the arrows to its base. -/
lemma over_hom_ext {U : C} {m n : over X U ⟶ over Y U}
    (h : ∀ ⦃T : C⦄ (s : T ⟶ U), overComponent m s = overComponent n s) : m = n :=
  homCategory.ext fun T ↦ Cat.Hom₂.ext (h T.as.unop.hom)

/-- The components of the identity modification on a slice are identities. -/
@[simp]
lemma overComponent_id {U T : C} (s : T ⟶ U) : overComponent (𝟙 (over X U)) s = 𝟙 _ :=
  (rfl)

/-- The components of a vertical composite of modifications on a slice are the composites of the
components. -/
@[simp]
lemma overComponent_comp {U T : C} (m : over X U ⟶ over Y U) (n : over Y U ⟶ over Z U)
    (s : T ⟶ U) : overComponent (m ≫ n) s = overComponent m s ≫ overComponent n s :=
  (rfl)

/-- The components of a modification on a slice at `s` and at `g ≫ s` correspond under the
restriction comparisons along `g`. -/
@[reassoc]
lemma restrictionIso_hom_overComponent {U T W : C} (m : over X U ⟶ over Y U) (s : T ⟶ U)
    (g : W ⟶ T) (z : F.obj (.mk (op T))) :
    (G.map g.op.toLoc).toFunctor.map ((overComponent m s).app z) ≫
        (restrictionIso g Y z).hom =
      (restrictionIso g X z).hom ≫
        (overComponent m (g ≫ s)).app ((F.map g.op.toLoc).toFunctor.obj z) := by
  let r : Over.mk (g ≫ s) ⟶ Over.mk s := Over.homMk g
  -- Regard `z` as an object of the restricted pseudofunctor, so that the comparisons rewrite.
  let z' : (F.over U).obj (.mk (op (Over.mk s))) := z
  have h := restrictionIso_hom_modification r m z'
  rw [restrictionIso_hom r, restrictionIso_hom r] at h
  rw [restrictionIso_hom, restrictionIso_hom]
  exact h

/-- Pulling back the component of a modification at the base of a slice, conjugated by the
restriction comparisons, gives the conjugated component at the arrow of the pullback. -/
lemma pullHom_overComponent {U V W : C} (x : F.obj (.mk (op U))) (f : V ⟶ U) (g : W ⟶ V)
    (m : over X V ⟶ over Y V) (gf : W ⟶ U) (hgf : g ≫ f = gf) :
    pullHom ((restrictionIso f X x).hom ≫
        (overComponent m (𝟙 V)).app ((F.map f.op.toLoc).toFunctor.obj x) ≫
          (restrictionIso f Y x).inv) g gf gf hgf hgf =
      (restrictionIso gf X x).hom ≫
        (overComponent m g).app ((F.map gf.op.toLoc).toFunctor.obj x) ≫
          (restrictionIso gf Y x).inv := by
  subst gf
  let z := (F.map f.op.toLoc).toFunctor.obj x
  let c := F.compIso f.op g.op (g ≫ f).op op_comp.symm x
  let mV := (overComponent m (𝟙 V)).app z
  have hn : (G.map g.op.toLoc).toFunctor.map mV ≫ (restrictionIso g Y z).hom =
      (restrictionIso g X z).hom ≫
        (overComponent m g).app ((F.map g.op.toLoc).toFunctor.obj z) := by
    simpa only [Category.comp_id] using restrictionIso_hom_overComponent m (𝟙 V) g z
  have hp :
      pullHom ((restrictionIso f X x).hom ≫ mV ≫ (restrictionIso f Y x).inv)
          g (g ≫ f) (g ≫ f) =
        (restrictionIso (g ≫ f) X x).hom ≫
          (X.app (.mk (op W))).toFunctor.map c.hom ≫
          (restrictionIso g X z).inv ≫ (G.map g.op.toLoc).toFunctor.map mV ≫
          (restrictionIso g Y z).hom ≫
          (Y.app (.mk (op W))).toFunctor.map c.inv ≫
          (restrictionIso (g ≫ f) Y x).inv := by
    simpa only [restrictionIso_hom, restrictionIso_inv, StrongTrans.naturalityObjIso_hom,
      StrongTrans.naturalityObjIso_inv] using
      StrongTrans.pullHom_naturalityObjIso X Y f g x mV
  rw [hp, reassoc_of% hn]
  simp only [Iso.inv_hom_id_assoc]
  rw [(overComponent m g).naturality_assoc c.hom]
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp]

/-- Restriction of a modification on a slice site along an arrow of the original site. -/
def restrictModification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U) :
    over X V ⟶ over Y V :=
  let n := (Pseudofunctor.precomp Cat.{v', u'} (Over.map f).op.toPseudofunctor).map₂ m
  -- The two iterated restrictions have the same components and naturality cells as
  -- the direct restrictions, via Over.mapForget_eq.
  ⟨{app a := n.as.app a, naturality g := n.as.naturality g}⟩

@[simp]
lemma restrictModification_app {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (T : Over V) :
    (restrictModification f m).as.app (.mk (op T)) =
      m.as.app (.mk (op ((Over.map f).obj T))) :=
  (rfl)

/-- The component at `s` of the restriction along `f` is the component at `s ≫ f`. -/
@[simp]
lemma overComponent_restrictModification {U V T : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (s : T ⟶ V) : overComponent (restrictModification f m) s = overComponent m (s ≫ f) :=
  (rfl)

@[simp]
lemma restrictModification_id {U : C} (m : over X U ⟶ over Y U) :
    restrictModification (𝟙 U) m = m :=
  over_hom_ext fun T s ↦ by rw [overComponent_restrictModification, Category.comp_id]

@[simp]
lemma restrictModification_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : over X U ⟶ over Y U) :
    restrictModification (g ≫ f) m = restrictModification g (restrictModification f m) :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, Category.assoc]

/-- Restriction along an arrow preserves identity modifications. -/
@[simp]
lemma restrictModification_id_modification {U V : C} (f : V ⟶ U) :
    restrictModification f (𝟙 (over X U)) = 𝟙 (over X V) :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, overComponent_id]

/-- Restriction along an arrow preserves vertical composites of modifications. -/
@[simp]
lemma restrictModification_comp_modification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (n : over Y U ⟶ over Z U) :
    restrictModification f (m ≫ n) = restrictModification f m ≫ restrictModification f n :=
  over_hom_ext fun T s ↦ by simp only [overComponent_restrictModification, overComponent_comp]

variable (X Y) in
/-- The presheaf on the site whose value over `U` is the type of modifications of the restrictions
of `X` and `Y` to the slice site over `U`. Its objects reduce to modification types. -/
@[expose] def modificationPresheaf : Cᵒᵖ ⥤ Type (max u v u' v') where
  obj U := over X U.unop ⟶ over Y U.unop
  map f := TypeCat.ofHom (restrictModification f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_id m
  map_comp f g := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_comp f.unop g.unop m

/-- The restriction maps of the presheaf of modifications are `restrictModification`. -/
@[simp]
lemma modificationPresheaf_map {U V : Cᵒᵖ} (f : U ⟶ V) (m : over X U.unop ⟶ over Y U.unop) :
    (modificationPresheaf X Y).map f m = restrictModification f.unop m :=
  (rfl)

/-! ### Descent of modifications -/

section Descent

variable {U : C} {R : Sieve U} (m : ∀ ⦃V : C⦄ (p : V ⟶ U), R p → (over X V ⟶ over Y V))
  (hm : ∀ ⦃V W : C⦄ (h : W ⟶ V) (p : V ⟶ U) (q : W ⟶ U) (hp : R p) (hq : R q), h ≫ p = q →
    m q hq = restrictModification h (m p hp))
  [G.IsPrestack J] (hR : R ∈ J U)

include hm hR in
-- The components of the local modifications at the pullbacks of an object glue in the target.
private lemma exists_glueComponent {T : C} (s : T ⟶ U) (z : F.obj (.mk (op T))) :
    ∃ q : (X.app (.mk (op T))).toFunctor.obj z ⟶ (Y.app (.mk (op T))).toFunctor.obj z,
      ∀ ⦃W : C⦄ (g : W ⟶ T) (hg : R (g ≫ s)),
        (G.map g.op.toLoc).toFunctor.map q =
          (restrictionIso g X z).hom ≫
            (overComponent (m (g ≫ s) hg) (𝟙 W)).app ((F.map g.op.toLoc).toFunctor.obj z) ≫
              (restrictionIso g Y z).inv := by
  refine IsPrestack.exists_map_eq (J.pullback_stable s hR)
    (fun W g hg ↦ (restrictionIso g X z).hom ≫
      (overComponent (m (g ≫ s) hg) (𝟙 W)).app ((F.map g.op.toLoc).toFunctor.obj z) ≫
        (restrictionIso g Y z).inv) fun W g hg W' h g' hg' e ↦ ?_
  rw [pullHom_overComponent, hm h (g ≫ s) (g' ≫ s) hg hg' (by rw [← e, Category.assoc]),
    overComponent_restrictModification, Category.id_comp]

-- The glued component at the object `z` over `s`.
private noncomputable def glueComponent {T : C} (s : T ⟶ U) (z : F.obj (.mk (op T))) :
    (X.app (.mk (op T))).toFunctor.obj z ⟶ (Y.app (.mk (op T))).toFunctor.obj z :=
  (exists_glueComponent m hm hR s z).choose

private lemma map_glueComponent {T W : C} (s : T ⟶ U) (z : F.obj (.mk (op T))) (g : W ⟶ T)
    (hg : R (g ≫ s)) :
    (G.map g.op.toLoc).toFunctor.map (glueComponent m hm hR s z) =
      (restrictionIso g X z).hom ≫
        (overComponent (m (g ≫ s) hg) (𝟙 W)).app ((F.map g.op.toLoc).toFunctor.obj z) ≫
          (restrictionIso g Y z).inv :=
  (exists_glueComponent m hm hR s z).choose_spec g hg

private lemma glueComponent_naturality {T : C} (s : T ⟶ U) {y z : F.obj (.mk (op T))}
    (a : y ⟶ z) :
    (X.app (.mk (op T))).toFunctor.map a ≫ glueComponent m hm hR s z =
      glueComponent m hm hR s y ≫ (Y.app (.mk (op T))).toFunctor.map a := by
  refine IsPrestack.hom_ext (J.pullback_stable s hR) fun W g hg ↦ ?_
  rw [Functor.map_comp, Functor.map_comp, map_glueComponent m hm hR s z g hg,
    map_glueComponent m hm hR s y g hg, restrictionIso_hom_naturality_assoc,
    ← cancel_mono (restrictionIso g Y z).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, restrictionIso_hom_naturality,
    Iso.inv_hom_id_assoc, NatTrans.naturality]

private lemma glueComponent_restrictionIso {T T' : C} (k : T' ⟶ T) (s : T ⟶ U) (s' : T' ⟶ U)
    (hs : k ≫ s = s') (z : F.obj (.mk (op T))) :
    (G.map k.op.toLoc).toFunctor.map (glueComponent m hm hR s z) ≫
        (restrictionIso k Y z).hom =
      (restrictionIso k X z).hom ≫
        glueComponent m hm hR s' ((F.map k.op.toLoc).toFunctor.obj z) := by
  subst s'
  refine IsPrestack.hom_ext (J.pullback_stable (k ≫ s) hR) fun W g hg ↦ ?_
  have hg' : R ((g ≫ k) ≫ s) := by rwa [Category.assoc]
  have hq := map_glueComponent m hm hR s z (g ≫ k) hg'
  simp only [Category.assoc g k s] at hq
  let n := overComponent (m (g ≫ k ≫ s) hg) (𝟙 W)
  have hX := restrictionIso_comp_hom_comp_map_mapComp'_hom k g X z
  have hY := restrictionIso_comp_hom_comp_map_mapComp'_hom k g Y z
  have hc := (G.mapComp' k.op.toLoc g.op.toLoc (g ≫ k).op.toLoc).hom.toNatTrans.naturality
    (glueComponent m hm hR s z)
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hc
  rw [Functor.map_comp, Functor.map_comp, map_glueComponent m hm hR (k ≫ s) _ g hg,
    ← cancel_epi ((G.mapComp' k.op.toLoc g.op.toLoc (g ≫ k).op.toLoc).hom.toNatTrans.app _),
    ← cancel_mono (restrictionIso g Y ((F.map k.op.toLoc).toFunctor.obj z)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← reassoc_of% hc, ← hY, hq, ← reassoc_of% hX]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg _ (n.naturality _).symm

-- The same compatibility, in the form of the modification condition.
private lemma glueComponent_naturality_hom {T T' : C} (k : T' ⟶ T) (s : T ⟶ U) (s' : T' ⟶ U)
    (hs : k ≫ s = s') (z : F.obj (.mk (op T))) :
    glueComponent m hm hR s' ((F.map k.op.toLoc).toFunctor.obj z) ≫
        (Y.naturality k.op.toLoc).hom.toNatTrans.app z =
      (X.naturality k.op.toLoc).hom.toNatTrans.app z ≫
        (G.map k.op.toLoc).toFunctor.map (glueComponent m hm hR s z) := by
  rw [← restrictionIso_inv, ← restrictionIso_inv, Iso.comp_inv_eq, Category.assoc,
    glueComponent_restrictionIso m hm hR k s s' hs z, Iso.inv_hom_id_assoc]

-- The glued components form a modification on the slice.
private noncomputable def glueModification : over X U ⟶ over Y U :=
  ⟨{
    app a := ⟨{ app z := glueComponent m hm hR a.as.unop.hom z
                naturality _ _ a := glueComponent_naturality m hm hR _ a }⟩
    naturality {a b} f := Cat.whiskerLeft_comp_eq_comp_whiskerRight _ _ _ _ fun z ↦
      glueComponent_naturality_hom m hm hR f.as.unop.left a.as.unop.hom b.as.unop.hom
        (Over.w f.as.unop) z }⟩

private lemma overComponent_glueModification {T : C} (s : T ⟶ U) (z : F.obj (.mk (op T))) :
    (overComponent (glueModification m hm hR) s).app z = glueComponent m hm hR s z :=
  -- Both sides are the component given in the definition of `glueModification`.
  rfl

private lemma restrictModification_glueModification {V : C} (p : V ⟶ U) (hp : R p) :
    restrictModification p (glueModification m hm hR) = m p hp := by
  refine over_hom_ext fun T s ↦ NatTrans.ext (funext fun z ↦ ?_)
  refine IsPrestack.hom_ext (J.top_mem T) fun W g _ ↦ ?_
  have hg : R (g ≫ s ≫ p) := R.downward_closed (R.downward_closed hp s) g
  rw [overComponent_restrictModification, overComponent_glueModification,
    map_glueComponent m hm hR (s ≫ p) z g hg, hm (g ≫ s) p _ hp hg (Category.assoc _ _ _),
    overComponent_restrictModification, Category.id_comp,
    ← restrictionIso_hom_overComponent_assoc, Iso.hom_inv_id, Category.comp_id]

private lemma eq_glueModification (n : over X U ⟶ over Y U)
    (hn : ∀ ⦃V : C⦄ (p : V ⟶ U) (hp : R p), restrictModification p n = m p hp) :
    n = glueModification m hm hR := by
  refine over_hom_ext fun T s ↦ NatTrans.ext (funext fun z ↦ ?_)
  refine IsPrestack.hom_ext (J.pullback_stable s hR) fun W g hg ↦ ?_
  rw [overComponent_glueModification, map_glueComponent m hm hR s z g hg, ← hn (g ≫ s) hg,
    overComponent_restrictModification, Category.id_comp,
    ← restrictionIso_hom_overComponent_assoc, Iso.hom_inv_id, Category.comp_id]

end Descent

variable (X Y) in
/-- **Modifications descend**: the modifications between the slice restrictions of two
strong transformations form a sheaf when the target is a prestack. No object of the source, and no
condition on its fibres, is needed. -/
theorem isSheaf_modificationPresheaf [G.IsPrestack J] :
    Presheaf.IsSheaf J (modificationPresheaf X Y) := by
  refine (isSheaf_iff_isSheaf_of_type J _).2 fun U R hR x hx ↦ ?_
  have hm ⦃V W : C⦄ (h : W ⟶ V) (p : V ⟶ U) (q : W ⟶ U) (hp : R p) (hq : R q)
      (e : h ≫ p = q) : x q hq = restrictModification h (x p hp) := by
    subst q
    exact (Presieve.compatible_iff_sieveCompatible x).1 hx p h hp
  exact ⟨glueModification x hm hR, fun V p hp ↦ restrictModification_glueModification x hm hR p hp,
    fun n hn ↦ eq_glueModification x hm hR n hn⟩

variable (X Y) in
/-- The sheaf of modifications between the slice restrictions of two strong transformations
into a prestack. Its body is exposed to identify its sections with modifications. -/
@[expose] def modificationSheaf [G.IsPrestack J] : Sheaf J (Type (max u v u' v')) where
  obj := modificationPresheaf X Y
  property := isSheaf_modificationPresheaf X Y

/-- The restriction maps of the sheaf of modifications are `restrictModification`. -/
@[simp]
lemma modificationSheaf_map [G.IsPrestack J] {U V : Cᵒᵖ} (f : U ⟶ V)
    (m : over X U.unop ⟶ over Y U.unop) :
    (modificationSheaf (J := J) X Y).obj.map f m = restrictModification f.unop m :=
  (rfl)

/-! ### Modifications determined at one object -/

/-- Two modifications into a prestack agree if their components agree at an object `x` over a
terminal site object such that every object of the source is locally isomorphic to a pullback of
`x`. -/
theorem hom_ext_of_isomCover [G.IsPrestack J] {S : C} (hS : IsTerminal S)
    {x : F.obj (.mk (op S))}
    (hcover : ∀ (U : C) (y : F.obj (.mk (op U))),
      GerbeLocalCovers.isomCover F ((F.map (hS.from U).op.toLoc).toFunctor.obj x) y ∈ J U)
    {m n : X ⟶ Y}
    (h : (m.as.app (.mk (op S))).toNatTrans.app x = (n.as.app (.mk (op S))).toNatTrans.app x) :
    m = n := by
  refine homCategory.ext fun U ↦ Cat.Hom₂.ext (NatTrans.ext (funext fun y ↦
    IsPrestack.hom_ext (J := J) (hcover U.as.unop y) fun T g hg ↦ ?_))
  obtain ⟨e⟩ := (GerbeLocalCovers.mem_isomCover_iff _ _ g).1 hg
  let e' := F.compIso (hS.from U.as.unop).op g.op (hS.from T).op
    (by rw [← op_comp, hS.hom_ext (g ≫ hS.from U.as.unop)]) x ≪≫ e
  have hm := map_app_comp_mapPullHom m e'.hom
  have hn := map_app_comp_mapPullHom n e'.hom
  rw [h] at hm
  exact (cancel_epi (X.mapPullHom e'.hom)).1 (hm.symm.trans hn)

end CategoryTheory.Pseudofunctor.StrongTrans
