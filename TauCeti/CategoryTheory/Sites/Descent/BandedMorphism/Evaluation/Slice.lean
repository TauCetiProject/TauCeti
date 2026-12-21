/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Evaluation.Basic
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.SheafIso
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomp
public import Mathlib.CategoryTheory.HomCongr

/-!
# The sheaf of modifications evaluated at a local object

For band-preserving transformations between gerbes with the same abelian band, the
modifications between their restrictions to slices form a presheaf. A choice of object over
a site object identifies this presheaf on its slice with the sheaf of morphisms between
the two images of the object, which is an isomorphism torsor. Evaluation is compatible
with the restriction comparisons of the two transformations.

## Main declarations

* `modificationPresheaf`: the presheaf of modifications between the slice restrictions.
* `modificationEvaluationEquiv` and `modificationSheafIso`: evaluation at the restricted object,
  sectionwise and as an isomorphism of sheaves.
* `evaluationBaseChangeIso`: comparison of the image Hom sheaves under a change of slice,
  compatible with evaluation and the band action.
* `modificationTorsor` and `modificationTorsorIso`: the torsor of modifications and its
  identification with the Isom torsor of the two images.

The modification types can live in a universe larger than the fibre morphism types, so
the comparison sheaf and its torsor use the universe lift of the ordinary Isom sheaf.

## References

* [Martin Olsson, *Stacks* (lecture notes)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Remark 31.5
-/

public section

noncomputable section

universe w v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

open LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

/-- A band-preserving transformation restricted to a slice site. Its components reduce to
those of the original transformation at the underlying site objects. -/
@[expose] def over (X : HomCategory bF bG) (U : C) :
    HomCategory (bF.over U) (bG.over U) :=
  ⟨(Over.forget U).op.toPseudofunctor.whiskerLeft X.obj, inferInstance⟩

variable {X Y : HomCategory bF bG}

/-- Restriction of a modification on a slice site along an arrow of the original site. -/
def restrictModification {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U) :
    over X V ⟶ over Y V :=
  let n := (Pseudofunctor.precomp Cat.{v', u'} (Over.map f).op.toPseudofunctor).map₂ m.hom
  -- The two iterated restrictions have the same components and naturality cells as
  -- the direct restrictions, via Over.mapForget_eq.
  ObjectProperty.homMk ⟨{app a := n.as.app a, naturality g := n.as.naturality g}⟩

@[simp]
lemma restrictModification_app {U V : C} (f : V ⟶ U) (m : over X U ⟶ over Y U)
    (T : Over V) :
    (restrictModification f m).hom.as.app (.mk (op T)) =
      m.hom.as.app (.mk (op ((Over.map f).obj T))) :=
  (rfl)

@[simp]
lemma restrictModification_id {U : C} (m : over X U ⟶ over Y U) :
    restrictModification (𝟙 U) m = m := by
  apply ObjectProperty.hom_ext
  ext ⟨⟨T⟩⟩ : 2
  rw [restrictModification_app]
  obtain ⟨T, t, rfl⟩ := Over.mk_surjective T
  let app : (T ⟶ U) → ((X.obj.app (.mk (op T))).toFunctor ⟶
      (Y.obj.app (.mk (op T))).toFunctor) :=
    fun s ↦ (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans
  exact congrArg app (Category.comp_id t)

@[simp]
lemma restrictModification_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : over X U ⟶ over Y U) :
    restrictModification (g ≫ f) m = restrictModification g (restrictModification f m) := by
  apply ObjectProperty.hom_ext
  ext ⟨⟨T⟩⟩ : 2
  rw [restrictModification_app, restrictModification_app, restrictModification_app]
  obtain ⟨T, t, rfl⟩ := Over.mk_surjective T
  let app : (T ⟶ U) → ((X.obj.app (.mk (op T))).toFunctor ⟶
      (Y.obj.app (.mk (op T))).toFunctor) :=
    fun s ↦ (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans
  exact congrArg app (Category.assoc t g f).symm

variable (X Y) in
/-- The presheaf on the site whose value over `U` is the type of modifications of the restrictions
of `X` and `Y` to the slice site over `U`. Its objects reduce to modification types. -/
@[expose] def modificationPresheaf : Cᵒᵖ ⥤ Type (max u v u' v') where
  obj U := over X U.unop ⟶ over Y U.unop
  map f := TypeCat.ofHom (restrictModification f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_id m
  map_comp f g := ConcreteCategory.hom_ext _ _ fun m ↦ restrictModification_comp f.unop g.unop m

section Evaluation

variable {U : C} (x : F.obj (.mk (op U))) [F.IsGerbe J] [G.IsPrestack J]
  [∀ T : C, IsGroupoid (G.obj (.mk (op T)))]

/-- Evaluation of a modification on the slice over `V` at the restriction of `x`, expressed as a
morphism between the restrictions of the two images of `x` over `U`. -/
def modificationEvaluationEquiv {V : C} (f : V ⟶ U) :
    (over X V ⟶ over Y V) ≃
      ((G.map f.op.toLoc).toFunctor.obj ((X.obj.app (.mk (op U))).toFunctor.obj x) ⟶
        (G.map f.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj x)) :=
  letI : ∀ T : Over V, IsGroupoid ((G.over V).obj (.mk (op T))) :=
    fun T ↦ inferInstanceAs (IsGroupoid (G.obj (.mk (op T.left))))
  (componentFunctorFullyFaithful (bF := bF.over V) (bG := bG.over V)
    (x := (F.map f.op.toLoc).toFunctor.obj x) Over.mkIdTerminal).homEquiv.trans
    ((restrictionIso f X.obj x).symm.homCongr (restrictionIso f Y.obj x).symm)

@[simp]
lemma modificationEvaluationEquiv_apply {V : C} (f : V ⟶ U)
    (m : over X V ⟶ over Y V) :
    modificationEvaluationEquiv x f m =
      (restrictionIso f X.obj x).hom ≫
        (m.hom.as.app (.mk (op (Over.mk (𝟙 V))))).toNatTrans.app
          ((F.map f.op.toLoc).toFunctor.obj x) ≫ (restrictionIso f Y.obj x).inv :=
  (rfl)

/-- Evaluation of restricted modifications is restriction of the evaluated morphism, with the
composition comparisons of the pseudofunctor at the two endpoints. -/
lemma modificationEvaluationEquiv_restrict {V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : over X V ⟶ over Y V) (gf : W ⟶ U) (hgf : g ≫ f = gf) :
    modificationEvaluationEquiv x gf (restrictModification g m) =
      pullHom (modificationEvaluationEquiv x f m) g gf gf hgf hgf := by
  subst gf
  let z := (F.map f.op.toLoc).toFunctor.obj x
  let c := F.compIso f.op g.op (g ≫ f).op op_comp.symm x
  let r : Over.mk g ⟶ Over.mk (𝟙 V) := Over.homMk g
  let mV : (X.obj.app (.mk (op V))).toFunctor.obj z ⟶
      (Y.obj.app (.mk (op V))).toFunctor.obj z :=
    (m.hom.as.app (.mk (op (Over.mk (𝟙 V))))).toNatTrans.app z
  let app : (W ⟶ V) → ((X.obj.app (.mk (op W))).toFunctor ⟶
      (Y.obj.app (.mk (op W))).toFunctor) :=
    fun s ↦ (m.hom.as.app (.mk (op (Over.mk s)))).toNatTrans
  let mW := app g
  have hn : (G.map g.op.toLoc).toFunctor.map mV ≫ (restrictionIso g Y.obj z).hom =
      (restrictionIso g X.obj z).hom ≫ mW.app ((F.map g.op.toLoc).toFunctor.obj z) := by
    have h := restrictionIso_hom_modification r m.hom z
    erw [restrictionIso_hom, restrictionIso_hom] at h
    rw [restrictionIso_hom, restrictionIso_hom]
    exact h
  have hr : (m.hom.as.app (.mk (op ((Over.map g).obj (Over.mk (𝟙 W)))))).toNatTrans.app
      ((F.map (g ≫ f).op.toLoc).toFunctor.obj x) =
      mW.app ((F.map (g ≫ f).op.toLoc).toFunctor.obj x) :=
    congrArg (fun n : (X.obj.app (.mk (op W))).toFunctor ⟶
      (Y.obj.app (.mk (op W))).toFunctor ↦ n.app ((F.map (g ≫ f).op.toLoc).toFunctor.obj x))
      (congrArg app (Category.id_comp g))
  rw [modificationEvaluationEquiv_apply, modificationEvaluationEquiv_apply,
    restrictModification_app, pullHom_eq_compIso]
  -- Use the fixed fibre types of the two components to compare their composites.
  erw [hr]
  change (restrictionIso (g ≫ f) X.obj x).hom ≫ mW.app _ ≫
      (restrictionIso (g ≫ f) Y.obj x).inv =
    (G.compIso f.op g.op (g ≫ f).op op_comp.symm _).hom ≫
      (G.map g.op.toLoc).toFunctor.map
        ((restrictionIso f X.obj x).hom ≫ mV ≫ (restrictionIso f Y.obj x).inv) ≫
      (G.compIso f.op g.op (g ≫ f).op op_comp.symm _).inv
  have hc (Z : HomCategory bF bG) :
      (restrictionIso (g ≫ f) Z.obj x).hom ≫
          (Z.obj.app (.mk (op W))).toFunctor.map c.hom =
        (G.compIso f.op g.op (g ≫ f).op op_comp.symm _).hom ≫
          (G.map g.op.toLoc).toFunctor.map (restrictionIso f Z.obj x).hom ≫
          (restrictionIso g Z.obj z).hom :=
    by simpa only [c, compIso_hom] using restrictionIso_comp_hom_comp_map_mapComp'_hom f g Z.obj x
  rw [← cancel_mono (restrictionIso (g ≫ f) Y.obj x).hom,
    ← cancel_mono ((Y.obj.app (.mk (op W))).toFunctor.map c.hom)]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← mW.naturality c.hom, ← Category.assoc (restrictionIso (g ≫ f) X.obj x).hom,
    hc X, hc Y]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp]
  rw [Functor.map_comp, Category.assoc, hn]

variable (X Y) in
/-- Evaluation identifies the presheaf of modifications on the slice over `U` with the
universe lift of the Hom presheaf of the images of `x`. -/
def modificationPresheafIso :
    (Over.forget U).op ⋙ modificationPresheaf X Y ≅
      G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x) ⋙ uliftFunctor.{max u v u'} :=
  NatIso.ofComponents
    (fun T ↦ ((modificationEvaluationEquiv x T.unop.hom).trans Equiv.ulift.symm).toIso)
    (fun {T T'} g ↦ by
      refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
      apply ULift.ext
      exact modificationEvaluationEquiv_restrict x T.unop.hom g.unop.left m T'.unop.hom
        (Over.w g.unop))

/-- The forward comparison on a section is the lifted evaluation. -/
lemma modificationPresheafIso_hom_app (T : (Over U)ᵒᵖ)
    (m : over X T.unop.left ⟶ over Y T.unop.left) :
    (modificationPresheafIso X Y x).hom.app T m =
      ULift.up (modificationEvaluationEquiv x T.unop.hom m) :=
  (rfl)

/-- The inverse comparison extends an evaluated morphism to a modification. -/
lemma modificationPresheafIso_inv_app (T : (Over U)ᵒᵖ)
    (p : (G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y.obj.app (.mk (op U))).toFunctor.obj x) ⋙ uliftFunctor.{max u v u'}).obj T) :
    (modificationPresheafIso X Y x).inv.app T p =
      (modificationEvaluationEquiv x T.unop.hom).symm p.down :=
  (rfl)

variable (X Y) in
/-- The presheaf of modifications is a sheaf on the slice over any object admitting a
neutralization. Its body is exposed to identify sections with modifications. -/
@[expose] def modificationSheaf : Sheaf (J.over U) (Type (max u v u' v')) where
  obj := (Over.forget U).op ⋙ modificationPresheaf X Y
  property := (Presheaf.isSheaf_of_iso_iff (modificationPresheafIso X Y x)).2
    ((isSheaf_iff_isSheaf_of_type (J.over U) _).2 (Presieve.isSheaf_comp_uliftFunctor (J.over U)
      ((isSheaf_iff_isSheaf_of_type (J.over U) _).1 (G.sheafHom J
        ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x)).property)))


variable (X Y) in
/-- The sheaf of modifications over the slice is isomorphic to the lifted sheaf of morphisms
between the images of the chosen object. -/
def modificationSheafIso :
    modificationSheaf X Y x ≅
      (sheafCompose (J.over U) uliftFunctor.{max u v u', v'}).obj
        (G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y.obj.app (.mk (op U))).toFunctor.obj x)) :=
  (fullyFaithfulSheafToPresheaf (J.over U) _).preimageIso (modificationPresheafIso X Y x)

@[simp]
lemma modificationSheafIso_hom_hom :
    (modificationSheafIso X Y x).hom.hom = (modificationPresheafIso X Y x).hom :=
  (rfl)

@[simp]
lemma modificationSheafIso_inv_hom :
    (modificationSheafIso X Y x).inv.hom = (modificationPresheafIso X Y x).inv :=
  (rfl)

omit [F.IsGerbe J] [∀ T : C, IsGroupoid (G.obj (.mk (op T)))] in
variable (X Y) in
/-- Base change of the Hom sheaf of the two images of an object, using the restriction
comparisons of both band-preserving transformations. -/
def evaluationBaseChangeIso {V : C} (f : V ⟶ U) :
    (J.overMapPullback (Type v') f).obj
        (G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y.obj.app (.mk (op U))).toFunctor.obj x)) ≅
      G.sheafHom J
        ((X.obj.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x))
        ((Y.obj.app (.mk (op V))).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj x)) :=
  fiberHomBaseChangeIso f x ((X.obj.app (.mk (op U))).toFunctor.obj x) Y ≪≫
    fiberHomEndpointTransportIso Y (Iso.refl _) (restrictionIso f X.obj x)

omit [F.IsGerbe J] [∀ T : C, IsGroupoid (G.obj (.mk (op T)))] in
/-- The comparison of the two image Hom sheaves respects the action of the band. -/
lemma evaluationBaseChangeIso_equivariant {V : C} (f : V ⟶ U) (T : (Over V)ᵒᵖ)
    (p : (G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj (op ((Over.map f).obj T.unop)))
    (a : Multiplicative (A.obj.obj (op T.unop.left))) :
    (evaluationBaseChangeIso X Y x f).hom.hom.app T (bG.homAct p a) =
      bG.homAct ((evaluationBaseChangeIso X Y x f).hom.hom.app T p) a := by
  let B := fiberHomBaseChangeIso f x ((X.obj.app (.mk (op U))).toFunctor.obj x) Y
  let E := fiberHomEndpointTransportIso Y (Iso.refl ((F.map f.op.toLoc).toFunctor.obj x))
    (restrictionIso f X.obj x)
  -- A section of the composite is computed by successive applications of the comparisons.
  change E.hom.hom.app T (B.hom.hom.app T (bG.homAct p a)) =
    bG.homAct (E.hom.hom.app T (B.hom.hom.app T p)) a
  exact (congrArg (E.hom.hom.app T)
    (fiberHomBaseChangeIso_equivariant f x _ Y T p a)).trans
      (fiberHomEndpointTransport_equivariant Y _ _ T _ a)

/-- Evaluating a modification on a slice of a slice agrees with base change of evaluation
on the original slice. -/
lemma evaluationBaseChangeIso_hom_app {V : C} (f : V ⟶ U) (T : Over V)
    (m : over X T.left ⟶ over Y T.left) :
    (evaluationBaseChangeIso X Y x f).hom.hom.app (op T)
        (modificationEvaluationEquiv x ((Over.map f).obj T).hom m) =
      modificationEvaluationEquiv ((F.map f.op.toLoc).toFunctor.obj x) T.hom m := by
  obtain ⟨W, g, rfl⟩ := Over.mk_surjective T
  let z := (F.map f.op.toLoc).toFunctor.obj x
  let c := F.compIso f.op g.op (g ≫ f).op op_comp.symm x
  let n : (X.obj.app (.mk (op W))).toFunctor ⟶ (Y.obj.app (.mk (op W))).toFunctor :=
    (m.hom.as.app (.mk (op (Over.mk (𝟙 W))))).toNatTrans
  let p := modificationEvaluationEquiv x (g ≫ f) m
  let B := fiberHomBaseChangeIso f x ((X.obj.app (.mk (op U))).toFunctor.obj x) Y
  let E := fiberHomEndpointTransportIso Y (Iso.refl z) (restrictionIso f X.obj x)
  -- The section of the composite sheaf comparison is obtained from its two section formulas.
  change E.hom.hom.app (op (Over.mk g)) (B.hom.hom.app (op (Over.mk g)) p) = _
  erw [fiberHomEndpointTransport_hom_app, fiberHomBaseChangeIso_hom_app]
  simp only [Iso.refl_hom]
  have hc (Z : HomCategory bF bG) :
      (restrictionIso (g ≫ f) Z.obj x).hom ≫
          (Z.obj.app (.mk (op W))).toFunctor.map c.hom =
        (G.compIso f.op g.op (g ≫ f).op op_comp.symm _).hom ≫
          (G.map g.op.toLoc).toFunctor.map (restrictionIso f Z.obj x).hom ≫
          (restrictionIso g Z.obj z).hom := by
    simpa only [c, compIso_hom] using restrictionIso_comp_hom_comp_map_mapComp'_hom f g Z.obj x
  rw [modificationEvaluationEquiv_apply]
  -- Both evaluations use the same modification component, at the two isomorphic pullbacks.
  change (G.map g.op.toLoc).toFunctor.map (restrictionIso f X.obj x).inv ≫
      ((G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).inv.toNatTrans.app _ ≫ p ≫
        (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app _ ≫
        (G.map g.op.toLoc).toFunctor.map (restrictionIso f Y.obj x).hom) ≫
      (G.map g.op.toLoc).toFunctor.map ((Y.obj.app (.mk (op V))).toFunctor.map (𝟙 z)) =
    (restrictionIso g X.obj z).hom ≫ n.app _ ≫ (restrictionIso g Y.obj z).inv
  have hi : (G.map g.op.toLoc).toFunctor.map ((Y.obj.app (.mk (op V))).toFunctor.map (𝟙 z)) =
      𝟙 _ := by rw [Functor.map_id, Functor.map_id]
  rw [hi]
  simp only [Category.assoc]
  rw [← compIso_inv G f.op g.op (g ≫ f).op op_comp.symm,
    ← compIso_hom G f.op g.op (g ≫ f).op op_comp.symm]
  rw [← cancel_mono (restrictionIso g Y.obj z).hom]
  have hp : p = (restrictionIso (g ≫ f) X.obj x).hom ≫ n.app _ ≫
      (restrictionIso (g ≫ f) Y.obj x).inv := modificationEvaluationEquiv_apply x (g ≫ f) m
  rw [hp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [Category.id_comp]
  rw [← hc Y]
  simp only [Iso.inv_hom_id_assoc]
  rw [← n.naturality c.hom, reassoc_of% (hc X)]
  simp only [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id, Category.id_comp]
  rfl

end Evaluation

section Torsor

variable {U : C} (x : F.obj (.mk (op U))) [F.IsGerbe J]

variable {A' : Sheaf J AddCommGrpCat.{v'}} {bF' : F.AbelianBanding J A'}
  {bG' : G.AbelianBanding J A'} (X' Y' : HomCategory bF' bG')
  [G.IsPrestack J] [∀ T : C, IsGroupoid (G.obj (.mk (op T)))]
  (h : ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
    Nonempty ((G.map f.op.toLoc).toFunctor.obj ((X'.obj.app (.mk (op U))).toFunctor.obj x) ≅
      (G.map f.op.toLoc).toFunctor.obj ((Y'.obj.app (.mk (op U))).toFunctor.obj x)))

/-- The sheaf of modifications is identified with the underlying sheaf of the Isom torsor of
the two images of the object, lifted to the universe of modifications. The images are locally
isomorphic, as is automatic when the target is a gerbe. -/
def modificationSheafTorsorIso :
    modificationSheaf X' Y' x ≅
      ((bG'.sheafHomTorsor
          ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x)
          h).ulift.{max u v u'}).sheaf :=
  modificationSheafIso X' Y' x ≪≫ eqToIso (by
    rw [Sheaf.Torsor.ulift_sheaf, AbelianBanding.sheafHomTorsor_sheaf])

/-- The modifications constitute a torsor under the universe lift of the restricted band.
Its body is exposed so its sections reduce to the actual modifications on the slice sites. -/
@[expose] def modificationTorsor :
    Sheaf.Torsor ((sheafCompose (J.over U) GrpCat.uliftFunctor.{max u v u', v'}).obj
      ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U))) :=
  Sheaf.Torsor.ofSheafIso (modificationSheafTorsorIso x X' Y' h)

@[simp]
lemma modificationTorsor_sheaf :
    (modificationTorsor x X' Y' h).sheaf = modificationSheaf X' Y' x :=
  (rfl)

/-- Evaluation at the local object identifies the modification torsor with the Isom torsor
of its two images. -/
def modificationTorsorIso :
    modificationTorsor x X' Y' h ≅
      (bG'.sheafHomTorsor
          ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x)
          h).ulift.{max u v u'} :=
  Sheaf.Torsor.ofSheafIsoIso (modificationSheafTorsorIso x X' Y' h)

@[simp]
lemma modificationTorsorIso_hom_hom :
    (modificationTorsorIso x X' Y' h).hom.hom = (modificationSheafTorsorIso x X' Y' h).hom :=
  Sheaf.Torsor.ofSheafIsoIso_hom_hom _

@[simp]
lemma modificationTorsorIso_inv_hom :
    (modificationTorsorIso x X' Y' h).inv.hom = (modificationSheafTorsorIso x X' Y' h).inv :=
  Sheaf.Torsor.ofSheafIsoIso_inv_hom _

/-- On sections the torsor isomorphism is the universe lift of evaluation, transported along
the equality of the underlying sheaf of the lifted torsor with the lifted Hom sheaf. -/
lemma modificationTorsorIso_hom_app (T : (Over U)ᵒᵖ)
    (m : (modificationTorsor x X' Y' h).sheaf.obj.obj T) :
    let P := bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
      ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h
    (modificationTorsorIso x X' Y' h).hom.hom.hom.app T m =
      (eqToHom (Sheaf.Torsor.ulift_sheaf.{max u v u'} P).symm).hom.app T
        (ULift.up (modificationEvaluationEquiv x T.unop.hom m)) := by
  dsimp only
  rw [modificationTorsorIso_hom_hom, modificationSheafTorsorIso, Iso.trans_hom]
  let P := bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
    ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h
  let E : (sheafCompose (J.over U) uliftFunctor.{max u v u', v'}).obj P.sheaf ≅
      P.ulift.{max u v u'}.sheaf := eqToIso (Sheaf.Torsor.ulift_sheaf P).symm
  -- The sheaf comparison is evaluation followed by the equality of the lifted sheaves.
  change E.hom.hom.app T ((modificationSheafIso X' Y' x).hom.hom.app T m) =
    E.hom.hom.app T (ULift.up (modificationEvaluationEquiv x T.unop.hom m))
  rw [modificationSheafIso_hom_hom]
  exact congrArg (E.hom.hom.app T) (modificationPresheafIso_hom_app x T m)

end Torsor

end CategoryTheory.Pseudofunctor.BandedMorphism
