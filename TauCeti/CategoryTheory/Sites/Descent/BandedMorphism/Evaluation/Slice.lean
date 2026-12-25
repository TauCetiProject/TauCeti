/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Evaluation.Basic
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Fiber.Hom.EndpointBaseChange
public import TauCeti.CategoryTheory.Sites.Descent.BandedMorphism.Over
public import TauCeti.CategoryTheory.Sites.Descent.IsomTorsor.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.ULift
public import Mathlib.CategoryTheory.HomCongr

/-!
# The sheaf of modifications evaluated at a local object

Let `X` and `Y` be band-preserving transformations into a banded prestack in groupoids, and let the
source have groupoid fibres in which any two objects over a site object mapping to `U` are locally
isomorphic. A choice of object over `U` identifies the sheaf of modifications between the slice
restrictions of `X` and `Y` (`StrongTrans.modificationSheaf`), restricted to the slice over `U`,
with the sheaf of morphisms between the two images of the object. When the images are locally
isomorphic, this is an isomorphism torsor. Evaluation is compatible with composition of
modifications, with the restriction comparisons of the two transformations and with the action of
the band.

The local isomorphy is the hypothesis `hF` below. A gerbe `F` satisfies it by
`fun _ _ ↦ GerbeLocalCovers.isomCover_mem`, and its fibres are groupoids by
`IsGerbe.isGroupoid`; no descent of objects in the source is used. The sheaf
`StrongTrans.modificationSheaf` itself is defined on the whole site for all strong transformations
into a prestack, without a chosen object and without `hF`.

## Main declarations

* `modificationEvaluationEquiv` and `modificationSheafIso`: evaluation at the restricted object,
  sectionwise and as an isomorphism of sheaves on the slice, with `modificationEvaluationEquiv_id`,
  `modificationEvaluationEquiv_comp` and `modificationEvaluationEquiv_restrictModification`.
* `evaluationBaseChangeIso_hom_app_modificationEvaluationEquiv`: evaluation is compatible with the
  comparison `evaluationBaseChangeIso` of the image Hom sheaves under a change of slice.
* `modificationTorsor` and `modificationTorsorIso`: the torsor of modifications and its
  identification with the Isom torsor of the two images, with
  `modificationEvaluationEquiv_smul` for the action of the band.

The simp lemmas for these comparisons compute them on sections, in terms of
`modificationEvaluationEquiv`.

The modification types can live in a universe larger than the fibre morphism types, so
the comparison sheaf and its torsor use the universe lift of the ordinary Isom sheaf.

## References

* [Martin Olsson, *Stacks* (lecture notes, notes by A. Geraschenko et al.)](https://stacky.net/files/written/Stacks/Stacks.pdf),
  Lemma 31.3 and Remark 31.5
-/

public section

noncomputable section

universe w v u v' u'

open CategoryTheory Opposite Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.BandedMorphism

open LocallyDiscreteOpToCat
open StrongTrans (modificationPresheaf modificationSheaf overComponent overComponent_comp
  overComponent_def overComponent_id overComponent_restrictModification pullHom_overComponent
  restrictModification)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{w}} {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  {bF : F.AbelianBanding J A} {bG : G.AbelianBanding J A}

variable {X Y Z : HomCategory bF bG}

section Evaluation

variable {U : C} (x : F.obj (.mk (op U))) [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]
  [G.IsPrestack J] [∀ T : C, IsGroupoid (G.obj (.mk (op T)))]
  (hF : ∀ ⦃T : C⦄, (T ⟶ U) → ∀ y z : F.obj (.mk (op T)), GerbeLocalCovers.isomCover F y z ∈ J T)

/-- Evaluation of a modification on the slice over `V` at the restriction of `x`, expressed as a
morphism between the restrictions of the two images of `x` over `U`. The hypothesis `hF` says that
any two objects of the source over a site object mapping to `U` are locally isomorphic; for a gerbe
it is `fun _ _ ↦ GerbeLocalCovers.isomCover_mem`. -/
def modificationEvaluationEquiv {V : C} (f : V ⟶ U) :
    (StrongTrans.over X.obj V ⟶ StrongTrans.over Y.obj V) ≃
      ((G.map f.op.toLoc).toFunctor.obj ((X.obj.app (.mk (op U))).toFunctor.obj x) ⟶
        (G.map f.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj x)) :=
  letI : ∀ T : Over V, IsGroupoid ((G.over V).obj (.mk (op T))) :=
    fun T ↦ inferInstanceAs (IsGroupoid (G.obj (.mk (op T.left))))
  letI : ∀ T : Over V, IsGroupoid ((F.over V).obj (.mk (op T))) :=
    fun T ↦ inferInstanceAs (IsGroupoid (F.obj (.mk (op T.left))))
  -- Pass to the full subcategory of band-preserving transformations, then evaluate.
  ((ObjectProperty.fullyFaithfulι _).homEquiv (X := over X V) (Y := over Y V)).symm.trans <|
  (componentFunctorFullyFaithfulOfIsomCover (J := J.over V) (bF := bF.over V) (bG := bG.over V)
    (x := (F.map f.op.toLoc).toFunctor.obj x) Over.mkIdTerminal fun T y ↦ by
      rw [GrothendieckTopology.mem_over_iff, GerbeLocalCovers.overEquiv_isomCover]
      exact hF (T.hom ≫ f) _ _).homEquiv.trans
    ((restrictionIso f X.obj x).symm.homCongr (restrictionIso f Y.obj x).symm)

/-- Evaluation is the component at the restricted object, conjugated by the restriction
comparisons of the two transformations. -/
lemma modificationEvaluationEquiv_apply {V : C} (f : V ⟶ U)
    (m : StrongTrans.over X.obj V ⟶ StrongTrans.over Y.obj V) :
    modificationEvaluationEquiv x hF f m =
      (restrictionIso f X.obj x).hom ≫
        (overComponent m (𝟙 V)).app ((F.map f.op.toLoc).toFunctor.obj x) ≫
          (restrictionIso f Y.obj x).inv := by
  rw [overComponent_def]
  -- This is the definition of the equivalence, through `componentFunctor_map`.
  rfl

/-- Evaluation sends the identity modification to the identity. -/
@[simp]
lemma modificationEvaluationEquiv_id {V : C} (f : V ⟶ U) :
    modificationEvaluationEquiv x hF f (𝟙 (StrongTrans.over X.obj V)) = 𝟙 _ := by
  rw [modificationEvaluationEquiv_apply, overComponent_id, NatTrans.id_app, Category.id_comp,
    Iso.hom_inv_id]

/-- Evaluation sends vertical composites of modifications to composites of morphisms. -/
@[simp]
lemma modificationEvaluationEquiv_comp {V : C} (f : V ⟶ U)
    (m : StrongTrans.over X.obj V ⟶ StrongTrans.over Y.obj V)
    (n : StrongTrans.over Y.obj V ⟶ StrongTrans.over Z.obj V) :
    modificationEvaluationEquiv x hF f (m ≫ n) =
      modificationEvaluationEquiv x hF f m ≫ modificationEvaluationEquiv x hF f n := by
  simp only [modificationEvaluationEquiv_apply, overComponent_comp, NatTrans.comp_app,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Evaluation of restricted modifications is restriction of the evaluated morphism, with the
composition comparisons of the pseudofunctor at the two endpoints. -/
lemma modificationEvaluationEquiv_restrictModification {V W : C} (f : V ⟶ U) (g : W ⟶ V)
    (m : StrongTrans.over X.obj V ⟶ StrongTrans.over Y.obj V) (gf : W ⟶ U) (hgf : g ≫ f = gf) :
    modificationEvaluationEquiv x hF gf (restrictModification g m) =
      pullHom (modificationEvaluationEquiv x hF f m) g gf gf hgf hgf := by
  rw [modificationEvaluationEquiv_apply, modificationEvaluationEquiv_apply,
    overComponent_restrictModification, Category.id_comp, pullHom_overComponent]

variable (X Y) in
/-- Evaluation identifies the presheaf of modifications on the slice over `U` with the
universe lift of the Hom presheaf of the images of `x`. -/
def modificationPresheafIso :
    (Over.forget U).op ⋙ modificationPresheaf X.obj Y.obj ≅
      G.presheafHom ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x) ⋙ uliftFunctor.{max u v u'} :=
  NatIso.ofComponents
    (fun T ↦ ((modificationEvaluationEquiv x hF T.unop.hom).trans Equiv.ulift.symm).toIso)
    (fun {T T'} g ↦ by
      refine ConcreteCategory.hom_ext _ _ fun m ↦ ?_
      apply ULift.ext
      exact modificationEvaluationEquiv_restrictModification x hF T.unop.hom g.unop.left m
        T'.unop.hom (Over.w g.unop))

-- The section types in the formulas below are written in simp normal form, so that they rewrite.
/-- The forward comparison on a section is the lifted evaluation. -/
@[simp]
lemma modificationPresheafIso_hom_app (T : (Over U)ᵒᵖ)
    (m : StrongTrans.over X.obj T.unop.left ⟶ StrongTrans.over Y.obj T.unop.left) :
    ConcreteCategory.hom (X := (modificationPresheaf X.obj Y.obj).obj (op T.unop.left))
      (Y := ULift.{max u v u'} ((G.map T.unop.hom.op.toLoc).toFunctor.obj
        ((X.obj.app (.mk (op U))).toFunctor.obj x) ⟶
          (G.map T.unop.hom.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj x)))
      ((modificationPresheafIso X Y x hF).hom.app T) m =
      ULift.up (modificationEvaluationEquiv x hF T.unop.hom m) :=
  (rfl)

/-- The inverse comparison extends an evaluated morphism to a modification. -/
@[simp]
lemma modificationPresheafIso_inv_app (T : (Over U)ᵒᵖ)
    (p : ULift.{max u v u'} ((G.map T.unop.hom.op.toLoc).toFunctor.obj
        ((X.obj.app (.mk (op U))).toFunctor.obj x) ⟶
          (G.map T.unop.hom.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj x))) :
    ConcreteCategory.hom (X := ULift.{max u v u'} ((G.map T.unop.hom.op.toLoc).toFunctor.obj
        ((X.obj.app (.mk (op U))).toFunctor.obj x) ⟶
          (G.map T.unop.hom.op.toLoc).toFunctor.obj ((Y.obj.app (.mk (op U))).toFunctor.obj x)))
      (Y := (modificationPresheaf X.obj Y.obj).obj (op T.unop.left))
      ((modificationPresheafIso X Y x hF).inv.app T) p =
      (modificationEvaluationEquiv x hF T.unop.hom).symm p.down :=
  (rfl)

variable (X Y) in
/-- A chosen object `x` over `U` identifies the restriction to the slice over `U` of the sheaf of
modifications with the lifted sheaf of morphisms between the two images of `x`. -/
def modificationSheafIso :
    (modificationSheaf X.obj Y.obj).over U ≅
      (sheafCompose (J.over U) uliftFunctor.{max u v u', v'}).obj
        (G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y.obj.app (.mk (op U))).toFunctor.obj x)) :=
  (fullyFaithfulSheafToPresheaf (J.over U) _).preimageIso (modificationPresheafIso X Y x hF)

/-- The underlying morphism of presheaves of the comparison of sheaves. -/
lemma modificationSheafIso_hom_hom :
    (modificationSheafIso X Y x hF).hom.hom = (modificationPresheafIso X Y x hF).hom :=
  (rfl)

/-- The underlying morphism of presheaves of the inverse comparison of sheaves. -/
lemma modificationSheafIso_inv_hom :
    (modificationSheafIso X Y x hF).inv.hom = (modificationPresheafIso X Y x hF).inv :=
  (rfl)

/-- The forward comparison of sheaves on a section is the lifted evaluation. -/
@[simp]
lemma modificationSheafIso_hom_hom_app (T : (Over U)ᵒᵖ)
    (m : StrongTrans.over X.obj T.unop.left ⟶ StrongTrans.over Y.obj T.unop.left) :
    ConcreteCategory.hom (X := ((modificationSheaf X.obj Y.obj).over U).obj.obj T)
      (Y := ULift.{max u v u'} ((G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj.obj T))
      ((modificationSheafIso X Y x hF).hom.hom.app T) m =
      ULift.up (modificationEvaluationEquiv x hF T.unop.hom m) := by
  rw [modificationSheafIso_hom_hom]
  exact modificationPresheafIso_hom_app x hF T m

/-- The inverse comparison of sheaves extends an evaluated morphism to a modification. -/
@[simp]
lemma modificationSheafIso_inv_hom_app (T : (Over U)ᵒᵖ)
    (p : ULift.{max u v u'} ((G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj.obj T)) :
    ConcreteCategory.hom
      (X := ULift.{max u v u'} ((G.sheafHom J ((X.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y.obj.app (.mk (op U))).toFunctor.obj x)).obj.obj T))
      (Y := ((modificationSheaf X.obj Y.obj).over U).obj.obj T)
      ((modificationSheafIso X Y x hF).inv.hom.app T) p =
      (modificationEvaluationEquiv x hF T.unop.hom).symm p.down := by
  rw [modificationSheafIso_inv_hom]
  exact modificationPresheafIso_inv_app x hF T p

/-- Evaluating a modification on a slice of a slice agrees with base change of evaluation
on the original slice. -/
lemma evaluationBaseChangeIso_hom_app_modificationEvaluationEquiv {V : C} (f : V ⟶ U)
    (T : Over V) (m : StrongTrans.over X.obj T.left ⟶ StrongTrans.over Y.obj T.left) :
    (evaluationBaseChangeIso X Y f x).hom.hom.app (op T)
        (modificationEvaluationEquiv x hF ((Over.map f).obj T).hom m) =
      modificationEvaluationEquiv ((F.map f.op.toLoc).toFunctor.obj x)
        (fun _ t ↦ hF (t ≫ f)) T.hom m := by
  obtain ⟨W, g, rfl⟩ := Over.mk_surjective T
  let z := (F.map f.op.toLoc).toFunctor.obj x
  let c := F.compIso f.op g.op (g ≫ f).op op_comp.symm x
  let n : (X.obj.app (.mk (op W))).toFunctor ⟶ (Y.obj.app (.mk (op W))).toFunctor :=
    overComponent m (𝟙 W)
  -- The comparisons of the images of `x` along `g ≫ f` and along `f` and then `g` differ by `c`.
  have hc (Z : HomCategory bF bG) :
      (restrictionIso (g ≫ f) Z.obj x).hom ≫ (Z.obj.app (.mk (op W))).toFunctor.map c.hom =
        (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app _ ≫
          (G.map g.op.toLoc).toFunctor.map (restrictionIso f Z.obj x).hom ≫
          (restrictionIso g Z.obj z).hom := by
    simpa only [c, compIso_hom] using restrictionIso_comp_hom_comp_map_mapComp'_hom f g Z.obj x
  refine (evaluationBaseChangeIso_hom_app X Y f x (op (Over.mk g)) _).trans ?_
  rw [modificationEvaluationEquiv_apply, modificationEvaluationEquiv_apply]
  -- The fibre over `((Over.map f).obj (Over.mk g)).left` is that over `W` only after unfolding
  -- `Over.map`; state both sides in the fibre over `W`, where the category lemmas rewrite.
  change (G.map g.op.toLoc).toFunctor.map (restrictionIso f X.obj x).inv ≫
      (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).inv.toNatTrans.app _ ≫
      ((restrictionIso (g ≫ f) X.obj x).hom ≫ n.app _ ≫
        (restrictionIso (g ≫ f) Y.obj x).inv) ≫
      (G.mapComp' f.op.toLoc g.op.toLoc (g ≫ f).op.toLoc).hom.toNatTrans.app _ ≫
      (G.map g.op.toLoc).toFunctor.map (restrictionIso f Y.obj x).hom =
    (restrictionIso g X.obj z).hom ≫ n.app _ ≫ (restrictionIso g Y.obj z).inv
  rw [← cancel_mono (restrictionIso g Y.obj z).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← hc Y, Iso.inv_hom_id_assoc, ← n.naturality c.hom, reassoc_of% (hc X),
    Cat.Hom.inv_hom_id_toNatTrans_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    Functor.map_id]
  exact Category.id_comp _

end Evaluation

section Torsor

variable {U : C} (x : F.obj (.mk (op U))) [∀ T : C, IsGroupoid (F.obj (.mk (op T)))]
  (hF : ∀ ⦃T : C⦄, (T ⟶ U) → ∀ y z : F.obj (.mk (op T)), GerbeLocalCovers.isomCover F y z ∈ J T)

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
    (modificationSheaf X'.obj Y'.obj).over U ≅
      ((bG'.sheafHomTorsor
          ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x)
          h).ulift.{max u v u'}).sheaf :=
  modificationSheafIso X' Y' x hF ≪≫ eqToIso (by
    rw [Sheaf.Torsor.ulift_sheaf, AbelianBanding.sheafHomTorsor_sheaf])

/-- On sections the comparison with the lifted Isom torsor is the universe lift of evaluation. -/
@[simp]
lemma modificationSheafTorsorIso_hom_hom_app (T : (Over U)ᵒᵖ)
    (m : StrongTrans.over X'.obj T.unop.left ⟶ StrongTrans.over Y'.obj T.unop.left) :
    (modificationSheafTorsorIso x hF X' Y' h).hom.hom.app T m =
      (bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h).uliftSectionsEquiv T
          (ULift.up (modificationEvaluationEquiv x hF T.unop.hom m)) := by
  rw [Sheaf.Torsor.uliftSectionsEquiv_eq_eqToHom_hom_app, modificationSheafTorsorIso,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    modificationSheafIso_hom_hom]
  -- `m` is a section of the modification sheaf only after unfolding `modificationPresheaf`, so
  -- `ConcreteCategory.comp_apply` does not rewrite; the composite is applied as a term.
  exact congrArg ((eqToHom (Sheaf.Torsor.ulift_sheaf.{max u v u'} (bG'.sheafHomTorsor
    ((X'.obj.app (.mk (op U))).toFunctor.obj x) ((Y'.obj.app (.mk (op U))).toFunctor.obj x)
    h)).symm).hom.app T) (modificationPresheafIso_hom_app x hF T m)

/-- On sections the inverse comparison extends an evaluated morphism to a modification. -/
@[simp]
lemma modificationSheafTorsorIso_inv_hom_app (T : (Over U)ᵒᵖ)
    (p : (G.map T.unop.hom.op.toLoc).toFunctor.obj ((X'.obj.app (.mk (op U))).toFunctor.obj x) ⟶
      (G.map T.unop.hom.op.toLoc).toFunctor.obj ((Y'.obj.app (.mk (op U))).toFunctor.obj x)) :
    (modificationSheafTorsorIso x hF X' Y' h).inv.hom.app T
        ((bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h).uliftSectionsEquiv T (ULift.up p)) =
      (modificationEvaluationEquiv x hF T.unop.hom).symm p := by
  let e := ((sheafToPresheaf _ _).mapIso (modificationSheafTorsorIso x hF X' Y' h)).app T
  refine e.toEquiv.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (modificationSheafTorsorIso_hom_hom_app x hF X' Y' h T _).symm
  exact congrArg (fun q ↦ (bG'.sheafHomTorsor _ _ h).uliftSectionsEquiv T (ULift.up q))
    ((modificationEvaluationEquiv x hF T.unop.hom).apply_symm_apply p).symm

/-- The modifications constitute a torsor under the universe lift of the restricted band.
Its body is exposed so its sections reduce to the actual modifications on the slice sites. -/
@[expose] def modificationTorsor :
    Sheaf.Torsor ((sheafCompose (J.over U) GrpCat.uliftFunctor.{max u v u', v'}).obj
      ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U))) :=
  Sheaf.Torsor.ofSheafIso (modificationSheafTorsorIso x hF X' Y' h)

@[simp]
lemma modificationTorsor_sheaf :
    (modificationTorsor x hF X' Y' h).sheaf = (modificationSheaf X'.obj Y'.obj).over U :=
  (rfl)

/-- Evaluation at the local object identifies the modification torsor with the Isom torsor
of its two images. -/
def modificationTorsorIso :
    modificationTorsor x hF X' Y' h ≅
      (bG'.sheafHomTorsor
          ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x)
          h).ulift.{max u v u'} :=
  Sheaf.Torsor.ofSheafIsoIso (modificationSheafTorsorIso x hF X' Y' h)

/-- The underlying morphism of sheaves of the isomorphism of torsors. -/
lemma modificationTorsorIso_hom_hom :
    (modificationTorsorIso x hF X' Y' h).hom.hom = (modificationSheafTorsorIso x hF X' Y' h).hom :=
  Sheaf.Torsor.ofSheafIsoIso_hom_hom _

/-- The underlying morphism of sheaves of the inverse isomorphism of torsors. -/
lemma modificationTorsorIso_inv_hom :
    (modificationTorsorIso x hF X' Y' h).inv.hom = (modificationSheafTorsorIso x hF X' Y' h).inv :=
  Sheaf.Torsor.ofSheafIsoIso_inv_hom _

/-- On sections the torsor isomorphism is the universe lift of evaluation. -/
@[simp]
lemma modificationTorsorIso_hom_app (T : (Over U)ᵒᵖ)
    (m : StrongTrans.over X'.obj T.unop.left ⟶ StrongTrans.over Y'.obj T.unop.left) :
    (modificationTorsorIso x hF X' Y' h).hom.hom.hom.app T m =
      (bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
        ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h).uliftSectionsEquiv T
          (ULift.up (modificationEvaluationEquiv x hF T.unop.hom m)) := by
  rw [modificationTorsorIso_hom_hom]
  exact modificationSheafTorsorIso_hom_hom_app x hF X' Y' h T m

/-- On sections the inverse torsor isomorphism extends an evaluated morphism to a modification. -/
@[simp]
lemma modificationTorsorIso_inv_app (T : (Over U)ᵒᵖ)
    (p : (G.map T.unop.hom.op.toLoc).toFunctor.obj ((X'.obj.app (.mk (op U))).toFunctor.obj x) ⟶
      (G.map T.unop.hom.op.toLoc).toFunctor.obj ((Y'.obj.app (.mk (op U))).toFunctor.obj x)) :
    (modificationTorsorIso x hF X' Y' h).inv.hom.hom.app T
        ((bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
          ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h).uliftSectionsEquiv T (ULift.up p)) =
      (modificationEvaluationEquiv x hF T.unop.hom).symm p := by
  rw [modificationTorsorIso_inv_hom]
  exact modificationSheafTorsorIso_inv_hom_app x hF X' Y' h T p

/-- **Evaluation is equivariant for the band**: a coefficient acts on a modification, as a section
of the torsor of modifications, by acting on the evaluated morphism through `homAct`. -/
lemma modificationEvaluationEquiv_smul (T : (Over U)ᵒᵖ)
    (a : ((sheafCompose (J.over U) GrpCat.uliftFunctor.{max u v u', v'}).obj
      ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U))).obj.obj T)
    (m : (modificationTorsor x hF X' Y' h).sheaf.obj.obj T) :
    modificationEvaluationEquiv x hF T.unop.hom (a • m) =
      bG'.homAct (modificationEvaluationEquiv x hF T.unop.hom m)
        ((abelianSheafToGrpSheafObjEquiv _ T).symm a.down) := by
  let P := bG'.sheafHomTorsor ((X'.obj.app (.mk (op U))).toFunctor.obj x)
    ((Y'.obj.app (.mk (op U))).toFunctor.obj x) h
  have e := (modificationTorsorIso x hF X' Y' h).hom.map_smul T a m
  have e' := (modificationTorsorIso_hom_app x hF X' Y' h T (a • m)).symm.trans (e.trans
    ((congrArg (a • ·) (modificationTorsorIso_hom_app x hF X' Y' h T m)).trans
      (Sheaf.Torsor.ulift_smul P a _)))
  exact (ULift.up_injective ((P.uliftSectionsEquiv T).injective e')).trans
    (bG'.sheafHomTorsor_smul h _ _)

end Torsor

end CategoryTheory.Pseudofunctor.BandedMorphism
