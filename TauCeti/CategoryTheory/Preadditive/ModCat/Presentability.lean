/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.StrongGenerator
public import Mathlib.CategoryTheory.Presentable.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Presented
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic
public import TauCeti.SetTheory.Cardinal.AlephOne

import Mathlib.Basic.Countable.Small
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Functor.LocallySmall
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Presentability of modules over a preadditive category

Representable modules are `κ`-presentable for every regular cardinal `κ` and form a strong
generator. For an essentially small source category, a module is `κ`-presentable precisely when
it is a cokernel of a morphism between coproducts of fewer than `κ` representables.
In particular `ℵ₁`-presentability amounts to having countably many generators and relations.

The presentability arguments use Adámek and Rosický, *Locally Presentable and Accessible
Categories*, Proposition 1.16 and Theorem 1.20, in their Mathlib strong-generator form.
The description by generators and relations corresponds to their Theorem 3.12 for
finitary varieties.
-/

public section

universe w w' v u

open CategoryTheory Limits Opposite
open scoped Cardinal

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every representable module is `κ`-presentable for every regular cardinal `κ` in the
hom universe of the source category. -/
theorem isCardinalPresentable_yoneda_obj (X : C) (κ : Cardinal.{v}) [Fact κ.IsRegular] :
    IsCardinalPresentable ((yoneda C).obj X) κ := by
  let e : coyoneda.obj (op ((yoneda C).obj X)) ≅ forgetEval X ⋙ uliftFunctor.{u, v} :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso (yonedaHomEquiv.toEquiv.trans Equiv.ulift.symm))
      fun f ↦ by
        ext g
        exact congrArg ULift.up (yonedaHomEquiv_comp g f)
  exact ⟨fun J _ _ ↦ by
    have := isFiltered_of_isCardinalFiltered J κ
    have : PreservesColimitsOfShape J (forgetEval X ⋙ uliftFunctor.{u, v}) :=
      comp_preservesColimitsOfShape _ _
    exact preservesColimitsOfShape_of_natIso e.symm⟩

/-- The representable modules form a strong generator of the category of modules. -/
theorem isStrongGenerator_yoneda :
    (ObjectProperty.ofObj (yoneda C).obj).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_yoneda, fun M N i _ hi ↦ ?_⟩
  have : Epi i := ⟨fun f g h ↦ isSeparating_yoneda f g fun Y hY y ↦ by
    obtain ⟨x, rfl⟩ := hi Y hY y
    simpa only [Category.assoc] using x ≫= h⟩
  exact isIso_of_mono_of_epi i

private theorem smallModelYoneda_isStrongGenerator [EssentiallySmall.{v} C] :
    (ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj).IsStrongGenerator := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj (e.inverse ⋙ yoneda C).obj
  have hP (X : C) : P ((e.inverse ⋙ yoneda C).obj (e.functor.obj X)) :=
    ObjectProperty.ofObj_apply _ _
  have h : P.IsDetecting := by
    intro M N f hf
    apply isSeparating_yoneda.isDetecting f
    rintro _ ⟨X⟩ x
    let a := (yoneda C).mapIso (e.unitIso.app X)
    obtain ⟨y, hy, huniq⟩ := hf _ (hP X) (a.inv ≫ x)
    refine ⟨a.hom ≫ y, by simp [hy], fun z hz ↦ ?_⟩
    have hz' : a.inv ≫ z = y := huniq _ (by simp [hz])
    simpa using congrArg (a.hom ≫ ·) hz'
  exact ObjectProperty.isStrongGenerator_iff.2
    ⟨h.isSeparating, fun _ _ i _ hi ↦ (h.isIso_iff_of_mono i).2 hi⟩

/-- The modules isomorphic to a coproduct of representables indexed by a type satisfying `P`. -/
def yonedaCoproducts (C : Type u) [Category.{v} C] [Preadditive C] [UnivLE.{w, v}]
    (P : Type w → Prop) : ObjectProperty (ModCat.{v} C) :=
  fun F ↦ ∃ (I : Type w) (_ : P I) (X : I → C),
    Nonempty ((∐ fun i ↦ (yoneda C).obj (X i)) ≅ F)

/-- A module satisfies `yonedaCoproducts C P` exactly when it has a representable coproduct
decomposition with an index type satisfying `P`. -/
theorem yonedaCoproducts_iff [UnivLE.{w, v}] {P : Type w → Prop} {F : ModCat.{v} C} :
    yonedaCoproducts C P F ↔ ∃ (I : Type w) (_ : P I) (X : I → C),
      Nonempty ((∐ fun i ↦ (yoneda C).obj (X i)) ≅ F) := (Iff.rfl)

private theorem yonedaCoproducts_reindex [UnivLE.{w, v}] [UnivLE.{w', v}]
    {I : Type w} {J : Type w'} {P : Type w' → Prop} {F : ModCat.{v} C}
    (X : I → C) (a : (∐ fun i ↦ (yoneda C).obj (X i)) ≅ F) (e : J ≃ I) (hJ : P J) :
    yonedaCoproducts C P F :=
  yonedaCoproducts_iff.{w', v, u}.2
    ⟨J, hJ, X ∘ e, ⟨Sigma.reindex e (fun i ↦ (yoneda C).obj (X i)) ≪≫ a⟩⟩

/-- A module is presented by `yonedaCoproducts C P` exactly when it is isomorphic to the
cokernel of a map between representable coproducts whose index types both satisfy `P`. -/
theorem yonedaCoproducts_presented_iff [UnivLE.{w, v}] {P : Type w → Prop} {F : ModCat.{v} C} :
    (yonedaCoproducts C P).presented F ↔
      ∃ (I J : Type w) (_ : P I) (_ : P J) (X : I → C) (Y : J → C)
        (d : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ ∐ fun j ↦ (yoneda C).obj (Y j)),
        Nonempty (cokernel d ≅ F) := by
  constructor
  · rintro ⟨d, c, hc, hU, hV⟩
    obtain ⟨I, hI, X, ⟨a⟩⟩ := yonedaCoproducts_iff.1 hU
    obtain ⟨J, hJ, Y, ⟨b⟩⟩ := yonedaCoproducts_iff.1 hV
    exact ⟨I, J, hI, hJ, X, Y, a.hom ≫ d ≫ b.inv, ⟨cokernel.mapIso _ d a b (by simp) ≪≫
      IsColimit.coconePointUniqueUpToIso (colimit.isColimit (parallelPair d 0)) hc⟩⟩
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    exact (yonedaCoproducts C P).presented.prop_of_iso e
      (.of_isColimit d _ (colimit.isColimit (parallelPair d 0))
        ⟨yonedaCoproducts_iff.2 ⟨I, hI, X, ⟨Iso.refl _⟩⟩,
         yonedaCoproducts_iff.2 ⟨J, hJ, Y, ⟨Iso.refl _⟩⟩⟩)

private theorem presented_yoneda (κ : Cardinal.{v}) (hκ : ℵ₀ ≤ κ) (X : C) :
    (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented ((yoneda C).obj X) := by
  let Y := fun _ : PUnit.{v + 1} ↦ (yoneda C).obj X
  let P := yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)
  have hY : P (∐ Y) := yonedaCoproducts_iff.{v, v, u}.2
    ⟨PUnit, hasCardinalLT_of_finite _ _ hκ, fun _ ↦ X, ⟨Iso.refl _⟩⟩
  let d : (∐ Y) ⟶ (∐ Y) := 0
  exact P.presented.prop_of_iso (cokernelZeroIsoTarget ≪≫ coproductUniqueIso Y)
    (.of_isColimit d _ (colimit.isColimit (parallelPair d 0)) ⟨hY, hY⟩)

private theorem presented_coproduct {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {I : Type v} (hI : HasCardinalLT I κ) (F : I → ModCat.{v} C)
    (hF : ∀ i, (yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)).presented (F i)) :
    (yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)).presented (∐ F) := by
  choose R G hR hG X Y d hp using fun i ↦ yonedaCoproducts_presented_iff.{v, v, u}.1 (hF i)
  let e i := (hp i).some
  let A i r := (yoneda C).obj (X i r)
  let B i g := (yoneda C).obj (Y i g)
  let a := sigmaSigmaIso R A
  let b := sigmaSigmaIso G B
  let f : (∐ fun i ↦ ∐ A i) ⟶ ∐ fun i ↦ ∐ B i := Limits.Sigma.map d
  let s := isColimitCofanMkCokernelCofork (fun i ↦ cokernelIsCokernel (d i))
    (coproductIsCoproduct fun i ↦ ∐ A i) (coproductIsCoproduct fun i ↦ ∐ B i)
    (g := f) (fun i ↦ by simp [f]) (cokernelIsCokernel f)
    (fun i ↦ cokernel.desc (d i) (Sigma.ι (fun j ↦ ∐ B j) i ≫ cokernel.π f) (by
      rw [← Sigma.ι_map_assoc]
      exact (Sigma.ι _ i ≫= cokernel.condition f).trans (comp_zero)))
    (fun i ↦ by simp)
  let e' : cokernel f ≅ ∐ fun i ↦ cokernel (d i) :=
    IsColimit.coconePointUniqueUpToIso s (coproductIsCoproduct _)
  let P := yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)
  exact P.presented.prop_of_iso (e' ≪≫ Sigma.mapIso e)
    (.of_isColimit f _ (colimit.isColimit (parallelPair f 0))
      ⟨yonedaCoproducts_iff.{v, v, u}.2
        ⟨_, hasCardinalLT_sigma _ _ hI hR, fun p ↦ X p.1 p.2, ⟨a.symm⟩⟩,
       yonedaCoproducts_iff.{v, v, u}.2
        ⟨_, hasCardinalLT_sigma _ _ hI hG, fun p ↦ Y p.1 p.2, ⟨b.symm⟩⟩⟩)

private theorem presented_cokernel {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ)
    {F G : ModCat.{v} C} (f : F ⟶ G)
    (hF : (yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)).presented F)
    (hG : (yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)).presented G) :
    (yonedaCoproducts C (fun J : Type v ↦ HasCardinalLT J κ)).presented (cokernel f) := by
  obtain ⟨I, J, _, hJ, X, Y, d, ⟨e⟩⟩ := yonedaCoproducts_presented_iff.{v, v, u}.1 hF
  obtain ⟨R, S, hR, hS, Z, W, b, ⟨e'⟩⟩ := yonedaCoproducts_presented_iff.{v, v, u}.1 hG
  let V := Sum.elim Z Y
  let B := fun i ↦ (yoneda C).obj (V i)
  have : Projective (∐ fun j ↦ (yoneda C).obj (Y j)) :=
    Projective.of_isColimit_cofan (coproductIsCoproduct _)
  let p := cokernel.π d ≫ e.hom
  let q := cokernel.π b ≫ e'.hom
  have : Epi p := epi_comp _ _
  have : Epi q := epi_comp _ _
  obtain ⟨l, hl⟩ := Projective.factors (p ≫ f) q
  -- The relation summands present G and kill the lifted generators of F.
  let source := Cofan.mk (∐ B) (Sigma.ι B)
  let rels := Cofan.mk (∐ B ∘ Sum.inl) (Sigma.ι (B ∘ Sum.inl))
  let gens := Cofan.mk (∐ B ∘ Sum.inr) (Sigma.ι (B ∘ Sum.inr))
  let c : BinaryCofan (∐ fun i ↦ (yoneda C).obj (Z i))
      (∐ fun j ↦ (yoneda C).obj (Y j)) := MonoCoprod.binaryCofanSum source rels gens
    (coproductIsCoproduct _) (coproductIsCoproduct _)
  let hc := MonoCoprod.isColimitBinaryCofanSum source rels gens
    (coproductIsCoproduct _) (coproductIsCoproduct _) (coproductIsCoproduct _)
  let r : (∐ B) ⟶ ∐ fun j ↦ (yoneda C).obj (W j) := BinaryCofan.IsColimit.desc hc b l
  have hb : c.inl ≫ r = b := BinaryCofan.IsColimit.inl_desc hc _ _
  have hrl : c.inr ≫ r = l := BinaryCofan.IsColimit.inr_desc hc _ _
  let s := q ≫ cokernel.π f
  have hbs : b ≫ s = 0 := by simp [s, q, Category.assoc]
  have hls : l ≫ s = 0 := by
    dsimp only [s]
    rw [← Category.assoc, hl, Category.assoc, cokernel.condition, comp_zero]
  have hrs : r ≫ s = 0 := BinaryCofan.IsColimit.hom_ext hc
    (((reassoc_of% hb) s).trans (hbs.trans comp_zero.symm))
    (((reassoc_of% hrl) s).trans (hls.trans comp_zero.symm))
  have hcr : IsColimit (CokernelCofork.ofπ s hrs) := by
    apply CokernelCofork.IsColimit.ofπ' _ _
    intro T t ht
    have hb' : b ≫ t = 0 :=
      ((reassoc_of% hb) t).symm.trans ((c.inl ≫= ht).trans comp_zero)
    have hl' : l ≫ t = 0 :=
      ((reassoc_of% hrl) t).symm.trans ((c.inr ≫= ht).trans comp_zero)
    let m := e'.inv ≫ cokernel.desc b t hb'
    have hm : q ≫ m = t := by simp [q, m]
    have hf : f ≫ m = 0 := (cancel_epi p).mp (by simp [← reassoc_of% hl, hm, hl'])
    exact ⟨cokernel.desc f m hf, by simp [s, hm]⟩
  exact .of_isColimit r _ hcr
    ⟨yonedaCoproducts_iff.{v, v, u}.2
      ⟨_, (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hR, hJ⟩, V, ⟨Iso.refl _⟩⟩,
     yonedaCoproducts_iff.{v, v, u}.2 ⟨S, hS, W, ⟨Iso.refl _⟩⟩⟩

private theorem presented_colimits {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (J : Type v) [SmallCategory J] (hJ : HasCardinalLT (Arrow J) κ) :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented J where
  colimitsOfShape_le := by
    rintro F ⟨p⟩
    let D := p.diag
    let I := Σ ij : J × J, ij.1 ⟶ ij.2
    have hI : HasCardinalLT I κ :=
      hJ.of_injective _ ((Arrow.equivSigma J).trans Equiv.sigmaAssocProd.symm).symm.injective
    have hJ' : HasCardinalLT J κ := hasCardinalLT_of_hasCardinalLT_arrow hJ
    let s : (∐ fun i : I ↦ D.obj i.1.1) ⟶ ∐ D.obj :=
      Sigma.desc fun i ↦ D.map i.2 ≫ Sigma.ι D.obj i.1.2
    let t : (∐ fun i : I ↦ D.obj i.1.1) ⟶ ∐ D.obj :=
      Sigma.desc fun i ↦ Sigma.ι D.obj i.1.1
    let hc := HasColimitOfHasCoproductsOfHasCoequalizers.buildIsColimit (F := D) s t
      (by simp [s]) (by simp [t]) (coproductIsCoproduct _) (coproductIsCoproduct _)
      (coequalizerIsCoequalizer s t)
    have h := presented_cokernel (C := C) (Cardinal.IsRegular.aleph0_le Fact.out)
      (s - t) (presented_coproduct hI _ fun i ↦ p.prop_diag_obj i.1.1)
      (presented_coproduct hJ' _ p.prop_diag_obj)
    let e : cokernel (s - t) ≅ coequalizer s t :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
        (Preadditive.isColimitCokernelCoforkOfCofork (coequalizerIsCoequalizer s t))
    exact (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented.prop_of_iso
      (e ≪≫ IsColimit.coconePointUniqueUpToIso hc p.isColimit) h

private theorem isCardinalPresentable_coproduct_yoneda {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {I : Type v} (hI : HasCardinalLT I κ) (X : I → C) :
    IsCardinalPresentable (∐ fun i ↦ (yoneda C).obj (X i)) κ := by
  let A i := (yoneda C).obj (X i)
  have (i : Discrete I) : IsCardinalPresentable ((Discrete.functor A).obj i) κ :=
    isCardinalPresentable_yoneda_obj (X i.as) κ
  exact isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) κ
    ((hasCardinalLT_arrow_discrete_iff κ).2 hI)

/-- Over an essentially small preadditive category, `κ`-presentable modules are the cokernels
of maps between coproducts of fewer than `κ` representables, for every regular cardinal `κ`. -/
theorem isCardinalPresentable_iff_yonedaCoproducts_presented [EssentiallySmall.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (F : ModCat.{v} C) :
    IsCardinalPresentable F κ ↔
      (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented F := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj (e.inverse ⋙ yoneda C).obj
  have : HasColimitsOfSize.{v, v} (ModCat.{v} C) := ⟨fun _ _ ↦ inferInstance⟩
  have hκ := Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)
  have hP : P ≤ isCardinalPresentable (ModCat.{v} C) κ := by
    rintro _ ⟨X⟩
    exact isCardinalPresentable_yoneda_obj (e.inverse.obj X) κ
  constructor
  · intro h
    have h' : isCardinalPresentable (ModCat.{v} C) κ F := h
    rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
      (smallModelYoneda_isStrongGenerator (C := C)) hP] at h'
    exact P.colimitsCardinalClosure_le κ presented_colimits
      (by rintro _ ⟨X⟩; exact presented_yoneda κ hκ (e.inverse.obj X)) F h'
  · intro h
    obtain ⟨I, J, hI, hJ, X, Y, d, ⟨e'⟩⟩ := yonedaCoproducts_presented_iff.{v, v, u}.1 h
    have (j : WalkingParallelPair) : IsCardinalPresentable ((parallelPair d 0).obj j) κ := by
      cases j
      · exact isCardinalPresentable_coproduct_yoneda hI X
      · exact isCardinalPresentable_coproduct_yoneda hJ Y
    have hc : IsCardinalPresentable (cokernel d) κ :=
      isCardinalPresentable_of_isColimit' _ (cokernelIsCokernel d) κ
        (hasCardinalLT_of_finite (Arrow WalkingParallelPair) κ hκ)
    exact isCardinalPresentable_of_iso e' κ

attribute [local instance] fact_isRegular_aleph_one

/-- An `ℵ₁`-presentable module is precisely a cokernel of a map between countable coproducts of
representable modules. -/
theorem isCardinalPresentable_aleph_one_iff [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    IsCardinalPresentable F (ℵ₁ : Cardinal.{v}) ↔
      ∃ (I J : Type) (_ : Countable I) (_ : Countable J) (X : I → C) (Y : J → C)
        (d : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ ∐ fun j ↦ (yoneda C).obj (Y j)),
        Nonempty (cokernel d ≅ F) := by
  refine Iff.trans ?_ (yonedaCoproducts_presented_iff.{0, v, u} (P := Countable) (F := F))
  rw [isCardinalPresentable_iff_yonedaCoproducts_presented]
  suffices yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I (ℵ₁ : Cardinal.{v})) =
      yonedaCoproducts C (Countable : Type → Prop) by rw [this]
  funext M
  rw [eq_iff_iff]
  constructor
  · intro h
    obtain ⟨I, hI, X, ⟨a⟩⟩ := yonedaCoproducts_iff.{v, v, u}.1 h
    have := (hasCardinalLT_aleph_one_iff I).1 hI
    let e := (equivShrink.{0} I).symm
    exact yonedaCoproducts_reindex.{v, 0, v, u} X a e e.injective.countable
  · intro h
    obtain ⟨I, hI, X, ⟨a⟩⟩ := yonedaCoproducts_iff.{0, v, u}.1 h
    have := hI
    exact yonedaCoproducts_reindex.{0, v, v, u} X a (Equiv.ulift : ULift.{v} I ≃ I)
      ((hasCardinalLT_aleph_one_iff _).2 inferInstance)

end TauCeti.ModCat
