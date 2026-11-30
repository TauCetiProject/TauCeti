/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import TauCeti.CategoryTheory.ObjectProperty.Presented
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj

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

Representable modules are finitely presentable and form a strong generator. For an essentially
small source category and a regular cardinal `κ`, a module is `κ`-presentable precisely when
it is a cokernel of a morphism between two coproducts of fewer than `κ` representables.
In particular `ℵ₁`-presentability amounts to having countably many generators and relations.

The presentability arguments use Adámek and Rosický, *Locally Presentable and Accessible
Categories*, Proposition 1.16 and Theorem 1.20, in their Mathlib strong-generator form.
The description by generators and relations corresponds to their Theorem 3.12 for
finitary varieties.
-/

public section

universe v u

open CategoryTheory Limits Opposite
open scoped Cardinal

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- Every representable module is categorically finitely presentable. -/
instance (X : C) : IsFinitelyPresentable.{v} ((yoneda C).obj X) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  let e : coyoneda.obj (op ((yoneda C).obj X)) ≅ forgetEval X ⋙ uliftFunctor.{u, v} :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso (yonedaHomEquiv.toEquiv.trans Equiv.ulift.symm))
      fun f ↦ by
        ext g
        exact congrArg ULift.up (yonedaHomEquiv_comp g f)
  exact ⟨fun J _ _ ↦ by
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
  rw [ObjectProperty.isStrongGenerator_iff] at ⊢
  refine ⟨?_, fun M N i _ hi ↦ isStrongGenerator_yoneda.isIso_of_mono i ?_⟩
  · intro M N f g h
    apply isSeparating_yoneda f g
    rintro _ ⟨X⟩ x
    let a := (yoneda C).mapIso (e.unitIso.app X)
    rw [← cancel_epi a.inv]
    simpa only [Category.assoc] using h _ (hP X) (a.inv ≫ x)
  · rintro _ ⟨X⟩ x
    let a := (yoneda C).mapIso (e.unitIso.app X)
    obtain ⟨y, hy⟩ := hi _ (hP X) (a.inv ≫ x)
    exact ⟨a.hom ≫ y, by simp [hy]⟩

/-- For an essentially small preadditive category, the category of modules is locally finitely
presentable. -/
instance [EssentiallySmall.{v} C] : IsLocallyFinitelyPresentable.{v} (ModCat.{v} C) := by
  have : HasColimitsOfSize.{v, v} (ModCat.{v} C) := ⟨fun _ _ ↦ inferInstance⟩
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator
    (ModCat.{v} C) (ℵ₀ : Cardinal.{v})).mpr
    ⟨ObjectProperty.ofObj ((equivSmallModel.{v} C).inverse ⋙ yoneda C).obj,
      inferInstance, smallModelYoneda_isStrongGenerator, ?_⟩
  rintro _ ⟨X⟩
  exact inferInstanceAs (IsFinitelyPresentable.{v} ((yoneda C).obj
    ((equivSmallModel.{v} C).inverse.obj X)))

private def hasSmallPresentation (C : Type u) [Category.{v} C] [Preadditive C]
    (κ : Cardinal.{v}) : ObjectProperty (ModCat.{v} C) :=
  fun F ↦ ∃ (I J : Type v) (_ : HasCardinalLT I κ) (_ : HasCardinalLT J κ)
    (X : I → C) (Y : J → C)
    (d : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ ∐ fun j ↦ (yoneda C).obj (Y j)),
    Nonempty (cokernel d ≅ F)

private instance (κ : Cardinal.{v}) : (hasSmallPresentation C κ).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨I, J, hI, hJ, X, Y, d, ⟨p⟩⟩
    exact ⟨I, J, hI, hJ, X, Y, d, ⟨p ≪≫ e⟩⟩

private theorem hasSmallPresentation_yoneda (κ : Cardinal.{v}) (hκ : ℵ₀ ≤ κ) (X : C) :
    hasSmallPresentation C κ ((yoneda C).obj X) := by
  let Y := fun _ : PUnit.{v + 1} ↦ (yoneda C).obj X
  exact ⟨PUnit, PUnit, hasCardinalLT_of_finite _ _ hκ, hasCardinalLT_of_finite _ _ hκ,
    fun _ ↦ X, fun _ ↦ X, 0, ⟨cokernelZeroIsoTarget ≪≫
      coproductUniqueIso Y⟩⟩

private theorem hasSmallPresentation_coproduct {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {I : Type v} (hI : HasCardinalLT I κ) (F : I → ModCat.{v} C)
    (hF : ∀ i, hasSmallPresentation C κ (F i)) :
    hasSmallPresentation C κ (∐ F) := by
  choose R G hR hG X Y d hp using hF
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
  exact ⟨_, _, hasCardinalLT_sigma _ _ hI hR, hasCardinalLT_sigma _ _ hI hG,
    fun p ↦ X p.1 p.2, fun p ↦ Y p.1 p.2, a.inv ≫ f ≫ b.hom,
    ⟨(cokernel.mapIso _ _ a.symm b.symm (by simp)) ≪≫ e' ≪≫ Sigma.mapIso e⟩⟩

private theorem hasSmallPresentation_cokernel {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ)
    {F G : ModCat.{v} C} (f : F ⟶ G) (hF : hasSmallPresentation C κ F)
    (hG : hasSmallPresentation C κ G) : hasSmallPresentation C κ (cokernel f) := by
  obtain ⟨I, J, _, hJ, X, Y, d, ⟨e⟩⟩ := hF
  obtain ⟨R, S, hR, hS, Z, W, b, ⟨e'⟩⟩ := hG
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
  exact ⟨_, S, (hasCardinalLT_sum_iff _ _ _ hκ).2 ⟨hR, hJ⟩, hS, V, W, r,
    ⟨IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) hcr⟩⟩

private theorem hasSmallPresentation_colimits {κ : Cardinal.{v}} [Fact κ.IsRegular]
    (J : Type v) [SmallCategory J] (hJ : HasCardinalLT (Arrow J) κ) :
    (hasSmallPresentation C κ).IsClosedUnderColimitsOfShape J where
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
    let c := colimitCoconeOfCoequalizerAndCoproduct D
    have h := hasSmallPresentation_cokernel (C := C) (Cardinal.IsRegular.aleph0_le Fact.out)
      (s - t) (hasSmallPresentation_coproduct hI _ fun i ↦ p.prop_diag_obj i.1.1)
      (hasSmallPresentation_coproduct hJ' _ p.prop_diag_obj)
    let e : cokernel (s - t) ≅ coequalizer s t :=
      IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
        (Preadditive.isColimitCokernelCoforkOfCofork (coequalizerIsCoequalizer s t))
    exact (hasSmallPresentation C κ).prop_of_iso
      (e ≪≫ IsColimit.coconePointUniqueUpToIso c.isColimit p.isColimit) h

private theorem isCardinalPresentable_coproduct_yoneda {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {I : Type v} (hI : HasCardinalLT I κ) (X : I → C) :
    IsCardinalPresentable (∐ fun i ↦ (yoneda C).obj (X i)) κ := by
  let A i := (yoneda C).obj (X i)
  have (i : Discrete I) : IsCardinalPresentable ((Discrete.functor A).obj i) κ :=
    isCardinalPresentable_of_le (A i.as) (Cardinal.IsRegular.aleph0_le Fact.out)
  exact isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) κ
    ((hasCardinalLT_arrow_discrete_iff κ).2 hI)

/-- Over an essentially small preadditive category, `κ`-presentable modules are the cokernels
of maps between coproducts of fewer than `κ` representables, for every regular cardinal `κ`. -/
theorem isCardinalPresentable_iff_exists_yoneda_presentation [EssentiallySmall.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (F : ModCat.{v} C) :
    IsCardinalPresentable F κ ↔
      ∃ (I J : Type v) (_ : HasCardinalLT I κ) (_ : HasCardinalLT J κ)
        (X : I → C) (Y : J → C)
        (d : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ ∐ fun j ↦ (yoneda C).obj (Y j)),
        Nonempty (cokernel d ≅ F) := by
  let e := equivSmallModel.{v} C
  let P := ObjectProperty.ofObj (e.inverse ⋙ yoneda C).obj
  have hκ := Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)
  have hP : P ≤ isCardinalPresentable (ModCat.{v} C) κ := by
    rintro _ ⟨X⟩
    exact isCardinalPresentable_of_le ((yoneda C).obj (e.inverse.obj X)) hκ
  constructor
  · intro h
    have h' : isCardinalPresentable (ModCat.{v} C) κ F := h
    rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable
      (smallModelYoneda_isStrongGenerator (C := C)) hP] at h'
    exact P.colimitsCardinalClosure_le κ hasSmallPresentation_colimits
      (by rintro _ ⟨X⟩; exact hasSmallPresentation_yoneda κ hκ (e.inverse.obj X)) F h'
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e'⟩⟩
    have (j : WalkingParallelPair) : IsCardinalPresentable ((parallelPair d 0).obj j) κ := by
      cases j
      · exact isCardinalPresentable_coproduct_yoneda hI X
      · exact isCardinalPresentable_coproduct_yoneda hJ Y
    have hc : IsCardinalPresentable (cokernel d) κ :=
      isCardinalPresentable_of_isColimit' _ (cokernelIsCokernel d) κ
        (hasCardinalLT_of_finite (Arrow WalkingParallelPair) κ hκ)
    exact isCardinalPresentable_of_iso e' κ

/-- For a module over an essentially small preadditive category, finite presentability is
equivalent to finite presentation of its underlying functor. -/
theorem isFinitelyPresentable_iff_isFinitelyPresentedFunctor [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) : IsFinitelyPresentable.{v} F ↔ IsFinitelyPresentedFunctor F.obj := by
  refine (isCardinalPresentable_iff_exists_yoneda_presentation (ℵ₀ : Cardinal.{v}) F).trans ?_
  rw [isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation]
  constructor
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    have : Finite I := (hasCardinalLT_aleph0_iff I).1 hI
    have : Finite J := (hasCardinalLT_aleph0_iff J).1 hJ
    refine ⟨_, _, isFiniteFree_coproduct_yoneda X, isFiniteFree_coproduct_yoneda Y,
      d, cokernel.π d ≫ e.hom, by simp, ⟨?_⟩⟩
    exact IsCokernel.cokernelIso d _ (cokernelIsCokernel d) e rfl
  · rintro ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩
    obtain ⟨n, X, ⟨a⟩⟩ := isFiniteFree_def.1 hU
    obtain ⟨m, Y, ⟨b⟩⟩ := isFiniteFree_def.1 hV
    let i : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    let j : ULift.{v} (Fin m) ≃ Fin m := Equiv.ulift
    let a' := Sigma.reindex i (fun k ↦ (yoneda C).obj (X k)) ≪≫ a.symm
    let b' := Sigma.reindex j (fun k ↦ (yoneda C).obj (Y k)) ≪≫ b.symm
    exact ⟨_, _, (hasCardinalLT_aleph0_iff _).2 inferInstance,
      (hasCardinalLT_aleph0_iff _).2 inferInstance, X ∘ i, Y ∘ j, a'.hom ≫ d ≫ b'.inv,
      ⟨cokernel.mapIso _ d a' b' (by simp) ≪≫
        IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel d) hc⟩⟩

/-- Cokernel presentations by finitely generated projectives, finite presentations of the
underlying functor, and categorical finite presentability are equivalent. -/
theorem isFinitelyPresentedFunctor_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE [(proj C).presented F, IsFinitelyPresentedFunctor F.obj,
      IsFinitelyPresentable.{v} F] := by
  tfae_have 1 → 2 := by
    rintro ⟨d, c, hc, hP, hQ⟩
    let ι := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
    have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesCokernels_ι d
    exact IsFinitelyPresentedFunctor.of_isColimit_cokernelCofork (c.mapIsColimit hc ι)
      (proj_iff.1 hP).2 (proj_iff_projective_and_isFinitelyPresentedFunctor.1 hQ).2
  tfae_have 2 → 1 := by
    intro hF
    obtain ⟨U, V, hU, hV, d, p, hp, ⟨hc⟩⟩ :=
      isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.1 hF
    exact .of_isColimit d _ hc
      ⟨proj_iff_projective_and_isFinitelyPresentedFunctor.2
        ⟨projective_of_isFiniteFree hU, isFinitelyPresentedFunctor_of_isFiniteFree hU⟩,
       proj_iff_projective_and_isFinitelyPresentedFunctor.2
        ⟨projective_of_isFiniteFree hV, isFinitelyPresentedFunctor_of_isFiniteFree hV⟩⟩
  tfae_have 2 ↔ 3 := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor F).symm
  tfae_finish

local instance : Fact (ℵ₁ : Cardinal.{v}).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩

/-- An `ℵ₁`-presentable module is precisely a cokernel of a map between countable coproducts of
representable modules. -/
theorem isCardinalPresentable_aleph_one_iff [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    IsCardinalPresentable F (ℵ₁ : Cardinal.{v}) ↔
      ∃ (I J : Type) (_ : Countable I) (_ : Countable J) (X : I → C) (Y : J → C)
        (d : (∐ fun i ↦ (yoneda C).obj (X i)) ⟶ ∐ fun j ↦ (yoneda C).obj (Y j)),
        Nonempty (cokernel d ≅ F) := by
  have hcount (I : Type v) : HasCardinalLT I (ℵ₁ : Cardinal.{v}) ↔ Countable I := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.lt_aleph_one_iff, Cardinal.mk_le_aleph0_iff]
  rw [isCardinalPresentable_iff_exists_yoneda_presentation]
  constructor
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    have : Countable I := (hcount I).1 hI
    have : Countable J := (hcount J).1 hJ
    let i := (equivShrink.{0} I).symm
    let j := (equivShrink.{0} J).symm
    let a := Sigma.reindex i (fun k ↦ (yoneda C).obj (X k))
    let b := Sigma.reindex j (fun k ↦ (yoneda C).obj (Y k))
    exact ⟨_, _, i.injective.countable, j.injective.countable, X ∘ i, Y ∘ j, a.hom ≫ d ≫ b.inv,
      ⟨cokernel.mapIso _ d a b (by simp) ≪≫ e⟩⟩
  · rintro ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩
    let i : ULift.{v} I ≃ I := Equiv.ulift
    let j : ULift.{v} J ≃ J := Equiv.ulift
    let a := Sigma.reindex i (fun k ↦ (yoneda C).obj (X k))
    let b := Sigma.reindex j (fun k ↦ (yoneda C).obj (Y k))
    exact ⟨_, _, (hcount _).2 inferInstance, (hcount _).2 inferInstance,
      X ∘ i, Y ∘ j, a.hom ≫ d ≫ b.inv, ⟨cokernel.mapIso _ d a b (by simp) ≪≫ e⟩⟩

end TauCeti.ModCat
