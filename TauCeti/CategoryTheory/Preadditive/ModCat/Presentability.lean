/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Presented
public import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
public import TauCeti.SetTheory.Cardinal.AlephOne

import Mathlib.Basic.Countable.Small
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import TauCeti.CategoryTheory.Limits.Shapes.Kernels
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Presentability of modules over a preadditive category

For an essentially small source category and a regular cardinal `κ`, a module is
`κ`-presentable precisely when it is a cokernel of a morphism between coproducts of fewer than `κ`
representables. For `κ = ℵ₀` this says that finitely presentable modules are those with finitely
many generators and relations, and `ℵ₁`-presentability amounts to having countably many generators
and relations.

The presentability arguments use Adámek and Rosický, *Locally Presentable and Accessible
Categories*, Proposition 1.16 and Theorem 1.20, in their Mathlib strong-generator form.
The description by generators and relations corresponds to their Theorem 3.12 for
finitary varieties.
-/

public section

universe w w' v u

open CategoryTheory Limits
open scoped Cardinal

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] Cardinal.fact_isRegular_aleph0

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

/-- Being a coproduct of representables with index type satisfying `P` is invariant under
isomorphism. -/
instance [UnivLE.{w, v}] (P : Type w → Prop) :
    (yonedaCoproducts C P).IsClosedUnderIsomorphisms where
  of_iso e hF := by
    obtain ⟨I, hI, X, ⟨a⟩⟩ := yonedaCoproducts_iff.1 hF
    exact yonedaCoproducts_iff.2 ⟨I, hI, X, ⟨a ≪≫ e⟩⟩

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

private theorem presented_yoneda (κ : Cardinal.{v}) (hκ : ℵ₀ ≤ κ) {F : ModCat.{v} C}
    (hF : (yoneda C).essImage F) :
    (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented F := by
  obtain ⟨X, ⟨e⟩⟩ := hF
  let Y := fun _ : PUnit.{v + 1} ↦ (yoneda C).obj X
  let P := yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)
  have hY : P (∐ Y) := yonedaCoproducts_iff.{v, v, u}.2
    ⟨PUnit, hasCardinalLT_of_finite _ _ hκ, fun _ ↦ X, ⟨Iso.refl _⟩⟩
  let d : (∐ Y) ⟶ (∐ Y) := 0
  exact P.presented.prop_of_iso (cokernelZeroIsoTarget ≪≫ coproductUniqueIso Y ≪≫ e)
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
  have hq := cokernel.cokernelIso b q e' rfl
  obtain ⟨l, hl⟩ := Projective.factors (p ≫ f) q
  -- The relation summands present G and kill the lifted generators of F.
  let source := Cofan.mk (∐ B) (Sigma.ι B)
  let rels := Cofan.mk (∐ B ∘ Sum.inl) (Sigma.ι (B ∘ Sum.inl))
  let gens := Cofan.mk (∐ B ∘ Sum.inr) (Sigma.ι (B ∘ Sum.inr))
  let hc := MonoCoprod.isColimitBinaryCofanSum source rels gens
    (coproductIsCoproduct _) (coproductIsCoproduct _) (coproductIsCoproduct _)
  exact .of_isColimit (BinaryCofan.IsColimit.desc hc b l) _
    (isColimitCokernelCoforkOfLift p hc hq (cokernelIsCokernel f) hl)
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
    -- The cokernel of `s - t`, viewed as a cofork of `s` and `t`, is a colimit of `D`.
    have hc := HasColimitOfHasCoproductsOfHasCoequalizers.buildIsColimit s t
      (by simp [s]) (by simp [t]) (coproductIsCoproduct _) (coproductIsCoproduct _)
      (Preadditive.isColimitCoforkOfCokernelCofork (cokernelIsCokernel (s - t)))
    have h := presented_cokernel (C := C) (Cardinal.IsRegular.aleph0_le Fact.out)
      (s - t) (presented_coproduct hI _ fun i ↦ p.prop_diag_obj i.1.1)
      (presented_coproduct hJ' _ p.prop_diag_obj)
    exact (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented.prop_of_iso
      (IsColimit.coconePointUniqueUpToIso hc p.isColimit) h

private theorem isCardinalPresentable_coproduct_yoneda {κ : Cardinal.{v}} [Fact κ.IsRegular]
    {I : Type v} (hI : HasCardinalLT I κ) (X : I → C) :
    IsCardinalPresentable (∐ fun i ↦ (yoneda C).obj (X i)) κ := by
  let A i := (yoneda C).obj (X i)
  have (i : Discrete I) : IsCardinalPresentable ((Discrete.functor A).obj i) κ := by
    rw [Discrete.functor_obj]
    exact isCardinalPresentable_yoneda_obj (X i.as) κ
  exact isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) κ
    ((hasCardinalLT_arrow_discrete_iff κ).2 hI)

/-- Over an essentially small preadditive category, `κ`-presentable modules are the cokernels
of maps between coproducts of fewer than `κ` representables, for every regular cardinal `κ`. -/
theorem isCardinalPresentable_iff_yonedaCoproducts_presented [EssentiallySmall.{v} C]
    (κ : Cardinal.{v}) [Fact κ.IsRegular] (F : ModCat.{v} C) :
    IsCardinalPresentable F κ ↔
      (yonedaCoproducts C (fun I : Type v ↦ HasCardinalLT I κ)).presented F := by
  obtain ⟨P, hsmall, hgen, hY⟩ := exists_small_strongGenerator_yoneda (C := C)
  have hκ := Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)
  have hP : P ≤ isCardinalPresentable (ModCat.{v} C) κ :=
    hY.trans essImage_yoneda_le_isCardinalPresentable
  constructor
  · intro h
    have h' : isCardinalPresentable (ModCat.{v} C) κ F := h
    rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen hP] at h'
    exact P.colimitsCardinalClosure_le κ presented_colimits (hY.trans
      fun _ ↦ presented_yoneda κ hκ) F h'
  · intro h
    obtain ⟨I, J, hI, hJ, X, Y, d, ⟨e'⟩⟩ := yonedaCoproducts_presented_iff.{v, v, u}.1 h
    have (j : WalkingParallelPair) : IsCardinalPresentable ((parallelPair d 0).obj j) κ := by
      cases j
      · rw [parallelPair_obj_zero]
        exact isCardinalPresentable_coproduct_yoneda hI X
      · rw [parallelPair_obj_one]
        exact isCardinalPresentable_coproduct_yoneda hJ Y
    have hc : IsCardinalPresentable (cokernel d) κ :=
      isCardinalPresentable_of_isColimit' _ (cokernelIsCokernel d) κ
        (hasCardinalLT_of_finite (Arrow WalkingParallelPair) κ hκ)
    exact isCardinalPresentable_of_iso e' κ

/-- Over an essentially small preadditive category, finite presentability is equivalent to
admitting a presentation by finite sums of representables. This is the case `κ = ℵ₀` of
`isCardinalPresentable_iff_yonedaCoproducts_presented`. -/
theorem isFinitelyPresentable_iff_isFinitelyPresentedFunctor [EssentiallySmall.{v} C]
    (F : ModCat.{v} C) : IsFinitelyPresentable.{v} F ↔ IsFinitelyPresentedFunctor F.obj := by
  refine ⟨fun hF ↦ ?_, isFinitelyPresentable_of_isFinitelyPresentedFunctor⟩
  obtain ⟨I, J, hI, hJ, X, Y, d, ⟨e⟩⟩ := yonedaCoproducts_presented_iff.{v, v, u}.1
    ((isCardinalPresentable_iff_yonedaCoproducts_presented ℵ₀ F).1 hF)
  have := (hasCardinalLT_aleph0_iff I).1 hI
  have := (hasCardinalLT_aleph0_iff J).1 hJ
  exact isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.2
    ⟨_, _, isFiniteFree_coproduct_yoneda X, isFiniteFree_coproduct_yoneda Y, d, _, _,
      ⟨cokernel.cokernelIso d _ e rfl⟩⟩

/-- When the source is essentially small in its morphism universe, cokernel presentations by
finitely generated projectives, presentations by finite sums of representables, and finite
presentability in the module category characterize the same modules. -/
theorem isFinitelyPresentedFunctor_tfae [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    List.TFAE
      [(proj C).presented F,
        IsFinitelyPresentedFunctor F.obj,
        IsFinitelyPresentable.{v} F] := by
  tfae_have 1 ↔ 2 := (isFinitelyPresentedFunctor_iff_presented_proj F).symm
  tfae_have 2 ↔ 3 := (isFinitelyPresentable_iff_isFinitelyPresentedFunctor F).symm
  tfae_finish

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
