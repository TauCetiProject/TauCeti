/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Basic

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Basic.Countable.Small
import TauCeti.CategoryTheory.Functor.LocallySmall
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Countably (`ℵ₁`-)presentable modules over a preadditive category

A module in `ModCat.{v} C` presented as the cokernel of a morphism between countable coproducts of
representables is `ℵ₁`-presentable (`isCardinalPresentable_aleph_one_of_cokernel`). Conversely,
when `C` is essentially small in its morphism universe, every `ℵ₁`-presentable module admits such a
countable presentation (`TauCeti.ModCat.isCardinalPresentable_aleph_one_iff`), proved via
`IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable` by showing that countably
presented modules are closed under countable coproducts and cokernels, hence under all `ℵ₁`-small
colimits.

## Main results

* `TauCeti.ModCat.isCardinalPresentable_aleph_one_of_cokernel`: cokernels of maps between
  countable coproducts of representables are `ℵ₁`-presentable (no smallness required).
* `TauCeti.ModCat.isCardinalPresentable_aleph_one_iff`: over an essentially small preadditive
  category, `ℵ₁`-presentability is equivalent to admitting a countable presentation by
  representables.
-/

public section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.ModCat

/-- `ℵ₁` is regular as a `Fact`, for use with `IsCardinalPresentable`. -/
lemma fact_isRegular_aleph_one : Fact (Cardinal.aleph.{v} 1).IsRegular :=
  ⟨Cardinal.isRegular_aleph_one⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 fact_isRegular_aleph_one

variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma hasCardinalLT_aleph_one_iff (α : Type*) :
    HasCardinalLT α (Cardinal.aleph.{v} 1) ↔ Countable α := by
  rw [HasCardinalLT, ← Cardinal.succ_aleph0, Cardinal.lift_succ, Cardinal.lift_aleph0,
    Order.lt_succ_iff, ← Cardinal.lift_aleph0.{v, _}, Cardinal.lift_le, Cardinal.mk_le_aleph0_iff]

private lemma isCardinalPresentable_aleph_one_coproduct_yoneda {α : Type} [Countable α]
    (X : α → C) :
    IsCardinalPresentable (∐ fun a ↦ (yoneda C).obj (X a)) (Cardinal.aleph.{v} 1) := by
  have (a : Discrete α) :
      IsCardinalPresentable ((Discrete.functor fun i ↦ (yoneda C).obj (X i)).obj a)
        (Cardinal.aleph.{v} 1) := by
    have : IsFinitelyPresentable.{v} ((yoneda C).obj (X a.as)) :=
      isFinitelyPresentable_yoneda_obj (X a.as)
    exact isCardinalPresentable_of_le ((yoneda C).obj (X a.as)) (Cardinal.aleph0_le_aleph 1)
  have hcount : Countable (Arrow (Discrete α)) :=
    Function.Injective.countable (f := fun u : Arrow (Discrete α) ↦ u.left.as) fun u v h ↦ by
      cases u with | mk lu ru fu =>
      cases v with | mk lv rv fv =>
      cases lu; cases ru; cases lv; cases rv
      have hlu : _ = _ := h
      have hru := Discrete.eq_of_hom fu
      have hrv := Discrete.eq_of_hom fv
      subst hlu; subst hru; subst hrv
      congr 1
      exact Subsingleton.elim _ _
  exact isCardinalPresentable_of_isColimit' _ (coproductIsCoproduct _) (Cardinal.aleph.{v} 1)
    ((hasCardinalLT_aleph_one_iff _).2 hcount)

/-- Any module isomorphic to the cokernel of a morphism between countable coproducts of
representables is `ℵ₁`-presentable. -/
theorem isCardinalPresentable_aleph_one_of_cokernel {ι κ : Type} [Countable ι] [Countable κ]
    (Y : κ → C) (Z : ι → C)
    (f : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (Z i))
    {F : ModCat.{v} C} (e : cokernel f ≅ F) :
    IsCardinalPresentable F (Cardinal.aleph.{v} 1) := by
  have : ∀ j, IsCardinalPresentable ((parallelPair f 0).obj j) (Cardinal.aleph.{v} 1) := by
    rintro (_ | _)
    · exact isCardinalPresentable_aleph_one_coproduct_yoneda Y
    · exact isCardinalPresentable_aleph_one_coproduct_yoneda Z
  have hlt : HasCardinalLT (Arrow WalkingParallelPair) (Cardinal.aleph.{v} 1) :=
    (hasCardinalLT_aleph_one_iff _).2 inferInstance
  have hc : IsCardinalPresentable (cokernel f) (Cardinal.aleph.{v} 1) :=
    isCardinalPresentable_of_isColimit' _ (cokernelIsCokernel f) (Cardinal.aleph.{v} 1) hlt
  exact isCardinalPresentable_of_iso e (Cardinal.aleph.{v} 1)

private def isCountablyPresented (C : Type u) [Category.{v} C] [Preadditive C] :
    ObjectProperty (ModCat.{v} C) :=
  fun F ↦ ∃ (ι κ : Type) (_ : Countable ι) (_ : Countable κ) (Y : κ → C) (Z : ι → C)
    (f : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (Z i)),
    Nonempty (cokernel f ≅ F)

private instance : (isCountablyPresented C).IsClosedUnderIsomorphisms where
  of_iso e := by
    rintro ⟨ι, κ, hι, hκ, Y, Z, f, ⟨ef⟩⟩
    exact ⟨ι, κ, hι, hκ, Y, Z, f, ⟨ef ≪≫ e⟩⟩

private lemma isCountablyPresented_yoneda_obj (X : C) :
    isCountablyPresented C ((yoneda C).obj X) := by
  let f : (∐ fun j : PEmpty ↦ (yoneda C).obj (PEmpty.elim j)) ⟶
      (∐ fun _ : PUnit ↦ (yoneda C).obj X) := 0
  refine ⟨PUnit, PEmpty, inferInstance, inferInstance, PEmpty.elim, fun _ ↦ X, f, ⟨?_⟩⟩
  let e1 : cokernel f ≅ ∐ fun _ : PUnit ↦ (yoneda C).obj X :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f)
      (CokernelCofork.IsColimit.ofπ (𝟙 _) (by simp [f])
        (fun s _ ↦ s) (fun _ _ ↦ by simp) (fun _ _ _ hm ↦ by simpa using hm))
  exact e1 ≪≫ colimit.isoColimitCocone ⟨Cofan.mk ((yoneda C).obj X) (fun _ ↦ 𝟙 _),
    Cofan.IsColimit.mk _ (fun s ↦ s.inj PUnit.unit) (fun s ⟨⟩ ↦ by simp)
      (fun s m hm ↦ by simpa using hm PUnit.unit)⟩

private lemma isCountablyPresented_coproduct {J : Type v} [Countable J]
    (F : J → ModCat.{v} C) (hF : ∀ j, isCountablyPresented C (F j)) :
    isCountablyPresented C (∐ F) := by
  choose ι κ hι hκ Y Z f ef using hF
  obtain ⟨φ, hφ⟩ := exists_injective_nat J
  let S : Type := Set.range φ
  let eJ : J ≃ S := Equiv.ofInjective φ hφ
  let R := fun s : S ↦ ∐ fun k : κ (eJ.symm s) ↦ (yoneda C).obj (Y (eJ.symm s) k)
  let G := fun s : S ↦ ∐ fun i : ι (eJ.symm s) ↦ (yoneda C).obj (Z (eJ.symm s) i)
  let eR : (∐ fun p : Σ s : S, κ (eJ.symm s) ↦ (yoneda C).obj (Y (eJ.symm p.1) p.2)) ≅ ∐ R :=
    (sigmaSigmaIso (fun s ↦ κ (eJ.symm s)) (fun s k ↦ (yoneda C).obj (Y (eJ.symm s) k))).symm
  let eG : (∐ fun p : Σ s : S, ι (eJ.symm s) ↦ (yoneda C).obj (Z (eJ.symm p.1) p.2)) ≅ ∐ G :=
    (sigmaSigmaIso (fun s ↦ ι (eJ.symm s)) (fun s i ↦ (yoneda C).obj (Z (eJ.symm s) i))).symm
  let g : (∐ R) ⟶ (∐ G) := Limits.Sigma.map fun s ↦ f (eJ.symm s)
  let d := eR.hom ≫ g ≫ eG.inv
  refine ⟨Σ s : S, ι (eJ.symm s), Σ s : S, κ (eJ.symm s), inferInstance, inferInstance,
    fun p ↦ Y (eJ.symm p.1) p.2, fun p ↦ Z (eJ.symm p.1) p.2, d, ⟨?_⟩⟩
  let eCok : cokernel d ≅ cokernel g :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel d)
      (CokernelCofork.IsColimit.ofπ (eG.hom ≫ cokernel.π g) (by simp [d])
        (fun s hs ↦ cokernel.desc g (eG.inv ≫ s) (by
          rw [← cancel_epi eR.hom, ← Category.assoc, ← Category.assoc]
          simpa [d] using hs))
        (fun _ _ ↦ by simp)
        (fun _ _ _ hm ↦ coequalizer.hom_ext (by simpa using eG.inv ≫= hm)))
  let φc (s : S) : cokernel (f (eJ.symm s)) ⟶ cokernel g :=
    cokernel.desc (f (eJ.symm s)) (Sigma.ι G s ≫ cokernel.π g) (by
      have h := Sigma.ι R s ≫= cokernel.condition g
      rw [comp_zero, Sigma.ι_map_assoc] at h
      exact h)
  have hcof : IsColimit (Cofan.mk (cokernel g) φc) :=
    TauCeti.isColimitCofanMkCokernelCofork (fun s ↦ cokernelIsCokernel (f (eJ.symm s)))
      (coproductIsCoproduct R) (coproductIsCoproduct G) (fun s ↦ Sigma.ι_map _ s)
      (cokernelIsCokernel g) φc (fun s ↦ cokernel.π_desc _ _ _)
  let hcofJ := Cofan.isColimitOfEquiv (Cofan.mk (cokernel g) φc) hcof eJ
    (fun j ↦ (Classical.choice (ef j)).symm ≪≫ eqToIso (by rw [eJ.symm_apply_apply]))
  exact eCok ≪≫ IsColimit.coconePointUniqueUpToIso hcofJ (coproductIsCoproduct F)

private lemma isCountablyPresented_cokernel {F₁ F₂ : ModCat.{v} C}
    (h₁ : isCountablyPresented C F₁) (h₂ : isCountablyPresented C F₂) (g : F₁ ⟶ F₂) :
    isCountablyPresented C (cokernel g) := by
  obtain ⟨ι₁, κ₁, hι₁, _, _, Z₁, f₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨ι₂, κ₂, hι₂, hκ₂, Y₂, Z₂, f₂, ⟨e₂⟩⟩ := h₂
  let G₁ := ∐ fun a : ι₁ ↦ (yoneda C).obj (Z₁ a)
  let G₂ := ∐ fun i : ι₂ ↦ (yoneda C).obj (Z₂ i)
  let p₁ : G₁ ⟶ F₁ := cokernel.π f₁ ≫ e₁.hom
  let p₂ : G₂ ⟶ F₂ := cokernel.π f₂ ≫ e₂.hom
  have : Projective G₁ := Projective.of_isColimit_cofan (coproductIsCoproduct _)
  let g' : G₁ ⟶ G₂ := Projective.factorThru (p₁ ≫ g) p₂
  have hg' : g' ≫ p₂ = p₁ ≫ g := Projective.factorThru_comp _ _
  let d : (∐ fun k : κ₂ ⊕ ι₁ ↦
      (yoneda C).obj (match k with | Sum.inl j => Y₂ j | Sum.inr a => Z₁ a)) ⟶ G₂ :=
    Sigma.desc fun k ↦ match k with
      | Sum.inl j => Sigma.ι (fun j : κ₂ ↦ (yoneda C).obj (Y₂ j)) j ≫ f₂
      | Sum.inr a => Sigma.ι (fun a : ι₁ ↦ (yoneda C).obj (Z₁ a)) a ≫ g'
  have hd : d ≫ p₂ ≫ cokernel.π g = 0 := by
    refine Sigma.hom_ext _ _ fun k ↦ ?_
    cases k with
    | inl j =>
      rw [Sigma.ι_comp_desc_assoc]
      dsimp only [p₂]
      rw [Category.assoc, Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero, comp_zero]
    | inr a =>
      rw [Sigma.ι_comp_desc_assoc, Category.assoc, reassoc_of% hg', cokernel.condition, comp_zero,
        comp_zero, comp_zero]
  refine ⟨ι₂, κ₂ ⊕ ι₁, hι₂, inferInstance,
    fun k ↦ match k with | Sum.inl j => Y₂ j | Sum.inr a => Z₁ a, Z₂, d, ⟨?_⟩⟩
  refine IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel d)
    (CokernelCofork.IsColimit.ofπ (p₂ ≫ cokernel.π g) hd (fun s hs ↦ ?_) (fun _ _ ↦ ?_)
      (fun _ _ _ hm ↦ ?_))
  · have hf₂ : f₂ ≫ s = 0 := Sigma.hom_ext _ _ fun j ↦ by
      have h := Sigma.ι (fun k ↦
        (yoneda C).obj (match k with | Sum.inl j => Y₂ j | Sum.inr a => Z₁ a)) (Sum.inl j) ≫= hs
      rw [comp_zero, Sigma.ι_comp_desc_assoc] at h
      exact h
    let h' : F₂ ⟶ _ := e₂.inv ≫ cokernel.desc f₂ s hf₂
    have hh' : p₂ ≫ h' = s := by simp [p₂, h']
    refine cokernel.desc g h' ?_
    rw [← cancel_epi p₁, comp_zero, ← reassoc_of% hg', hh']
    exact Sigma.hom_ext _ _ fun a ↦ by
      have h := Sigma.ι (fun k ↦
        (yoneda C).obj (match k with | Sum.inl j => Y₂ j | Sum.inr a => Z₁ a)) (Sum.inr a) ≫= hs
      rw [comp_zero, Sigma.ι_comp_desc_assoc] at h
      exact h
  · simp [p₂]
  · exact coequalizer.hom_ext ((cancel_epi p₂).1 (by simpa [p₂] using hm))

private lemma isCountablyPresented_coequalizer {F₁ F₂ : ModCat.{v} C}
    (h₁ : isCountablyPresented C F₁) (h₂ : isCountablyPresented C F₂) (s t : F₁ ⟶ F₂) :
    isCountablyPresented C (coequalizer s t) := by
  refine (isCountablyPresented C).prop_of_iso ?_ (isCountablyPresented_cokernel h₁ h₂ (s - t))
  refine IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (s - t))
    (CokernelCofork.IsColimit.ofπ (coequalizer.π s t)
      (by rw [Preadditive.sub_comp, sub_eq_zero, coequalizer.condition])
      (fun c hc ↦ coequalizer.desc c (sub_eq_zero.1 (by simpa [Preadditive.sub_comp] using hc)))
      (fun _ _ ↦ coequalizer.π_desc _ _)
      (fun _ _ _ hm ↦ coequalizer.hom_ext (by simpa using hm)))

private lemma isClosedUnderColimitsOfShape_isCountablyPresented
    (J : Type v) [SmallCategory J] (hJ : HasCardinalLT (Arrow J) (Cardinal.aleph.{v} 1)) :
    (isCountablyPresented C).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨hX⟩
    have hArr : Countable (Arrow J) := (hasCardinalLT_aleph_one_iff _).1 hJ
    have hObj : Countable J :=
      Function.Injective.countable (f := fun j : J ↦ Arrow.mk (𝟙 j)) fun j k h ↦
        congrArg Arrow.left h
    have hSig : Countable (Σ p : J × J, p.1 ⟶ p.2) :=
      Equiv.countable_iff (e :=
        { toFun p := Arrow.mk p.2
          invFun u := ⟨⟨u.left, u.right⟩, u.hom⟩
          left_inv _ := rfl
          right_inv _ := rfl }).2 hArr
    have h1 := isCountablyPresented_coproduct
      (fun p : Σ p : J × J, p.1 ⟶ p.2 ↦ hX.diag.obj p.1.1) (fun p ↦ hX.prop_diag_obj p.1.1)
    have h2 := isCountablyPresented_coproduct hX.diag.obj hX.prop_diag_obj
    let cc := colimitCoconeOfCoequalizerAndCoproduct hX.diag
    have hcoeq : isCountablyPresented C cc.cocone.pt := isCountablyPresented_coequalizer h1 h2 _ _
    exact (isCountablyPresented C).prop_of_iso
      (IsColimit.coconePointUniqueUpToIso cc.isColimit hX.isColimit) hcoeq

/-- Over an essentially small preadditive category, `ℵ₁`-presentability of a module is equivalent
to admitting a presentation as the cokernel of a morphism between countable coproducts of
representable modules. -/
theorem isCardinalPresentable_aleph_one_iff [EssentiallySmall.{v} C] (F : ModCat.{v} C) :
    IsCardinalPresentable F (Cardinal.aleph.{v} 1) ↔
      ∃ (ι κ : Type) (_ : Countable ι) (_ : Countable κ) (Y : κ → C) (Z : ι → C)
        (f : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (Z i)),
        Nonempty (cokernel f ≅ F) := by
  refine ⟨fun hF ↦ ?_, fun ⟨_, _, _, _, Y, Z, f, ⟨e⟩⟩ ↦
    isCardinalPresentable_aleph_one_of_cokernel Y Z f e⟩
  obtain ⟨P, hP, hgen, hY⟩ := exists_small_strongGenerator_yoneda (C := C)
  have hYpres : P ≤ isCardinalPresentable (ModCat.{v} C) (Cardinal.aleph.{v} 1) := by
    intro M hM
    obtain ⟨X, ⟨e⟩⟩ := hY M hM
    have : IsFinitelyPresentable.{v} ((yoneda C).obj X) := isFinitelyPresentable_yoneda_obj X
    have : IsCardinalPresentable ((yoneda C).obj X) (Cardinal.aleph.{v} 1) :=
      isCardinalPresentable_of_le _ (Cardinal.aleph0_le_aleph 1)
    exact isCardinalPresentable_of_iso e (Cardinal.aleph.{v} 1)
  have hPQ : P ≤ isCountablyPresented C := by
    intro M hM
    obtain ⟨X, ⟨e⟩⟩ := hY M hM
    exact (isCountablyPresented C).prop_of_iso e (isCountablyPresented_yoneda_obj X)
  have he := IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hgen hYpres
  have hF' := (isCardinalPresentable_iff (κ := Cardinal.aleph.{v} 1) F).2 hF
  rw [he] at hF'
  exact P.colimitsCardinalClosure_le _ isClosedUnderColimitsOfShape_isCountablyPresented hPQ F hF'

end TauCeti.ModCat
