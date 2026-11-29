/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree

import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Projective modules over a preadditive category

Projective modules over an essentially small preadditive category are retracts of small
coproducts of representable modules. Consequently a map from a representable into a projective
module is fixed by an endomorphism factoring through a finite coproduct of representables.

See B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §3, pp. 15–16.
-/

public section

open CategoryTheory Limits Opposite
open CoproductsFromFiniteFiltered

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A projective module is a retract of a small coproduct of representables. -/
theorem exists_retract_coproduct_yoneda [EssentiallySmall.{v} C]
    (P : ModCat.{v} C) [Projective P] :
    ∃ (ι : Type v) (X : ι → C), Nonempty (Retract P (∐ fun i ↦ (yoneda C).obj (X i))) := by
  let e := equivSmallModel.{v} C
  let ι := Σ X : SmallModel.{v} C, P.obj.obj (op (e.inverse.obj X))
  let X (i : ι) := e.inverse.obj i.1
  let F (i : ι) := (yoneda C).obj (X i)
  let p : (∐ F) ⟶ P := Sigma.desc fun i ↦ yonedaHomEquiv.symm i.2
  have : Epi p := by
    constructor
    intro M a b hab
    apply isSeparating_yoneda a b
    rintro _ ⟨Y⟩ f
    let g := (yoneda C).map (e.unitIso.app Y).inv
    let i : ι := ⟨e.functor.obj Y, yonedaHomEquiv (g ≫ f)⟩
    have hi : Sigma.ι F i ≫ p = g ≫ f := by
      simp [p, i]
    apply (cancel_epi g).1
    simpa only [← Category.assoc, hi] using
      congrArg (Sigma.ι F i ≫ ·) hab
  exact ⟨ι, X, ⟨⟨Projective.factorThru (𝟙 P) p, p, Projective.factorThru_comp _ _⟩⟩⟩

/-- A map from a representable into a projective module is fixed by an endomorphism
of the projective module factoring through a finite free module. -/
theorem exists_finiteFree_factors_of_projective [EssentiallySmall.{v} C]
    {P : ModCat.{v} C} [Projective P] {Y : C} (f : (yoneda C).obj Y ⟶ P) :
    ∃ (V : ModCat.{v} C) (_ : isFiniteFree C V) (s : P ⟶ V) (r : V ⟶ P),
      f ≫ s ≫ r = f := by
  classical
  obtain ⟨ι, X, ⟨h⟩⟩ := exists_retract_coproduct_yoneda P
  let F (i : ι) := (yoneda C).obj (X i)
  let t := finiteSubcoproductsCocone F
  let E := forgetEval Y
  obtain ⟨S, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (isColimitFiniteSubproductsCocone F)) (yonedaHomEquiv (f ≫ h.i))
  let V := ∐ fun a : S ↦ F a.val.as
  let j : V ⟶ ∐ F := t.ι.app S
  let p : (∐ F) ⟶ V := Sigma.desc fun i ↦
    if hi : Discrete.mk i ∈ S then Sigma.ι (fun a : S ↦ F a.val.as) ⟨Discrete.mk i, hi⟩ else 0
  have hjp : j ≫ p = 𝟙 V := by
    apply Sigma.hom_ext
    intro a
    -- Express the cocone leg as a coproduct descent to compute it on the summand.
    change Sigma.ι (fun a : S ↦ F a.val.as) a ≫
      Sigma.desc (fun a : S ↦ Sigma.ι F a.val.as) ≫ p =
        Sigma.ι (fun a : S ↦ F a.val.as) a ≫ 𝟙 _
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    dsimp only [p]
    rw [Sigma.ι_comp_desc]
    exact dite_eq_left a.property
  let z : V.obj.obj (op Y) := y
  let d : (yoneda C).obj Y ⟶ V := yonedaHomEquiv.symm z
  have hd : d ≫ j = f ≫ h.i := by
    apply yonedaHomEquiv.injective
    dsimp only [d]
    rw [yonedaHomEquiv_comp, AddEquiv.apply_symm_apply, ← forgetEval_map_apply]
    rwa [Functor.mapCocone_ι_app] at hy
  have hV : isFiniteFree C V := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    exact isFiniteFree_def.mpr ⟨n, (fun a : S ↦ X a.val.as) ∘ e.symm,
      ⟨(Sigma.reindex e.symm (fun a : S ↦ F a.val.as)).symm⟩⟩
  refine ⟨V, hV, h.i ≫ p, j ≫ h.r, ?_⟩
  calc
    f ≫ (h.i ≫ p) ≫ j ≫ h.r = (f ≫ h.i) ≫ p ≫ j ≫ h.r := by simp only [Category.assoc]
    _ = d ≫ j ≫ h.r := by rw [← hd, Category.assoc, reassoc_of% hjp]
    _ = f := by rw [← Category.assoc, hd, Category.assoc, h.retract, Category.comp_id]

end TauCeti.ModCat
