/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree

import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Projective modules over a preadditive category

Projective modules over an essentially small preadditive category are retracts of small
coproducts of representable modules. Consequently a map from a finitely generated module into
a projective module is fixed by an endomorphism factoring through a finite free module.
-/

public section

open CategoryTheory Limits Opposite
open CoproductsFromFiniteFiltered

universe v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Over an essentially small preadditive category, a map from a finitely generated module
into a projective module is fixed by an endomorphism of the projective module factoring
through a finite free module. -/
theorem exists_finiteFree_factorization_fixing_map_of_projective [EssentiallySmall.{v} C]
    {U P : ModCat.{v} C} [Projective P] (hU : IsFinitelyGeneratedFunctor U.obj) (f : U ⟶ P) :
    ∃ (V : ModCat.{v} C) (_ : isFiniteFree C V) (s : P ⟶ V) (r : V ⟶ P),
      f ≫ s ≫ r = f := by
  classical
  obtain ⟨ι, X, ⟨h⟩⟩ := exists_retract_coproduct_yoneda P
  let F (i : ι) := (yoneda C).obj (X i)
  obtain ⟨n, Y, q, hq⟩ := isFinitelyGeneratedFunctor_def.mp hU
  let G := (yoneda C).obj ∘ Y
  let I := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  let π : (∐ G) ⟶ U := I.preimage ((asIso (sigmaComparison I G)).inv ≫ q)
  have : Epi π := I.epi_of_epi_map (by
    simpa only [π, Functor.map_preimage] using epi_comp (asIso (sigmaComparison I G)).inv q)
  choose S g hg using fun i ↦
    exists_yoneda_factorization_finiteSubcoproduct F (Sigma.ι G i ≫ π ≫ f ≫ h.i)
  let T := Finset.univ.biUnion S
  let D := liftToFinsetObj (Discrete.functor F)
  let H (a : T) := F a.val.as
  let j : (∐ H) ⟶ ∐ F := (finiteSubcoproductsCocone F).ι.app T
  let p : (∐ F) ⟶ ∐ H := Sigma.desc fun i ↦
    if hi : Discrete.mk i ∈ T then Sigma.ι H ⟨Discrete.mk i, hi⟩ else 0
  have hjp : j ≫ p = 𝟙 (∐ H) := by
    have hj : j = Sigma.desc (fun a : T ↦ Sigma.ι F a.val.as) :=
      finiteSubcoproductsCocone_ι_app F T
    rw [hj]
    refine Sigma.hom_ext (f := H) _ _ fun a ↦ ?_
    simp only [Sigma.ι_comp_desc_assoc, Category.comp_id, p, Sigma.ι_comp_desc]
    exact dite_eq_left a.property
  have hj (i : Fin n) : ∃ b : G i ⟶ ∐ H, b ≫ j = Sigma.ι G i ≫ π ≫ f ≫ h.i := by
    have hi : S i ≤ T := Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
    let k : D.obj (S i) ⟶ ∐ H := D.map (homOfLE hi)
    have hw : k ≫ j = (finiteSubcoproductsCocone F).ι.app (S i) :=
      (finiteSubcoproductsCocone F).w (homOfLE hi)
    exact ⟨g i ≫ k, by
      rw [Category.assoc, hw]
      exact hg i⟩
  have hf : f ≫ h.i ≫ p ≫ j = f ≫ h.i := by
    apply (cancel_epi π).mp
    apply Sigma.hom_ext
    intro i
    obtain ⟨b, hb⟩ := hj i
    simp only [← reassoc_of% hb, reassoc_of% hjp, ← hb]
  exact ⟨∐ H, isFiniteFree_coproduct_yoneda (fun a : T ↦ X a.val.as), h.i ≫ p, j ≫ h.r, by
    simpa only [Category.assoc, h.retract, Category.comp_id] using hf =≫ h.r⟩

end TauCeti.ModCat
