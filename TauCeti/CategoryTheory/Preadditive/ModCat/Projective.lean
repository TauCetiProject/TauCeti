/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree

import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation

/-!
# Projective modules over a preadditive category

Projective modules over an essentially small preadditive category are retracts of small
coproducts of representable modules. Consequently a map from a finitely generated module into
a projective module is fixed by an endomorphism factoring through a finite free module.
-/

public section

open CategoryTheory Limits Opposite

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
    exists_factorization_through_finiteSubcoproduct_of_yoneda_obj F (Sigma.ι G i ≫ π ≫ f ≫ h.i)
  let T := Finset.univ.biUnion S
  let H (A : Finset (Discrete ι)) (a : A) := F a.val.as
  let j (A : Finset (Discrete ι)) : (∐ H A) ⟶ ∐ F :=
    Sigma.map' (fun a : A ↦ a.val.as) (fun a ↦ 𝟙 (F a.val.as))
  have : IsSplitMono (j T) :=
    isSplitMono_sigmaMap' F (fun a : T ↦ a.val.as) (fun _ _ h ↦ Subtype.ext (Discrete.ext h))
  let p := retraction (j T)
  have hjp : j T ≫ p = 𝟙 (∐ H T) := IsSplitMono.id (j T)
  have hj (i : Fin n) : ∃ b : G i ⟶ ∐ H T, b ≫ j T = Sigma.ι G i ≫ π ≫ f ≫ h.i := by
    have hi : S i ≤ T := Finset.subset_biUnion_of_mem S (Finset.mem_univ i)
    let k : (∐ H (S i)) ⟶ ∐ H T :=
      Sigma.map' (fun a : S i ↦ ⟨a.val, hi a.property⟩) (fun a ↦ 𝟙 (F a.val.as))
    have hw : k ≫ j T = j (S i) := by
      simp only [k, j, Sigma.map'_comp_map', Function.comp_def]
      exact congrArg (Sigma.map' (fun a : S i ↦ a.val.as))
        (funext fun a ↦ Category.id_comp (𝟙 (F a.val.as)))
    exact ⟨g i ≫ k, by simpa only [Category.assoc, hw] using hg i⟩
  have hf : f ≫ h.i ≫ p ≫ j T = f ≫ h.i := by
    apply (cancel_epi π).mp
    apply Sigma.hom_ext
    intro i
    obtain ⟨b, hb⟩ := hj i
    simp only [← reassoc_of% hb, reassoc_of% hjp, ← hb]
  exact ⟨∐ H T, isFiniteFree_coproduct_yoneda (fun a : T ↦ X a.val.as), h.i ≫ p, j T ≫ h.r, by
    simpa only [Category.assoc, h.retract, Category.comp_id] using hf =≫ h.r⟩

end TauCeti.ModCat
