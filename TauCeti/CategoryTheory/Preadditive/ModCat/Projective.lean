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

open CategoryTheory Limits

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
  obtain ⟨ι, X, ⟨h⟩⟩ := exists_retract_coproduct_yoneda P
  let F (i : ι) := (yoneda C).obj (X i)
  obtain ⟨S, g, hg⟩ :=
    exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor F hU (f ≫ h.i)
  let j := Sigma.map' (Subtype.val : S → ι) (fun a ↦ 𝟙 (F a.val))
  have : IsSplitMono j := isSplitMono_sigmaMap' F Subtype.val Subtype.val_injective
  have hf : f ≫ h.i ≫ retraction j ≫ j = f ≫ h.i := by
    rw [← reassoc_of% hg, IsSplitMono.id_assoc, hg]
  exact ⟨_, isFiniteFree_coproduct_yoneda (fun a : S ↦ X a.val), h.i ≫ retraction j, j ≫ h.r, by
    simpa only [Category.assoc, h.retract, Category.comp_id] using hf =≫ h.r⟩

end TauCeti.ModCat
