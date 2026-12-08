/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic

/-!
# Nerves of product categories

A string of arrows in a product category `C × D` is a pair of strings of arrows, in `C` and in
`D`. Thus the nerve of `C × D` is the product of the nerves of `C` and `D`, with projections
induced by the two projection functors (`CategoryTheory.nerve.prodComparison`). Under this
identification, the nerve of the diagonal functor `C ⥤ C × C` is the diagonal of the nerve
of `C` (`CategoryTheory.nerve.nerveMap_diag_comp_prodComparison`).
-/

public section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace CategoryTheory.nerve

variable (C D : Type u) [Category.{v} C] [Category.{v} D]

/-- The comparison map from the nerve of `C × D` to the product of the nerves, given by the
nerves of the two projection functors. -/
noncomputable def prodComparison : nerve (C × D) ⟶ nerve C ⊗ nerve D :=
  lift (nerveMap (Prod.fst C D)) (nerveMap (Prod.snd C D))

/-- The first projection of the comparison is the nerve of the first projection functor. -/
@[reassoc (attr := simp)]
lemma prodComparison_fst :
    prodComparison C D ≫ fst _ _ = nerveMap (Prod.fst C D) :=
  lift_fst _ _

/-- The second projection of the comparison is the nerve of the second projection functor. -/
@[reassoc (attr := simp)]
lemma prodComparison_snd :
    prodComparison C D ≫ snd _ _ = nerveMap (Prod.snd C D) :=
  lift_snd _ _

/-- The nerve of a product of categories is the product of the nerves. -/
instance isIso_prodComparison : IsIso (prodComparison C D) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun s t h ↦ ?_, fun p ↦ ⟨p.1.prod' p.2, rfl⟩⟩
  -- The two components of the comparison on a simplex are its composites with the projections.
  have h₁ : s ⋙ Prod.fst C D = t ⋙ Prod.fst C D := (congrArg _root_.Prod.fst h :)
  have h₂ : s ⋙ Prod.snd C D = t ⋙ Prod.snd C D := (congrArg _root_.Prod.snd h :)
  exact congrArg₂ Functor.prod' h₁ h₂

/-- The nerve of the diagonal functor `C ⥤ C × C`, followed by the comparison with the product of
nerves, is the diagonal of the nerve of `C`. -/
@[reassoc (attr := simp)]
lemma nerveMap_diag_comp_prodComparison :
    nerveMap (Functor.diag C) ≫ prodComparison C C = lift (𝟙 (nerve C)) (𝟙 (nerve C)) := by
  -- The composites of the diagonal functor with the two projections are the identity functor,
  -- by definition.
  ext : 1
  · rw [Category.assoc, prodComparison_fst, lift_fst, ← TauCeti.nerveMap_comp,
      show Functor.diag C ⋙ Prod.fst C C = 𝟭 C from rfl, TauCeti.nerveMap_id]
  · rw [Category.assoc, prodComparison_snd, lift_snd, ← TauCeti.nerveMap_comp,
      show Functor.diag C ⋙ Prod.snd C C = 𝟭 C from rfl, TauCeti.nerveMap_id]

end CategoryTheory.nerve
