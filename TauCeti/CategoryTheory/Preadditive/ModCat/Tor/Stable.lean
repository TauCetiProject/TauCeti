/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

import TauCeti.CategoryTheory.Exact.Projective

/-!
# Positive-degree `Tor` on the projective stable category

Let `C` be a preadditive category that is essentially small in the universe `w` of the modules.
Positive-degree `Tor` vanishes when the right module is projective
(`TauCeti.ModCat.isZero_tor_succ_of_projective_right`), so `Tor_{n+1}(-, F)` kills every morphism
of right modules that factors through a projective module. Hence the bifunctor `Tor_{n+1}` factors
through the projective stable category of right modules (`TauCeti.ModCat.stableTor`): a stable
morphism `u : G ⟶ G'` induces `Tor_{n+1}(u, F)`, equal to `Tor_{n+1}(g, F)` for every morphism
`g` of right modules representing `u` (`TauCeti.ModCat.stableTor_map_projectiveStableFunctor_map`).

This is how a stable map between finitely presented right modules, such as the
Auslander–Bridger transpose of a stable map, acts on `Tor₁`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Positive-degree `Tor` kills the morphisms of right modules that factor through a projective
module, since it vanishes on projective right modules. -/
theorem projectiveStableIdeal_le_kerIdeal_tor (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableIdeal ≤
      (tor (C := C) (n + 1)).kerIdeal :=
  (ExactStructure.abelian _).projectiveStableIdeal_le_kerIdeal_of_isZero _ fun G hG ↦
    have := (ExactStructure.abelian_isProjective_iff G).1 hG
    Functor.isZero _ fun F ↦ isZero_tor_succ_of_projective_right G F n

variable (C) in
/-- **`Tor` on the projective stable category.** Positive-degree `Tor`, as a bifunctor whose
first argument is a right module up to maps factoring through projective modules. -/
@[expose]
def stableTor (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).ProjectiveStableCategory ⥤
      ModCat.{w} C ⥤ AddCommGrpCat.{w} :=
  (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableIdeal.lift (tor (n + 1))
    (projectiveStableIdeal_le_kerIdeal_tor n)

instance (n : ℕ) : (stableTor.{w} C n).Additive := by
  unfold stableTor
  infer_instance

/-- `Tor` on the projective stable category restricts to `Tor` along the stable quotient. -/
theorem projectiveStableFunctor_comp_stableTor (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor ⋙ stableTor C n =
      tor (n + 1) :=
  Quotient.lift_spec _ _ fun _ _ _ _ h ↦
    MorphismIdeal.map_eq_of_rel _ _ (projectiveStableIdeal_le_kerIdeal_tor n) h

/-- `Tor` on the projective stable category takes the class of a right module to `Tor` of that
module. -/
@[simp]
theorem stableTor_obj_projectiveStableFunctor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (stableTor C n).obj ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.obj G) =
      (tor (n + 1)).obj G :=
  (rfl)

/-- A stable map acts on `Tor` as any morphism of right modules representing it. -/
@[simp]
theorem stableTor_map_projectiveStableFunctor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') :
    (stableTor C n).map ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map g) =
      (tor (n + 1)).map g :=
  Quotient.lift_map_functor_map _ _
    (fun _ _ _ _ h ↦ MorphismIdeal.map_eq_of_rel _ _ (projectiveStableIdeal_le_kerIdeal_tor n) h) g

end TauCeti.ModCat
