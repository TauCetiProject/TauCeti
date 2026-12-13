/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

/-!
# Positive-degree `Tor` on the projective stable category

Let `C` be a preadditive category that is essentially small in the universe `w` of the modules.
Positive-degree `Tor` vanishes when the right module is projective
(`TauCeti.ModCat.isZero_tor_succ_of_projective_right`), so `Tor_{n+1}(-, F)` kills every morphism
of right modules that factors through a projective module. Hence the bifunctor `Tor_{n+1}` factors
through the projective stable category of right modules (`TauCeti.ModCat.stableTorSucc`, whose
degree argument `n` stands for `Tor_{n+1}`): a stable morphism `u : G ⟶ G'` induces
`Tor_{n+1}(u, F)`, equal to `Tor_{n+1}(g, F)` for every morphism `g` of right modules representing
`u` (`TauCeti.ModCat.stableTorSucc_map_projectiveStableFunctor_map`).

This is how a stable map between finitely presented right modules, such as the
Auslander–Bridger transpose of a stable map, acts on `Tor₁`.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Positive-degree `Tor`, here `Tor_{n+1}`, kills the morphisms of right modules that factor
through a projective module, since it vanishes on projective right modules. -/
theorem projectiveStableIdeal_le_kerIdeal_tor_succ (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableIdeal ≤
      (tor (C := C) (n + 1)).kerIdeal :=
  -- Specialize the general kernel bound for factorization ideals to the projective objects.
  MorphismIdeal.le_def.2 fun _ _ _ hf ↦ MorphismIdeal.le_def.1
    ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).isProjective.factorIdeal_le_kerIdeal _
      fun G hG ↦
        have := (ExactStructure.abelian_isProjective_iff G).1 hG
        Functor.isZero _ fun F ↦ isZero_tor_succ_of_projective_right G F n)
    _ (ObjectProperty.mem_factorIdeal_of_factorsThrough
      ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).mem_projectiveStableIdeal_iff.1 hf))

variable (C) in
/-- **`Tor_{n+1}` on the projective stable category.** The bifunctor `Tor_{n+1}`, whose first
argument is a right module up to maps factoring through projective modules. The degree is
shifted: `stableTorSucc C n` descends `tor (n + 1)`, so `stableTorSucc C 0` computes `Tor₁`. -/
@[expose]
def stableTorSucc (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).ProjectiveStableCategory ⥤
      ModCat.{w} C ⥤ AddCommGrpCat.{w} :=
  (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableIdeal.lift (tor (n + 1))
    (projectiveStableIdeal_le_kerIdeal_tor_succ n)

instance (n : ℕ) : (stableTorSucc.{w} C n).Additive := by
  unfold stableTorSucc
  infer_instance

/-- `Tor_{n+1}(G, -)` is additive in the left module for every stable right module `G`. -/
instance (n : ℕ) (G : (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).ProjectiveStableCategory) :
    ((stableTorSucc C n).obj G).Additive :=
  inferInstanceAs ((tor (n + 1)).obj G.as).Additive

/-- `stableTorSucc C n` restricts to `Tor_{n+1}` along the stable quotient. -/
theorem projectiveStableFunctor_comp_stableTorSucc (n : ℕ) :
    (ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor ⋙ stableTorSucc C n =
      tor (n + 1) :=
  Quotient.lift_spec _ _ fun _ _ _ _ h ↦
    MorphismIdeal.map_eq_of_rel _ _ (projectiveStableIdeal_le_kerIdeal_tor_succ n) h

/-- `stableTorSucc C n` takes the class of a right module `G` to `Tor_{n+1}(G, -)`. -/
@[simp]
theorem stableTorSucc_obj_projectiveStableFunctor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (stableTorSucc C n).obj
        ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.obj G) =
      (tor (n + 1)).obj G :=
  (rfl)

/-- A stable map acts on `Tor_{n+1}` through `stableTorSucc C n` as any morphism of right modules
representing it. -/
@[simp]
theorem stableTorSucc_map_projectiveStableFunctor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ}
    (g : G ⟶ G') :
    (stableTorSucc C n).map
        ((ExactStructure.abelian (ModCat.{w} Cᵒᵖ)).projectiveStableFunctor.map g) =
      (tor (n + 1)).map g :=
  Quotient.lift_map_functor_map _ _
    (fun _ _ _ _ h ↦ MorphismIdeal.map_eq_of_rel _ _ (projectiveStableIdeal_le_kerIdeal_tor_succ n)
      h) g

end TauCeti.ModCat
