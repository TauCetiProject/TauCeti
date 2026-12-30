/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit

/-!
# Tensoring representatives in a filtered 2-colimit

Suppose the stages are monoidal, the transitions are strong monoidal and their
composition comparisons respect the tensorators. Represent two arrows at one stage,
with both sources from stage `i` and both targets from stage `j`. Conjugating their
tensor by the tensorators gives an arrow between the images of the two tensors.
`homMk_tensorHom_eq_of_eq` shows that this arrow is independent of the representatives.

The proof follows the common refinement argument for addition in
`TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Linear`.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ i : J, MonoidalCategory (F.obj (.mk i))]
  [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Monoidal]
  [IsFilteredOrEmpty J] {i j k l : J}
  {X X' : F.obj (.mk i)} {Y Y' : F.obj (.mk j)}
  (hμ : ∀ {s t u : J} (a : s ⟶ t) (c : t ⟶ u) (ac : s ⟶ u) (ha : a ≫ c = ac)
    (A B : F.obj (.mk s)),
    μ (F.map ac.toLoc).toFunctor A B ≫ (F.compIso a c ac ha (A ⊗ B)).hom =
      ((F.compIso a c ac ha A).hom ⊗ₘ (F.compIso a c ac ha B).hom) ≫
        μ (F.map c.toLoc).toFunctor _ _ ≫
          (F.map c.toLoc).toFunctor.map (μ (F.map a.toLoc).toFunctor A B))
  {a : i ⟶ k} {b : j ⟶ k}
  {φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y}
  {ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y'}

include hμ

/-- Refining both representatives along one transition preserves their tensor in the colimit. -/
theorem homMk_tensorHom_pushHom (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l)
    (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) ac bc
      (δ (F.map ac.toLoc).toFunctor X X' ≫
        (pushHom φ c ac bc ha hb ⊗ₘ pushHom ψ c ac bc ha hb) ≫
          μ (F.map bc.toLoc).toFunctor Y Y') =
    homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map b.toLoc).toFunctor Y Y') := by
  rw [← homMk_pushHom (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) (a := a) (b := b)
    (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map b.toLoc).toFunctor Y Y') c ac bc ha hb]
  apply congrArg (homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) ac bc)
  rw [← cancel_epi (μ (F.map ac.toLoc).toFunctor X X'),
    ← cancel_mono (F.compIso b c bc hb (Y ⊗ Y')).hom]
  simp only [pushHom_eq, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.Monoidal.μ_δ_assoc, hμ b c bc hb, ← tensorHom_comp_tensorHom_assoc]
  rw [← Category.assoc (μ (F.map ac.toLoc).toFunctor X X'), hμ a c ac ha]
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.μ_δ_map_assoc,
    Iso.inv_hom_id, Category.comp_id, μ_natural_assoc, tensorHom_comp_tensorHom_assoc]

/-- Two cospans representing the same pair of arrows give equal tensors in the colimit. -/
theorem homMk_tensorHom_eq_of_eq {a' : i ⟶ l} {b' : j ⟶ l}
    {φ' : (F.map a'.toLoc).toFunctor.obj X ⟶ (F.map b'.toLoc).toFunctor.obj Y}
    {ψ' : (F.map a'.toLoc).toFunctor.obj X' ⟶ (F.map b'.toLoc).toFunctor.obj Y'}
    (hφ : homMk (X := ⟨i, X⟩) (Y := ⟨j, Y⟩) a b φ = homMk a' b' φ')
    (hψ : homMk (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) a b ψ = homMk a' b' ψ') :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) a b
      (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫ μ (F.map b.toLoc).toFunctor Y Y') =
    homMk a' b' (δ (F.map a'.toLoc).toFunctor X X' ≫ (φ' ⊗ₘ ψ') ≫
      μ (F.map b'.toLoc).toFunctor Y Y') := by
  obtain ⟨m, c, d, ac, bc, ha, hb, ha', hb', e⟩ := homMk_eq_homMk_iff.mp hφ
  rw [← homMk_tensorHom_pushHom hμ c ac bc ha hb,
    ← homMk_tensorHom_pushHom hμ d ac bc ha' hb', e]
  rw [← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a) (b := b) ψ c ac bc ha hb,
    ← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a') (b := b') ψ' d ac bc ha' hb'] at hψ
  simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at hψ ⊢
  obtain ⟨n, u, hu⟩ := ι_map_eq_ι_map_iff.mp hψ
  exact ι_map_eq_ι_map_iff.mpr ⟨n, u, by
    simp only [Functor.map_comp, Functor.Monoidal.map_tensor, hu]⟩

end TauCeti.CategoryTheory.FilteredTwoColimit
