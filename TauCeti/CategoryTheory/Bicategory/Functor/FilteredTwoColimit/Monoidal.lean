/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete.PushHom.Monoidal

/-!
# Tensoring representatives in a filtered 2-colimit

Consider two morphisms in a filtered 2-colimit of monoidal categories, both with sources
from stage `i` and targets from stage `j`. Choose representatives at a common stage `k`.
Conjugating their tensor by the transition tensorators gives an arrow at stage `k`
between the images of the source and target tensors.

To define a tensor on morphisms this way, the resulting morphism in the 2-colimit must
depend only on the two original morphisms. `homMk_δ_comp_tensorHom_comp_μ_eq_of_eq` proves this
independence of stage and representatives. This file defines no monoidal structure
on the 2-colimit.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ X, MonoidalCategory (F.obj X)]
  [∀ {X Y : LocallyDiscrete J} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal] [F.IsMonoidal]
  [IsFilteredOrEmpty J] {i j k l : J}
  {X X' : F.obj (.mk i)} {Y Y' : F.obj (.mk j)}
  {a : i ⟶ k} {b : j ⟶ k}
  {φ : (F.map a.toLoc).toFunctor.obj X ⟶ (F.map b.toLoc).toFunctor.obj Y}
  {ψ : (F.map a.toLoc).toFunctor.obj X' ⟶ (F.map b.toLoc).toFunctor.obj Y'}

/-- Refining both representatives along one transition preserves their tensor in the colimit. -/
@[simp]
theorem homMk_δ_comp_tensorHom_pushHom_comp_μ (c : k ⟶ l) (ac : i ⟶ l) (bc : j ⟶ l)
    (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) ac bc
      (δ (F.map ac.toLoc).toFunctor X X' ≫
        (pushHom φ c ac bc ha hb ⊗ₘ pushHom ψ c ac bc ha hb) ≫
          μ (F.map bc.toLoc).toFunctor Y Y') =
    homMk a b (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫
      μ (F.map b.toLoc).toFunctor Y Y') := by
  rw [← pushHom_δ_comp_tensorHom_comp_μ, homMk_pushHom]

/-- Two cospans representing the same pair of arrows give equal tensors in the colimit. -/
theorem homMk_δ_comp_tensorHom_comp_μ_eq_of_eq {a' : i ⟶ l} {b' : j ⟶ l}
    {φ' : (F.map a'.toLoc).toFunctor.obj X ⟶ (F.map b'.toLoc).toFunctor.obj Y}
    {ψ' : (F.map a'.toLoc).toFunctor.obj X' ⟶ (F.map b'.toLoc).toFunctor.obj Y'}
    (hφ : homMk (X := ⟨i, X⟩) (Y := ⟨j, Y⟩) a b φ = homMk a' b' φ')
    (hψ : homMk (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) a b ψ = homMk a' b' ψ') :
    homMk (X := ⟨i, X ⊗ X'⟩) (Y := ⟨j, Y ⊗ Y'⟩) a b
      (δ (F.map a.toLoc).toFunctor X X' ≫ (φ ⊗ₘ ψ) ≫ μ (F.map b.toLoc).toFunctor Y Y') =
    homMk a' b' (δ (F.map a'.toLoc).toFunctor X X' ≫ (φ' ⊗ₘ ψ') ≫
      μ (F.map b'.toLoc).toFunctor Y Y') := by
  -- As in the proof of sum_exists in FilteredTwoColimit.Linear, refine the first equality.
  obtain ⟨m, c, d, ac, bc, ha, hb, ha', hb', e⟩ := homMk_eq_homMk_iff.mp hφ
  rw [← homMk_δ_comp_tensorHom_pushHom_comp_μ c ac bc ha hb,
    ← homMk_δ_comp_tensorHom_pushHom_comp_μ d ac bc ha' hb', e]
  rw [← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a) (b := b) ψ c ac bc ha hb,
    ← homMk_pushHom (X := ⟨i, X'⟩) (Y := ⟨j, Y'⟩) (a := a') (b := b') ψ' d ac bc ha' hb'] at hψ
  simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at hψ ⊢
  obtain ⟨n, u, hu⟩ := ι_map_eq_ι_map_iff.mp hψ
  exact ι_map_eq_ι_map_iff.mpr ⟨n, u, by
    simp only [Functor.map_comp, Functor.Monoidal.map_tensor, hu]⟩

end TauCeti.CategoryTheory.FilteredTwoColimit
