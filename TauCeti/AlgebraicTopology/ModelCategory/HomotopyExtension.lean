/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma

/-!
# Homotopy extension and lifting in the homotopy category

Let `C` be a model category and let `L` be a localization of `C` at its weak equivalences.
If `i : A ⟶ B` is a cofibration between cofibrant objects and `X` is fibrant, then a morphism
`L.obj B ⟶ L.obj X` whose restriction to `A` is the image of a morphism `f` of `C` is the image of
a morphism `B ⟶ X` that restricts to `f` exactly. Dually, for a fibration `p : E ⟶ X` between
fibrant objects and `A` cofibrant, a morphism `L.obj A ⟶ L.obj E` whose composite with `L.map p` is
the image of `f` is the image of a morphism that lifts `f` exactly.

Only `A` is assumed cofibrant in the first statement, since `B` is then cofibrant as well, and only
`X` is assumed fibrant in the second. The proofs represent the morphism of the localization by a
morphism of `C`, and correct it by Mathlib's homotopy extension and covering homotopy properties.

## References

* J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, Proposition A.2.3.1.
-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

universe v u v' u'

variable {C : Type u} [Category.{v} C] [ModelCategory C]

variable {H : Type u'} [Category.{v'} H] (L : C ⥤ H)
  [L.IsLocalization (weakEquivalences C)]

/-- Let `i : A ⟶ B` be a cofibration with `A` cofibrant, let `X` be fibrant and `f : A ⟶ X`. Every
morphism `h : L.obj B ⟶ L.obj X` of the localization with `L.map i ≫ h = L.map f` is the image of a
morphism `g : B ⟶ X` such that `i ≫ g = f` in `C`, not merely up to homotopy. -/
theorem exists_extension_of_map_comp_eq {A B X : C} (i : A ⟶ B) [Cofibration i]
    [IsCofibrant A] [IsFibrant X] (f : A ⟶ X)
    (h : L.obj B ⟶ L.obj X) (hh : L.map i ≫ h = L.map f) :
    ∃ g : B ⟶ X, L.map g = h ∧ i ≫ g = f := by
  have : IsCofibrant B := isCofibrant_of_cofibration i
  obtain ⟨q, hq⟩ := (bijective_rightHomotopyClassToHom L B X).2 h
  obtain ⟨g₀, rfl⟩ := RightHomotopyClass.mk_surjective q
  have hg₀ : L.map g₀ = h := by simpa using hq
  have hrel : RightHomotopyRel (i ≫ g₀) f := by
    apply (RightHomotopyRel.iff_map_eq L A X).2
    simpa only [L.map_comp, hg₀] using hh
  obtain ⟨P, hP, ⟨H⟩⟩ := hrel.exists_good_pathObject
  let _ := hP
  obtain ⟨g, H', hH'⟩ := H.homotopy_extension i g₀
  refine ⟨g, ?_, ?_⟩
  · rw [← hg₀]
    exact ((RightHomotopyRel.iff_map_eq L B X).1 H'.rightHomotopyRel).symm
  · rw [← H'.h₁, ← Category.assoc, hH', H.h₁]

/-- Let `p : E ⟶ X` be a fibration with `X` fibrant, let `A` be cofibrant and `f : A ⟶ X`. Every
morphism `h : L.obj A ⟶ L.obj E` of the localization with `h ≫ L.map p = L.map f` is the image of a
morphism `g : A ⟶ E` such that `g ≫ p = f` in `C`, not merely up to homotopy. -/
theorem exists_lift_of_comp_map_eq {A E X : C} (p : E ⟶ X) [Fibration p]
    [IsFibrant X] [IsCofibrant A] (f : A ⟶ X)
    (h : L.obj A ⟶ L.obj E) (hh : h ≫ L.map p = L.map f) :
    ∃ g : A ⟶ E, L.map g = h ∧ g ≫ p = f := by
  have : IsFibrant E := isFibrant_of_fibration p
  obtain ⟨q, hq⟩ := (bijective_leftHomotopyClassToHom L A E).2 h
  obtain ⟨g₀, rfl⟩ := LeftHomotopyClass.mk_surjective q
  have hg₀ : L.map g₀ = h := by simpa using hq
  have hrel : LeftHomotopyRel (g₀ ≫ p) f := by
    apply (LeftHomotopyRel.iff_map_eq L A X).2
    simpa only [L.map_comp, hg₀] using hh
  obtain ⟨P, hP, ⟨H⟩⟩ := hrel.exists_good_cylinder
  let _ := hP
  obtain ⟨g, H', hH'⟩ := H.covering_homotopy p g₀
  refine ⟨g, ?_, ?_⟩
  · rw [← hg₀]
    exact ((LeftHomotopyRel.iff_map_eq L A E).1 H'.leftHomotopyRel).symm
  · rw [← H'.h₁, Category.assoc, hH', H.h₁]

end HomotopicalAlgebra
