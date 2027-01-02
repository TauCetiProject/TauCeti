/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Basic

import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The telescope short complex of a sequential diagram

Let `D : ℕ ⥤ C` be a sequential diagram in a preadditive category whose stages have a coproduct.
The *telescope map* `∐ D.obj ⟶ ∐ D.obj` (`CategoryTheory.Functor.telescopeMap`) is the identity
minus the successor transition on each summand. For a cocone `c` over `D`, the *telescope* is the
short complex `∐ D.obj ⟶ ∐ D.obj ⟶ c.pt` (`CategoryTheory.Functor.telescopeShortComplex`). Its first
map is the telescope map, and its second map is induced by the legs of `c`.

For an additive functor, the coproduct comparison intertwines the telescope maps
(`CategoryTheory.Functor.telescopeMap_sigmaComparison`) when the two coproducts exist.

The telescope map determines the components of a map to the coproduct one after the other
(`CategoryTheory.Functor.comp_π_eq_zero_of_comp_telescopeMap`). If the composite of the telescope
map with a map `p : ∐ D.obj ⟶ H` is zero, then the components of `p` are compatible with all
transition maps of `D` (`CategoryTheory.Functor.map_comp_ι_comp_of_telescopeMap_comp_eq_zero`).

When `c` is a colimit cocone in an abelian category with exact sequential colimits, the telescope
is short exact (`CategoryTheory.Functor.shortExact_telescopeShortComplex_of_exact` in
`TauCeti.CategoryTheory.Abelian.Telescope`). The module case is also available as
`ModuleCat.shortExact_telescopeShortComplex`, and it transfers along additive functors to modules
that preserve the relevant colimits (`CategoryTheory.Functor.shortExact_map_telescopeShortComplex`).
This is the sequence used to pass from the stages to their colimit in a triangulated category, as
in Stacks, Lemma 13.33.7 (Tag 0949).

## References

* J. Milnor, *On axiomatic homology theory*, Pacific J. Math. 12 (1962), 337–341.
* [Stacks: Derived Categories, Lemma 13.33.7, Tag 0949](https://stacks.math.columbia.edu/tag/0949)
-/

public section

noncomputable section

namespace CategoryTheory

open Limits

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] (D : ℕ ⥤ C) [HasCoproduct D.obj]

/-- The telescope map of a sequential diagram: the identity minus the transition maps. -/
def telescopeMap : ∐ D.obj ⟶ ∐ D.obj :=
  Sigma.desc fun i ↦ Sigma.ι D.obj i -
    D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1)

/-- On each summand, the telescope map subtracts the transition to the next stage. -/
@[reassoc (attr := simp)]
theorem ι_telescopeMap (i : ℕ) : Sigma.ι D.obj i ≫ D.telescopeMap =
    Sigma.ι D.obj i - D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1) :=
  Sigma.ι_comp_desc _ _

/-- The coproduct comparison commutes with the telescope maps. -/
@[reassoc]
theorem telescopeMap_sigmaComparison {E : Type*} [Category* E] [Preadditive E]
    (F : C ⥤ E) [F.Additive] (X : ℕ ⥤ C) [HasCoproduct X.obj]
    [hX : HasCoproduct (X ⋙ F).obj] :
    -- The comparison uses the image family in its pointwise form.
    letI : HasCoproduct (fun n ↦ F.obj (X.obj n)) := hX
    (X ⋙ F).telescopeMap ≫ sigmaComparison F X.obj =
      sigmaComparison F X.obj ≫ F.map X.telescopeMap := by
  apply Sigma.hom_ext
  intro n
  rw [← Category.assoc, ι_telescopeMap, Preadditive.sub_comp, Category.assoc]
  dsimp only [Functor.comp]
  simp only [ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc]
  rw [← F.map_comp (Sigma.ι X.obj n) X.telescopeMap, ι_telescopeMap, F.map_sub, F.map_comp]

/-- The first component of the telescope map is the projection to the first stage. -/
@[reassoc (attr := simp)]
theorem telescopeMap_π_zero : D.telescopeMap ≫ Sigma.π D.obj 0 = Sigma.π D.obj 0 := by
  apply Sigma.hom_ext
  intro i
  rw [ι_telescopeMap_assoc, Preadditive.sub_comp, Category.assoc,
    Sigma.ι_π_of_ne D.obj i.succ_ne_zero, comp_zero, sub_zero]

/-- The components of the telescope map at the later stages. -/
@[reassoc (attr := simp)]
theorem telescopeMap_π_succ (m : ℕ) : D.telescopeMap ≫ Sigma.π D.obj (m + 1) =
    Sigma.π D.obj (m + 1) - Sigma.π D.obj m ≫ D.map (homOfLE (m.le_add_right 1)) := by
  apply Sigma.hom_ext
  intro i
  rw [ι_telescopeMap_assoc, Preadditive.sub_comp, Category.assoc, Preadditive.comp_sub]
  congr 1
  by_cases h : i = m
  · subst h
    simp
  · rw [Sigma.ι_π_of_ne D.obj (fun h' ↦ h (Nat.succ_injective h')), comp_zero,
      Sigma.ι_π_of_ne_assoc D.obj h, zero_comp]

variable (c : Cocone D)

/-- The telescope short complex `∐ D.obj ⟶ ∐ D.obj ⟶ c.pt` of a cocone `c` over a sequential
diagram `D`. Its first map is the telescope map of `D`, and its second map is induced by the legs of
`c`. -/
def telescopeShortComplex : ShortComplex C :=
  ShortComplex.mk (X₃ := c.pt) D.telescopeMap
    (Sigma.desc fun i ↦ c.ι.app i) (by
      apply Sigma.hom_ext
      intro i
      simp [Preadditive.sub_comp])

/-- The source of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₁ : (D.telescopeShortComplex c).X₁ = ∐ D.obj := (rfl)

/-- The middle object of the telescope is the coproduct of the stages. -/
@[simp]
theorem telescopeShortComplex_X₂ : (D.telescopeShortComplex c).X₂ = ∐ D.obj := (rfl)

/-- The target of the telescope is the point of the cocone. -/
@[simp]
theorem telescopeShortComplex_X₃ : (D.telescopeShortComplex c).X₃ = c.pt := (rfl)

/-- The first map of the telescope is the telescope map. -/
theorem telescopeShortComplex_f :
    (D.telescopeShortComplex c).f =
      eqToHom (D.telescopeShortComplex_X₁ c) ≫ D.telescopeMap ≫
        eqToHom (D.telescopeShortComplex_X₂ c).symm := by
  rw [← cancel_epi (eqToHom (D.telescopeShortComplex_X₁ c).symm)]
  apply Sigma.hom_ext
  intro i
  simp [telescopeShortComplex]

/-- On each summand, the first telescope map subtracts the transition to its successor. -/
@[reassoc (attr := simp)]
theorem ι_telescopeShortComplex_f (i : ℕ) :
    Sigma.ι D.obj i ≫ eqToHom (D.telescopeShortComplex_X₁ c).symm ≫
        (D.telescopeShortComplex c).f ≫ eqToHom (D.telescopeShortComplex_X₂ c) =
      Sigma.ι D.obj i - D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1) := by
  simp [telescopeShortComplex]

/-- The second telescope map is induced by the cocone legs. -/
theorem telescopeShortComplex_g :
    (D.telescopeShortComplex c).g =
      eqToHom (D.telescopeShortComplex_X₂ c) ≫ Sigma.desc (fun i ↦ c.ι.app i) ≫
        eqToHom (D.telescopeShortComplex_X₃ c).symm := by
  rw [← cancel_epi (eqToHom (D.telescopeShortComplex_X₂ c).symm)]
  apply Sigma.hom_ext
  intro i
  simp [telescopeShortComplex]

/-- On each summand, the second telescope map is the corresponding leg of the cocone. -/
@[reassoc (attr := simp)]
theorem ι_telescopeShortComplex_g (i : ℕ) :
    Sigma.ι D.obj i ≫ eqToHom (D.telescopeShortComplex_X₂ c).symm ≫
        (D.telescopeShortComplex c).g ≫ eqToHom (D.telescopeShortComplex_X₃ c) =
      c.ι.app i := by
  simp [telescopeShortComplex]

variable {D}

/-- If the components of `u ≫ D.telescopeMap` at the stages `i ≤ j` are zero, then the component of
`u` at the stage `j` is zero. -/
theorem comp_π_eq_zero_of_comp_telescopeMap {K : C} {u : K ⟶ ∐ D.obj} {j : ℕ}
    (h : ∀ i ≤ j, u ≫ D.telescopeMap ≫ Sigma.π D.obj i = 0) : u ≫ Sigma.π D.obj j = 0 := by
  induction j with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    simpa [reassoc_of% ih fun i hi ↦ h i (hi.trans m.le_succ)] using h (m + 1) le_rfl

/-- If the maps from `K` to the coproduct of the stages are determined by their components, then
composition with the telescope map is injective on these maps. -/
theorem eq_zero_of_comp_telescopeMap_eq_zero {K : C}
    (hK : ∀ u : K ⟶ ∐ D.obj, (∀ j, u ≫ Sigma.π D.obj j = 0) → u = 0) {u : K ⟶ ∐ D.obj}
    (h : u ≫ D.telescopeMap = 0) : u = 0 :=
  hK u fun _ ↦ comp_π_eq_zero_of_comp_telescopeMap fun _ _ ↦ by rw [reassoc_of% h, zero_comp]

/-- If the composite of the telescope map with `p` is zero, then the components of `p` are
compatible with the transition maps. -/
@[reassoc]
theorem map_comp_ι_comp_of_telescopeMap_comp_eq_zero {H : C} {p : ∐ D.obj ⟶ H}
    (hp : D.telescopeMap ≫ p = 0) {n m : ℕ} (hnm : n ≤ m) :
    D.map (homOfLE hnm) ≫ Sigma.ι D.obj m ≫ p = Sigma.ι D.obj n ≫ p := by
  let c : Cocone D := ⟨H, NatTrans.ofSequence (fun i ↦ Sigma.ι D.obj i ≫ p) fun i ↦ by
    have h := congrArg (Sigma.ι D.obj i ≫ ·) hp
    rw [ι_telescopeMap_assoc, comp_zero, Preadditive.sub_comp, sub_eq_zero, Category.assoc] at h
    simpa using h.symm⟩
  simpa [c] using c.w (homOfLE hnm)

end Functor

end CategoryTheory
