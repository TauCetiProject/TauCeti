/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import TauCeti.CategoryTheory.Adjunction.Full

/-!
# The connecting morphism of the triangle on the unit of an adjunction

Let `L ⊣ R` be an adjunction with `L : D ⥤ C`, `D` pretriangulated and `R` full, and let
`ε : F ⟶ 𝟭 D` be a natural transformation. Suppose that for each `X` the morphisms
`F X ⟶ X ⟶ R (L X)` given by `ε` and the unit are a part of a distinguished triangle. Then the
connecting morphism `R (L X) ⟶ (F X)⟦1⟧` is unique and natural in `X`. So the triangles are
functorial in `X`, by `CategoryTheory.Pretriangulated.Triangle.functorMk`.

The triangles of a localization functor and the two triangles of a recollement have this form.

## Main definitions

* `CategoryTheory.Adjunction.unitδ`: the connecting morphisms, as a natural transformation.

## Main results

* `CategoryTheory.Adjunction.mor₃_comm_of_distinguished_unit`: the connecting morphisms of two such
  triangles are compatible with morphisms of their first two objects.
* `CategoryTheory.Adjunction.mk_unitδ_app_distinguished`: the triangles are distinguished.
* `CategoryTheory.Adjunction.eq_unitδ_app`: the uniqueness of the connecting morphism.

## References

* A. A. Beilinson, J. Bernstein and P. Deligne, *Faisceaux pervers*, Astérisque 100 (1982),
  Corollaire 1.1.10, p. 24. It rests on Proposition 1.1.9, where erratum 5 of the 2018 edition
  (p. 174) corrects the axiom cited on the last line of p. 23 from TR 2 to TR 3.
* [H. Krause, *Localization theory for triangulated categories*,
  Section 4.11](https://arxiv.org/abs/0806.1324v2)
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R) [R.Full]

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `L ⊣ R` with `R` full, and let `A ⟶ X ⟶ R (L X) ⟶ A⟦1⟧` and `B ⟶ Y ⟶ R (L Y) ⟶ B⟦1⟧` be
distinguished triangles whose second morphisms are the units. The third morphisms are compatible
with every commutative square between the first morphisms. -/
theorem mor₃_comm_of_distinguished_unit {A B X Y : D} {u : A ⟶ X} {v : B ⟶ Y}
    {a : A ⟶ B} {f : X ⟶ Y}
    (w : u ≫ f = a ≫ v) {δ : R.obj (L.obj X) ⟶ A⟦(1 : ℤ)⟧} {δ' : R.obj (L.obj Y) ⟶ B⟦(1 : ℤ)⟧}
    (h : Triangle.mk u (adj.unit.app X) δ ∈ distTriang D)
    (h' : Triangle.mk v (adj.unit.app Y) δ' ∈ distTriang D) :
    R.map (L.map f) ≫ δ' = δ ≫ a⟦(1 : ℤ)⟧' := by
  obtain ⟨c, hc, hc'⟩ := complete_distinguished_triangle_morphism _ _ h h' a f w
  dsimp at c hc hc'
  rw [hc', (adj.unit_app_comp_bijective X (R.obj_mem_essImage (L.obj Y))).1
    (hc.trans (adj.unit_naturality f).symm)]

variable {F : D ⥤ D} {ε : F ⟶ 𝟭 D} (h : ∀ X, ∃ δ : R.obj (L.obj X) ⟶ (F.obj X)⟦(1 : ℤ)⟧,
  Triangle.mk (ε.app X) (adj.unit.app X) δ ∈ distTriang D)

/-- The connecting morphisms `R (L X) ⟶ (F X)⟦1⟧` of the distinguished triangles on `ε` and the
unit of `L ⊣ R`, as a natural transformation, for `R` full. They are unique, see
`CategoryTheory.Adjunction.eq_unitδ_app`. -/
noncomputable def unitδ : L ⋙ R ⟶ F ⋙ shiftFunctor D (1 : ℤ) where
  app X := (h X).choose
  naturality X Y f :=
    adj.mor₃_comm_of_distinguished_unit (ε.naturality f).symm (h X).choose_spec (h Y).choose_spec

/-- The triangle `F X ⟶ X ⟶ R (L X) ⟶ (F X)⟦1⟧` with third morphism
`CategoryTheory.Adjunction.unitδ` is distinguished. -/
theorem mk_unitδ_app_distinguished (X : D) :
    Triangle.mk (ε.app X) (adj.unit.app X) ((adj.unitδ h).app X) ∈ distTriang D :=
  (h X).choose_spec

/-- **Uniqueness of the connecting morphism.** If `R` is full, a morphism that completes `ε` and the
unit to a distinguished triangle is the value of `CategoryTheory.Adjunction.unitδ`. -/
theorem eq_unitδ_app {X : D} {δ : R.obj (L.obj X) ⟶ (F.obj X)⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (ε.app X) (adj.unit.app X) δ ∈ distTriang D) : δ = (adj.unitδ h).app X := by
  simpa using adj.mor₃_comm_of_distinguished_unit (a := 𝟙 _) (f := 𝟙 X) (by simp)
    (adj.mk_unitδ_app_distinguished h X) hδ

end CategoryTheory.Adjunction
