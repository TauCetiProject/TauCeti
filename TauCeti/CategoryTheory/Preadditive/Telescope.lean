/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# The telescope short complex of a sequential diagram

For a cocone `c` over a sequential diagram `D : ℕ ⥤ C` in a preadditive category whose stages have
a coproduct, the *telescope* is the short complex `∐ D.obj ⟶ ∐ D.obj ⟶ c.pt`
(`CategoryTheory.Functor.telescopeShortComplex`). Its first map is the identity minus the
successor transition on each summand, and its second map is induced by the legs of `c`.

When `c` is a colimit cocone the telescope is short exact in many categories: for modules this is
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
  (c : Cocone D)

/-- The telescope short complex `∐ D.obj ⟶ ∐ D.obj ⟶ c.pt` of a cocone `c` over a sequential
diagram `D`. Its first map subtracts the successor transition from each summand inclusion, and its
second map is induced by the legs of `c`. -/
def telescopeShortComplex : ShortComplex C :=
  ShortComplex.mk (X₃ := c.pt)
    (Sigma.desc fun i ↦ Sigma.ι D.obj i -
      D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1))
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

/-- The first telescope map subtracts the transition to the next stage on each summand. -/
theorem telescopeShortComplex_f :
    (D.telescopeShortComplex c).f =
      eqToHom (D.telescopeShortComplex_X₁ c) ≫
        Sigma.desc (fun i ↦ Sigma.ι D.obj i -
          D.map (homOfLE (i.le_add_right 1)) ≫ Sigma.ι D.obj (i + 1)) ≫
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

end Functor

end CategoryTheory
