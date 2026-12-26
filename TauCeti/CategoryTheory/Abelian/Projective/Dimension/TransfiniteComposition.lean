/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

import TauCeti.Algebra.Homology.Ext.TransfiniteComposition

/-!
# Projective dimension along transfinite compositions

Let `C` be an abelian category with enough injectives. If `f : X ⟶ Y` is a transfinite composition
of monomorphisms `F j ⟶ F (j + 1)` whose cokernels have projective dimension at most `n`, then the
cokernel of `f` has projective dimension at most `n`
(`CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.hasProjectiveDimensionLE_cokernel`).
When `X` is zero, this bounds the projective dimension of `Y` by those of the successive quotients
of a continuous well-ordered filtration of `Y`
(`CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.hasProjectiveDimensionLE`). For
modules over a ring this is Auslander's lemma [Au, Prop. 3]; its form for an increasing family of
subobjects is `CategoryTheory.IsGrothendieckAbelian.hasProjectiveDimensionLE_of_iSup_eq_top`.

The proof applies Eklof's lemma
(`CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.subsingleton_ext_cokernel`) to
every object `K`.

## References

* [Au] M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Proposition 3, p. 68.
-/

public section

universe w' v u

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {J : Type w'} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J] {X Y : C}
  {f : X ⟶ Y} (t : (monomorphisms C).TransfiniteCompositionOfShape J f)

include t in
/-- **Auslander's lemma.** In an abelian category with enough injectives, let `f` be a transfinite
composition of monomorphisms `F j ⟶ F (j + 1)` whose cokernels have projective dimension at most
`n`. Then the cokernel of `f` has projective dimension at most `n`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE_cokernel {n : ℕ}
    (h : ∀ j, ¬IsMax j →
      HasProjectiveDimensionLE (cokernel (t.F.map (homOfLE (Order.le_succ j)))) n) :
    HasProjectiveDimensionLE (cokernel f) n := by
  let := HasExt.standard C
  exact hasProjectiveDimensionLT_of_enoughInjectives _ _ fun K ↦
    t.subsingleton_ext_cokernel n K fun j hj ↦
      HasProjectiveDimensionLT.subsingleton (hX := h j hj) _ _ _ le_rfl K

include t in
/-- **Auslander's lemma**, for a filtration starting at zero. In an abelian category with enough
injectives, let `Y` be the colimit of a continuous well-ordered chain of monomorphisms starting at
a zero object, whose successive cokernels have projective dimension at most `n`. Then `Y` has
projective dimension at most `n`. [Au, Prop. 3, p. 68] -/
theorem hasProjectiveDimensionLE {n : ℕ} (hX : IsZero X)
    (h : ∀ j, ¬IsMax j →
      HasProjectiveDimensionLE (cokernel (t.F.map (homOfLE (Order.le_succ j)))) n) :
    HasProjectiveDimensionLE Y n := by
  have h' := t.hasProjectiveDimensionLE_cokernel h
  obtain rfl : f = 0 := hX.eq_of_src _ _
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _ cokernelZeroIsoTarget (n + 1) h'

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
