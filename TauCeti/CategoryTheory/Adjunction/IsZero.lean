/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Zero objects and adjunctions

Let `L ⊣ R` be an adjunction. The identity of `L b` corresponds to a morphism `b ⟶ R (L b)`, and
the identity of `R c` corresponds to a morphism `L (R c) ⟶ c`. So `L b` is zero as soon as
`R (L b)` is zero, and `R c` is zero as soon as `L (R c)` is zero.

For two adjunctions, apply the statements to `CategoryTheory.Adjunction.comp`. In a recollement with
`j_! ⊣ j* ⊣ j_*` and `i* ⊣ i_* ⊣ i!`, the relation `j* i_* = 0` gives `i* j_! = 0` and
`i! j_* = 0` in this way.

## Main results

* `CategoryTheory.Adjunction.isZero_left_obj`: `L b` is zero if `R (L b)` is zero.
* `CategoryTheory.Adjunction.isZero_right_obj`: `R c` is zero if `L (R c)` is zero.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {B C : Type*} [Category* B] [Category* C] {L : B ⥤ C} {R : C ⥤ B}

/-- For an adjunction `L ⊣ R`, the object `L b` is zero if `R (L b)` is zero. -/
theorem isZero_left_obj [HasZeroMorphisms C] (adj : L ⊣ R) (b : B)
    (h : IsZero (R.obj (L.obj b))) : IsZero (L.obj b) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv b (L.obj b)).injective (h.eq_of_tgt _ _))

/-- For an adjunction `L ⊣ R`, the object `R c` is zero if `L (R c)` is zero. -/
theorem isZero_right_obj [HasZeroMorphisms B] (adj : L ⊣ R) (c : C)
    (h : IsZero (L.obj (R.obj c))) : IsZero (R.obj c) :=
  (IsZero.iff_id_eq_zero _).2 ((adj.homEquiv (R.obj c) c).symm.injective (h.eq_of_src _ _))

end CategoryTheory.Adjunction
