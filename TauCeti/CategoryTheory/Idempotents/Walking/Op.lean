/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Idempotents.Walking

/-!
# The walking idempotent is self-dual

`CategoryTheory.WalkingIdempotent.toOp` is the functor from the walking idempotent to its opposite
category that sends `idem` to its opposite. It is an isomorphism of categories, with inverse
`toOp.leftOp`. With it, an idempotent of an opposite category or quasicategory is the opposite of an
idempotent.

## Main declarations

* `CategoryTheory.WalkingIdempotent.toOp`: the functor to the opposite category.
* `CategoryTheory.WalkingIdempotent.toOp_comp_leftOp_toOp` and
  `CategoryTheory.WalkingIdempotent.leftOp_toOp_comp_toOp`: `toOp.leftOp` is its inverse.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5.
-/

public section

universe w

namespace CategoryTheory.WalkingIdempotent

/-- The walking idempotent is self-dual: the functor to its opposite category that sends `idem` to
the opposite of `idem`. Its inverse is `toOp.leftOp`. -/
-- The body is exposed since the type of `toOp_map_idem` needs the value on objects.
@[expose]
def toOp : WalkingIdempotent.{w} ⥤ WalkingIdempotent.{w}ᵒᵖ :=
  lift idem.op (by rw [← op_comp, idem_comp_idem])

/-- The functor to the opposite category sends the object to its opposite. -/
@[simp]
lemma toOp_obj (x : WalkingIdempotent.{w}) : toOp.obj x = Opposite.op x := (rfl)

/-- The functor to the opposite category sends `idem` to its opposite. -/
@[simp]
lemma toOp_map_idem : toOp.{w}.map idem = idem.op := lift_map_idem _ _

/-- `toOp.leftOp` is a left inverse of `toOp`. -/
@[simp]
lemma toOp_comp_leftOp_toOp : toOp.{w} ⋙ toOp.leftOp = 𝟭 _ := by
  refine Functor.ext (fun ⟨⟩ ↦ rfl) ?_
  rintro ⟨⟩ ⟨⟩ f
  obtain rfl | rfl := eq_id_or_eq_idem f <;> simp

/-- `toOp.leftOp` is a right inverse of `toOp`. -/
@[simp]
lemma leftOp_toOp_comp_toOp : toOp.leftOp ⋙ toOp.{w} = 𝟭 _ :=
  -- Uses `(toOp ⋙ toOp.leftOp).op = toOp.leftOp ⋙ toOp` and `(𝟭 _).op = 𝟭 _`, which hold by `rfl`.
  congrArg Functor.op toOp_comp_leftOp_toOp

end CategoryTheory.WalkingIdempotent
