/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
import Mathlib.CategoryTheory.Limits.IsLimit

/-!
# Comparing a right lift with a right Kan lift

Let `s` be a right Kan lift of `g` along `f` in a bicategory, and let `t` be any right lift of `g`
along `f`. There is a unique morphism of right lifts from `t` to `s`, and `t` is a Kan lift if and
only if this comparison is an isomorphism.

## Main declarations

* `CategoryTheory.Bicategory.RightLift.IsKan.nonempty_isKan_iff_isIso_desc`: this criterion.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.RightLift

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- A right lift is a Kan lift if and only if its comparison with a given right Kan lift is an
isomorphism. -/
theorem IsKan.nonempty_isKan_iff_isIso_desc {f : a ⟶ b} {g : c ⟶ b} {s : RightLift f g}
    (Hs : s.IsKan) (t : RightLift f g) : Nonempty t.IsKan ↔ IsIso (Hs.desc t) :=
  (Limits.IsLimit.nonempty_isLimit_iff_isIso_lift (t := Limits.asEmptyCone t) Hs).trans
    (isIso_iff_of_reflects_iso (Hs.from t) (CostructuredArrow.proj _ _)).symm

end CategoryTheory.Bicategory.RightLift
