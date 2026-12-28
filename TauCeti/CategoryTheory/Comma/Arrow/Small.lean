/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow

/-!
# Smallness of arrow types in thin categories

In a thin category every hom type is small in every universe. Thus the total arrow
type is small precisely when the object type is small.

## References

* Mathlib, `CategoryTheory.small_of_small_arrow` and `CategoryTheory.locallySmall_of_thin`.
-/

public section

universe w v u

namespace CategoryTheory

/-- In a thin category the objects determine the size of the total arrow type. -/
theorem small_arrow_iff_of_isThin (C : Type u) [Category.{v} C] [Quiver.IsThin C] :
    Small.{w} (Arrow C) ↔ Small.{w} C :=
  ⟨fun _ => small_of_small_arrow C, fun _ => inferInstance⟩

end CategoryTheory
