/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.CardinalArrow

/-!
# Smallness of arrow types in locally small categories

If every hom type is small in a given universe, the total arrow type is small in
that universe exactly when the object type is small there.

## References

* Mathlib, `CategoryTheory.small_of_small_arrow` and `CategoryTheory.locallySmall_of_thin`.
-/

public section

universe w v u

namespace CategoryTheory

/-- In a locally small category the total arrow type is small iff the object type is small. -/
theorem small_arrow_iff_of_locallySmall (C : Type u) [Category.{v} C]
    [LocallySmall.{w} C] :
    Small.{w} (Arrow C) ↔ Small.{w} C :=
  ⟨fun _ => small_of_small_arrow C, fun _ => inferInstance⟩

end CategoryTheory
