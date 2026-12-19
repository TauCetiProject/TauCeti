/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.Data.Finset.Basic

/-!
# Object properties containing zero

This file supplements `Mathlib.CategoryTheory.ObjectProperty.ContainsZero`.

## Main results

* `CategoryTheory.ObjectProperty.prop_of_mem_or_isZero`: if `P` contains zero and is closed under
  isomorphisms, a family of objects lying in `P` on a finite set `s` and zero outside `s` lies in
  `P` everywhere.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe u v

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)

/-- If `P` contains zero and is closed under isomorphisms, an indexed family `X : ι → C` that
lies in `P` on a finite set `s` and consists of zero objects outside `s` lies in `P`
everywhere. -/
lemma prop_of_mem_or_isZero [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    {ι : Type*} {X : ι → C} {s : Finset ι}
    (hs : ∀ i : ι, i ∉ s → IsZero (X i)) (hsP : ∀ i ∈ s, P (X i)) (i : ι) :
    P (X i) := by
  classical
  exact if hi : i ∈ s then hsP i hi else P.prop_of_isZero (hs i hi)

end CategoryTheory.ObjectProperty
