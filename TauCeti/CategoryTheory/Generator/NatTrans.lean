/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Basic
import TauCeti.CategoryTheory.ObjectProperty.Equifier

/-!
# Natural transformations and separating classes

Let `P` be a separating class of objects of a category `C` in which, for every object `V`, the
coproduct of the sources of all morphisms from objects of `P` to `V` exists. Let `F` be a functor
from `C` that preserves these coproducts and epimorphisms. A natural transformation from `F` is then
determined by its components on `P`.

## Main results

* `CategoryTheory.ObjectProperty.IsSeparating.natTrans_ext`: under these hypotheses, natural
  transformations from `F` that agree on `P` are equal.
-/

public section

namespace CategoryTheory

open Limits

/-- Let `P` be a separating class of objects, and suppose that for every object `V` the coproduct of
the sources of all morphisms from objects of `P` to `V` exists. If `F` preserves these coproducts
and epimorphisms, then two natural transformations from `F` that agree on `P` are equal. -/
theorem ObjectProperty.IsSeparating.natTrans_ext {C D : Type*} [Category* C] [Category* D]
    {P : ObjectProperty C} (hP : P.IsSeparating) {F G : C ⥤ D} [F.PreservesEpimorphisms]
    [∀ V, HasCoproduct (P.coproductFromFamily V)]
    [∀ V, PreservesColimit (Discrete.functor (P.coproductFromFamily V)) F]
    {α β : F ⟶ G} (h : ∀ X, P X → α.app X = β.app X) : α = β := by
  ext V
  have := hP.epi_coproductFrom V
  have hV := NatTrans.app_eq_of_prop_equifier <|
    NatTrans.prop_equifier_of_isColimit α β (coproductIsCoproduct (P.coproductFromFamily V))
      fun i ↦ NatTrans.prop_equifier α β (h _ i.as.left.property)
  rw [← cancel_epi (F.map (P.coproductFrom V)), α.naturality, β.naturality]
  exact congrArg (· ≫ G.map (P.coproductFrom V)) hV

end CategoryTheory
