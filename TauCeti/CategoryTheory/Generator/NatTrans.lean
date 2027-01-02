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

Let `F` be a functor, and let `p : c ⟶ V` be a morphism from a colimit `c` that `F` preserves, such
that `F(p)` is an epimorphism. The component at `V` of a natural transformation from `F` is then
determined by the components at the objects of the diagram. For example, `c` can be a finite
coproduct that covers `V`.

Let `P` be a separating class of objects such that, for every object `V`, the coproduct of the
sources of all morphisms from objects of `P` to `V` exists. If `F` preserves these coproducts and
epimorphisms, a natural transformation from `F` is determined by its components on `P`.

## Main results

* `CategoryTheory.NatTrans.app_eq_of_isColimit_of_epi`: two natural transformations from `F` that
  agree on a diagram agree at `V`, if `F` preserves a colimit of the diagram and sends a morphism
  from this colimit to `V` to an epimorphism.
* `CategoryTheory.ObjectProperty.IsSeparating.natTrans_ext`: under these hypotheses, natural
  transformations from `F` that agree on `P` are equal.
-/

public section

namespace CategoryTheory

open Limits

/-- Let `c` be a colimit cocone that `F` preserves, and let `p : c.pt ⟶ V` be a morphism such that
`F.map p` is an epimorphism. If two natural transformations from `F` agree on the objects of the
diagram of `c`, then they agree at `V`. -/
theorem NatTrans.app_eq_of_isColimit_of_epi {C D J : Type*} [Category* C] [Category* D]
    [Category* J] {F G : C ⥤ D} (α β : F ⟶ G) {X : J ⥤ C} [PreservesColimit X F] {c : Cocone X}
    (hc : IsColimit c) {V : C} (p : c.pt ⟶ V) [Epi (F.map p)]
    (h : ∀ j, α.app (X.obj j) = β.app (X.obj j)) : α.app V = β.app V := by
  have hpt : α.app c.pt = β.app c.pt := app_eq_of_prop_equifier <|
    prop_equifier_of_isColimit α β hc fun j ↦ prop_equifier α β (h j)
  rw [← cancel_epi (F.map p), α.naturality, β.naturality, hpt]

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
  exact NatTrans.app_eq_of_isColimit_of_epi α β (coproductIsCoproduct (P.coproductFromFamily V))
    (P.coproductFrom V) fun i ↦ h _ i.as.left.property

end CategoryTheory
