/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Retract

/-!
# Averaging from a trace

For a proper quotient, the same pushforward has a left and a right adjoint.
For any such pair of adjunctions:

* `CategoryTheory.Adjunction.averagingOfTrace` takes the mate of a trace on the composite
  of the left adjoint and the pushforward.
* `CategoryTheory.Adjunction.averagingOfTrace_app` identifies its components under the
  right adjunction.
* `CategoryTheory.Adjunction.retractOfNormalizedTrace` gives a retract after any functor
  when the trace composed after the ordinary unit is the identity at the given object.

## References

* Peter Scholze, *Étale cohomology of diamonds*, proofs of Propositions 24.2 and 24.3.
* Mathlib, `CategoryTheory.mateEquiv`, `CategoryTheory.unit_mateEquiv` and
  `CategoryTheory.Retract.map`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {P : C ⥤ D} {Q : D ⥤ C} {R : C ⥤ D}

/-- For `Q ⊣ R`, the mate of a trace `P ⋙ Q ⟶ 𝟭 C` is a transformation `P ⟶ R`. -/
def averagingOfTrace (adj : Q ⊣ R) (trace : P ⋙ Q ⟶ 𝟭 C) : P ⟶ R :=
  P.leftUnitor.inv ≫
    mateEquiv Adjunction.id adj (trace ≫ (𝟭 C).leftUnitor.inv) ≫ R.leftUnitor.hom

/-- At each object the averaging transformation is adjoint to the trace component. -/
theorem averagingOfTrace_app (adj : Q ⊣ R) (trace : P ⋙ Q ⟶ 𝟭 C) (X : C) :
    (adj.averagingOfTrace trace).app X = adj.homEquiv (P.obj X) X (trace.app X) := by
  have h := unit_mateEquiv (G := P) (H := 𝟭 C) Adjunction.id adj
    (trace ≫ (𝟭 C).leftUnitor.inv) X
  simpa only [averagingOfTrace, NatTrans.comp_app, Functor.leftUnitor_inv_app,
    Functor.leftUnitor_hom_app, Adjunction.id, Functor.id_obj, Functor.comp_obj,
    NatTrans.id_app, Functor.map_id, Category.id_comp, Category.comp_id,
    homEquiv_unit] using h

/-- If the trace retracts the unit of `P ⊣ Q` at `X`, then for any functor `F`,
`F.obj X` is a retract of `F.obj (Q.obj (P.obj X))`. -/
def retractOfNormalizedTrace (ordinary : P ⊣ Q) (trace : P ⋙ Q ⟶ 𝟭 C)
    (X : C) (h : ordinary.unit.app X ≫ trace.app X = 𝟙 X) (F : C ⥤ E) :
    Retract (F.obj X) (F.obj (Q.obj (P.obj X))) :=
  (Retract.mk (ordinary.unit.app X) (trace.app X) h).map F

end CategoryTheory.Adjunction
