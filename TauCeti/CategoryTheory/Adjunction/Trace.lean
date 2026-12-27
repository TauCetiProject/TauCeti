/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Averaging from a trace

For a proper quotient, the averaging map is adjoint to the normalized trace.
More generally, `CategoryTheory.Adjunction.averagingOfTrace` transposes a trace
`P ⋙ Q ⟶ 𝟭 C` under the adjunction `Q ⊣ R` to obtain a transformation `P ⟶ R`.
The lemma `CategoryTheory.Adjunction.averagingOfTrace_app` computes its components.

## References

* Peter Scholze, *Étale cohomology of diamonds*, proofs of Propositions 24.2 and 24.3.
* Mathlib, `CategoryTheory.Adjunction.whiskerRight`.
-/

public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]
  {P : C ⥤ D} {Q : D ⥤ C} {R : C ⥤ D}

/-- For `Q ⊣ R`, the mate of a trace `P ⋙ Q ⟶ 𝟭 C` is a transformation `P ⟶ R`. -/
def averagingOfTrace (adj : Q ⊣ R) (trace : P ⋙ Q ⟶ 𝟭 C) : P ⟶ R :=
  (adj.whiskerRight C).homEquiv P (𝟭 C) trace ≫ R.leftUnitor.hom

/-- At each object the averaging transformation is adjoint to the trace component. -/
@[simp]
theorem averagingOfTrace_app (adj : Q ⊣ R) (trace : P ⋙ Q ⟶ 𝟭 C) (X : C) :
    (adj.averagingOfTrace trace).app X = adj.homEquiv (P.obj X) X (trace.app X) := by
  rw [averagingOfTrace, (adj.whiskerRight C).homEquiv_unit P (𝟭 C) trace]
  simp [homEquiv_unit]

end CategoryTheory.Adjunction
