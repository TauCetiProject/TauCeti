/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Cokernels of inclusions of subobjects

For subobjects `A ≤ B` of an object `X`, the cokernel of the inclusion `Subobject.ofLE A B h` is
the quotient `B / A`. This file records that this quotient only depends on `A` and `B` up to
equality (`CategoryTheory.Subobject.cokernelOfLEIsoOfEq`), which is used to rewrite the indices of
the graded pieces of a filtration, and that the quotient `⊤ / ⊥` of `X` is `X`
(`CategoryTheory.Subobject.cokernelBotTopIso`).

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEIsoOfEq`: the canonical isomorphism between the cokernels
  of the inclusions of equal pairs of subobjects. It is induced by the inclusion `B ≤ B'`
  (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfEq_hom`).
* `CategoryTheory.Subobject.cokernelBotTopIso`: the cokernel of the inclusion `⊥ ≤ ⊤` of
  subobjects of `X` is `X`.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {X : C}

/-- The cokernel of an inclusion `A ≤ B` of subobjects is unchanged, up to the canonical
isomorphism, when `A` and `B` are replaced by equal subobjects. -/
noncomputable def cokernelOfLEIsoOfEq {A B A' B' : Subobject X} (hA : A = A') (hB : B = B')
    (h : A ≤ B) (h' : A' ≤ B') [HasCokernel (ofLE A B h)] [HasCokernel (ofLE A' B' h')] :
    cokernel (ofLE A B h) ≅ cokernel (ofLE A' B' h') :=
  eqToIso (by subst hA hB; rfl)

/-- The isomorphism `CategoryTheory.Subobject.cokernelOfLEIsoOfEq` is induced by the inclusion of
`B` into the equal subobject `B'`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEIsoOfEq_hom {A B A' B' : Subobject X} (hA : A = A') (hB : B = B')
    (h : A ≤ B) (h' : A' ≤ B') [HasCokernel (ofLE A B h)] [HasCokernel (ofLE A' B' h')] :
    cokernel.π (ofLE A B h) ≫ (cokernelOfLEIsoOfEq hA hB h h').hom =
      ofLE B B' hB.le ≫ cokernel.π (ofLE A' B' h') := by
  subst hA hB
  simp [cokernelOfLEIsoOfEq, ofLE_refl]

variable [HasZeroObject C] in
/-- The quotient `⊤ / ⊥` of an object `X`, the cokernel of the inclusion `⊥ ≤ ⊤` of its
subobjects, is `X`. -/
noncomputable def cokernelBotTopIso (X : C) [HasCokernel (ofLE (⊥ : Subobject X) ⊤ bot_le)] :
    cokernel (ofLE (⊥ : Subobject X) ⊤ bot_le) ≅ X :=
  cokernelIsoOfEq (zero_of_source_iso_zero _ botCoeIsoZero) ≪≫ cokernelZeroIsoTarget ≪≫
    asIso (⊤ : Subobject X).arrow

variable [HasZeroObject C] in
/-- The isomorphism `CategoryTheory.Subobject.cokernelBotTopIso` identifies the cokernel of the
zero morphism `⊥ ⟶ ⊤` with `⊤`, and `⊤` with `X` by its arrow. -/
theorem cokernelBotTopIso_def (X : C) [HasCokernel (ofLE (⊥ : Subobject X) ⊤ bot_le)] :
    cokernelBotTopIso X = cokernelIsoOfEq (zero_of_source_iso_zero _ botCoeIsoZero) ≪≫
      cokernelZeroIsoTarget ≪≫ asIso (⊤ : Subobject X).arrow :=
  (rfl)

end CategoryTheory.Subobject
