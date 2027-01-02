/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Basic

/-!
# Cokernels of inclusions of subobjects

For subobjects `A ≤ B` of an object `X`, the cokernel of the inclusion `Subobject.ofLE A B h` is
the quotient `B / A`. This file records that this quotient only depends on `A` and `B` up to
equality (`CategoryTheory.Subobject.cokernelOfLEIsoOfEq`), which is used to rewrite the indices of
the graded pieces of a filtration, and that it does not change when `A ≤ B ≤ S` are regarded as
subobjects of `S` (`CategoryTheory.Subobject.cokernelOfLEIsoOfLE`).

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEIsoOfEq`: the canonical isomorphism between the cokernels
  of the inclusions of equal pairs of subobjects. It is induced by the inclusion `B ≤ B'`
  (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfEq_hom`).
* `CategoryTheory.Subobject.cokernelOfLEIsoOfLE`: the isomorphism between the quotients `B / A`
  computed in the subobjects of `X` and of `S`, for `A ≤ B ≤ S`. It is induced by the canonical
  isomorphism `Subobject.underlyingIso` between `B` and the subobject of `S` it defines
  (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfLE_hom`).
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

/-- For subobjects `A ≤ B ≤ S` of `X`, the quotient `B / A` is unchanged when `A` and `B` are
regarded as the subobjects `Subobject.mk (ofLE A S (h.trans hB))` and
`Subobject.mk (ofLE B S hB)` of `S`. -/
noncomputable def cokernelOfLEIsoOfLE {A B S : Subobject X} (h : A ≤ B) (hB : B ≤ S)
    [HasCokernel (ofLE _ _ (mk_le_mk_of_comm (ofLE A B h) (ofLE_comp_ofLE A B S h hB)))]
    [HasCokernel (ofLE A B h)] :
    cokernel (ofLE _ _ (mk_le_mk_of_comm (ofLE A B h) (ofLE_comp_ofLE A B S h hB))) ≅
      cokernel (ofLE A B h) :=
  cokernel.mapIso _ _ (underlyingIso (ofLE A S (h.trans hB))) (underlyingIso (ofLE B S hB)) <|
    by simp [← cancel_mono (ofLE B S hB), underlyingIso_hom_comp_eq_mk]

/-- The isomorphism `CategoryTheory.Subobject.cokernelOfLEIsoOfLE` is induced by the canonical
isomorphism between the subobject `Subobject.mk (ofLE B S hB)` of `S` and `B`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEIsoOfLE_hom {A B S : Subobject X} (h : A ≤ B) (hB : B ≤ S)
    [HasCokernel (ofLE _ _ (mk_le_mk_of_comm (ofLE A B h) (ofLE_comp_ofLE A B S h hB)))]
    [HasCokernel (ofLE A B h)] :
    cokernel.π (ofLE _ _ (mk_le_mk_of_comm (ofLE A B h) (ofLE_comp_ofLE A B S h hB))) ≫
      (cokernelOfLEIsoOfLE h hB).hom =
      (underlyingIso (ofLE B S hB)).hom ≫ cokernel.π (ofLE A B h) := by
  simp [cokernelOfLEIsoOfLE]

end CategoryTheory.Subobject
