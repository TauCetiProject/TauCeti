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
the graded pieces of a filtration. If `A` and `B` are given by monomorphisms `i : A₀ ⟶ X` and
`j : B₀ ⟶ X`, it is the cokernel of the map `A₀ ⟶ B₀` over `X`
(`CategoryTheory.Subobject.cokernelOfLEIsoOfIsColimit`).

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEIsoOfEq`: the canonical isomorphism between the cokernels
  of the inclusions of equal pairs of subobjects. It is induced by the inclusion `B ≤ B'`
  (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfEq_hom`).
* `CategoryTheory.Subobject.cokernelOfLEIsoOfIsColimit`: the cokernel of an inclusion of subobjects
  given by monomorphisms, computed from a cokernel of the map between their sources via the
  cokernel projection (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfIsColimit_hom`).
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

private noncomputable def ofLEArrowIso {A B : C} (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (f : A ⟶ B) (hf : f ≫ j = i) :
    Arrow.mk (ofLE (Subobject.mk i) (Subobject.mk j) (mk_le_mk_of_comm f hf)) ≅ Arrow.mk f :=
    (Arrow.isoMk (underlyingIso i) (underlyingIso j)
      ((Iso.eq_comp_inv _).1 ((ofLE_mk_le_mk_of_comm f hf).trans
        (Category.assoc _ _ _).symm)).symm)

/-- For monomorphisms `i : A ⟶ X` and `j : B ⟶ X` and a map `f : A ⟶ B` over `X`, the cokernel of
the inclusion of the subobject `i` into the subobject `j` is `Q`, for any cokernel `g : B ⟶ Q`
of `f`. -/
noncomputable def cokernelOfLEIsoOfIsColimit {A B Q : C} (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (f : A ⟶ B) (hf : f ≫ j = i) {g : B ⟶ Q} {w : f ≫ g = 0}
    (hg : IsColimit (CokernelCofork.ofπ g w))
    [HasCokernel (ofLE (Subobject.mk i) (Subobject.mk j) (mk_le_mk_of_comm f hf))] :
    cokernel (ofLE (Subobject.mk i) (Subobject.mk j) (mk_le_mk_of_comm f hf)) ≅ Q :=
  CokernelCofork.mapIsoOfIsColimit (cokernelIsCokernel _) hg
    (ofLEArrowIso i j f hf)

/-- The isomorphism `CategoryTheory.Subobject.cokernelOfLEIsoOfIsColimit` is induced by the cokernel
projection `g : B ⟶ Q`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEIsoOfIsColimit_hom {A B Q : C} (i : A ⟶ X) (j : B ⟶ X) [Mono i] [Mono j]
    (f : A ⟶ B) (hf : f ≫ j = i) {g : B ⟶ Q} {w : f ≫ g = 0}
    (hg : IsColimit (CokernelCofork.ofπ g w))
    [HasCokernel (ofLE (Subobject.mk i) (Subobject.mk j) (mk_le_mk_of_comm f hf))] :
    cokernel.π _ ≫ (cokernelOfLEIsoOfIsColimit i j f hf hg).hom = (underlyingIso j).hom ≫ g :=
  by
    rw [cokernelOfLEIsoOfIsColimit, CokernelCofork.mapIsoOfIsColimit_hom]
    -- The right component of (ofLEArrowIso i j f hf).hom reduces to (underlyingIso j).hom.
    -- The two ofπ projections reduce to cokernel.π _ and g.
    exact CokernelCofork.π_mapOfIsColimit (CokernelCofork.ofπ g w) (cokernelIsCokernel _)
      (ofLEArrowIso i j f hf).hom

end CategoryTheory.Subobject
