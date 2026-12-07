/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Cokernels of inclusions of subobjects

For subobjects `A ≤ B` of an object `X`, the cokernel of the inclusion `Subobject.ofLE A B h` is
the quotient `B / A`. This file records that this quotient only depends on `A` and `B` up to
equality (`CategoryTheory.Subobject.cokernelOfLEIsoOfEq`), which is used to rewrite the indices of
the graded pieces of a filtration.

In an abelian category, `A` is the kernel of the projection `B ⟶ B / A`, so a morphism into `B`
lands in `A` exactly when its composite with this projection vanishes, and `B / A` is zero exactly
when `A = B`. Consequently, if every morphism `A' / A ⟶ B' / B` between two such quotients is
zero, a morphism mapping `A` into `B` and `A'` into `B'` also maps `A'` into `B`. Iterated along
two filtrations, this compares filtrations whose graded pieces admit no nonzero morphisms between
them, as for the uniqueness of Harder–Narasimhan filtrations.

## Main definitions

* `CategoryTheory.Subobject.cokernelOfLEIsoOfEq`: the canonical isomorphism between the cokernels
  of the inclusions of equal pairs of subobjects. It is induced by the inclusion `B ≤ B'`
  (`CategoryTheory.Subobject.π_cokernelOfLEIsoOfEq_hom`).
* `CategoryTheory.Subobject.cokernelOfLEBotTopIso`: the quotient `⊤ / ⊥` of the subobjects of
  `X` is `X`.

## Main results

* `CategoryTheory.Subobject.factors_comp_arrow_iff_comp_π_eq_zero`: a morphism into `B` factors
  through `A ≤ B` exactly when its composite with `B ⟶ B / A` is zero.
* `CategoryTheory.Subobject.isZero_cokernel_ofLE_iff`: `B / A` is zero exactly when `A = B`.
* `CategoryTheory.Subobject.factors_arrow_comp_of_forall_eq_zero`: a morphism mapping `A` into
  `B` and `A'` into `B'` maps `A'` into `B` when every morphism `A' / A ⟶ B' / B` is zero.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Subobject

section HasZeroMorphisms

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

end HasZeroMorphisms

section Abelian

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

/-- For subobjects `A ≤ B` of `X`, a morphism `f` into `B` factors through `A` exactly when its
composite with the projection `B ⟶ B / A` is zero. -/
lemma factors_comp_arrow_iff_comp_π_eq_zero {A B : Subobject X} (h : A ≤ B) {W : C}
    (f : W ⟶ (B : C)) : A.Factors (f ≫ B.arrow) ↔ f ≫ cokernel.π (ofLE A B h) = 0 := by
  constructor
  · intro hf
    have hg : f = A.factorThru (f ≫ B.arrow) hf ≫ ofLE A B h := by
      rw [← cancel_mono B.arrow, Category.assoc, ofLE_arrow, factorThru_arrow]
    rw [hg, Category.assoc, cokernel.condition, comp_zero]
  · intro hf
    have hS := ShortComplex.exact_cokernel (ofLE A B h)
    rw [← hS.lift_f f hf]
    simpa only [Category.assoc, ofLE_arrow] using factors_comp_arrow (hS.lift f hf)

/-- The quotient `B / A` of subobjects `A ≤ B` of `X` is zero exactly when `A = B`. -/
lemma isZero_cokernel_ofLE_iff {A B : Subobject X} (h : A ≤ B) :
    IsZero (cokernel (ofLE A B h)) ↔ A = B := by
  refine ⟨fun hz => le_antisymm h (le_of_factors ?_), fun hAB => ?_⟩
  · rw [← Category.id_comp B.arrow, factors_comp_arrow_iff_comp_π_eq_zero h]
    exact hz.eq_of_tgt _ _
  · subst hAB
    rw [ofLE_refl]
    exact isZero_cokernel_of_epi _

/-- The quotient `⊤ / ⊥` of the subobjects of `X` is `X` itself. -/
noncomputable def cokernelOfLEBotTopIso : cokernel (ofLE (⊥ : Subobject X) ⊤ bot_le) ≅ X :=
  cokernelIsoOfEq (((isZero_zero C).of_iso botCoeIsoZero).eq_of_src _ _) ≪≫
    cokernelZeroIsoTarget ≪≫ asIso (⊤ : Subobject X).arrow

/-- The isomorphism `CategoryTheory.Subobject.cokernelOfLEBotTopIso` is induced by the inclusion
of the top subobject. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEBotTopIso_hom :
    cokernel.π (ofLE (⊥ : Subobject X) ⊤ bot_le) ≫ (cokernelOfLEBotTopIso (X := X)).hom =
      (⊤ : Subobject X).arrow := by
  simp [cokernelOfLEBotTopIso]

/-- Let `f : X ⟶ Y` map the subobject `A` of `X` into `B` and `A'` into `B'`, where `A ≤ A'` and
`B ≤ B'`. If every morphism from `A' / A` to `B' / B` is zero, then `f` maps `A'` into `B`. -/
lemma factors_arrow_comp_of_forall_eq_zero (f : X ⟶ Y) {A A' : Subobject X} {B B' : Subobject Y}
    (hA : A ≤ A') (hB : B ≤ B') (hAB : B.Factors (A.arrow ≫ f))
    (hAB' : B'.Factors (A'.arrow ≫ f))
    (hzero : ∀ g : cokernel (ofLE A A' hA) ⟶ cokernel (ofLE B B' hB), g = 0) :
    B.Factors (A'.arrow ≫ f) := by
  let u : (A' : C) ⟶ B' := B'.factorThru _ hAB'
  have hu : u ≫ B'.arrow = A'.arrow ≫ f := factorThru_arrow _ _ _
  have hAu : ofLE A A' hA ≫ u ≫ cokernel.π (ofLE B B' hB) = 0 := by
    have : ofLE A A' hA ≫ u = B.factorThru _ hAB ≫ ofLE B B' hB := by
      rw [← cancel_mono B'.arrow, Category.assoc, hu, Category.assoc, ofLE_arrow,
        factorThru_arrow, ← Category.assoc, ofLE_arrow]
    rw [← Category.assoc, this, Category.assoc, cokernel.condition, comp_zero]
  have hzero' : u ≫ cokernel.π (ofLE B B' hB) = 0 := by
    rw [← cokernel.π_desc _ _ hAu, hzero (cokernel.desc _ _ hAu), comp_zero]
  rw [← hu]
  exact (factors_comp_arrow_iff_comp_π_eq_zero hB u).2 hzero'

end Abelian

end CategoryTheory.Subobject
