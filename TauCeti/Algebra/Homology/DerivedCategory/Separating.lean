/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.CategoryTheory.ObjectProperty.Shift
import TauCeti.Algebra.Homology.DerivedCategory.Homology.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.Single.Homology

/-!
# Separating families and cohomology in the derived category

Let `C` be an abelian category with a separating family of objects. The cohomology of an object `X`
of `D(C)` in degree `n` is detected by the morphisms `S[-n] ⟶ X` from the objects `S` of the family
placed in degree `n`.

## Main results

* `DerivedCategory.isZero_homologyFunctor_obj_of_isSeparating`: if all these morphisms are zero,
  then `Hⁿ(X) = 0`.
* `DerivedCategory.isZero_of_isSeparating`: if this holds in every degree, then `X = 0`.
* `DerivedCategory.isZero_of_isSeparating_of_forall_shift_hom_eq_zero` and
  `DerivedCategory.rightOrthogonal_shiftClosure_map_singleFunctor_eq_isZero`: the shifts of the
  objects of a separating family, placed in degree zero, detect zero objects.
* `DerivedCategory.isZero_of_isSeparator_of_forall_shift_hom_eq_zero`: the shifts of a separator of
  `C`, placed in degree zero, detect zero objects.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- **A separating family detects cohomology.** If every morphism `S[-n] ⟶ X` with `S` in the
separating family `P` is zero, then `Hⁿ(X) = 0`. -/
theorem isZero_homologyFunctor_obj_of_isSeparating {P : ObjectProperty C} (hP : P.IsSeparating)
    {X : DerivedCategory C} {n : ℤ}
    (h : ∀ S, P S → ∀ f : (singleFunctor C n).obj S ⟶ X, f = 0) :
    IsZero ((homologyFunctor C n).obj X) := by
  let K := Q.objPreimage X
  let e : Q.obj K ≅ X := Q.objObjPreimageIso X
  suffices hπ : K.homologyπ n = 0 by
    have := IsZero.of_epi_eq_zero (K.homologyπ n) hπ
    -- `(Q ⋙ homologyFunctor C n).obj K` is `(homologyFunctor C n).obj (Q.obj K)` by definition.
    exact this.of_iso ((homologyFunctor C n).mapIso e.symm ≪≫ (homologyFunctorFactors C n).app K)
  -- `P.IsSeparating` is the cancellation property for morphisms from objects of `P` by definition.
  refine hP _ _ fun S hS c ↦ ?_
  -- A cocycle `c : S ⟶ Zⁿ(K)` is a morphism of complexes `S[-n] ⟶ K`.
  let g : (single C (.up ℤ) n).obj S ⟶ K := mkHomFromSingle (c ≫ K.iCycles n) (by simp)
  have hg : Q.map g = 0 := by
    have := h S hS ((singleFunctorIsoCompQ C n).hom.app S ≫ Q.map g ≫ e.hom)
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
  have hgn : homologyMap g n = 0 := by
    rw [homologyMap_eq_of_Q_map_eq (hg.trans (Q.map_zero _ _).symm), homologyMap_zero]
  have hc : (singleObjCyclesSelfIso (.up ℤ) n S).inv ≫ cyclesMap g n = c :=
    singleObjCyclesSelfIso_inv_comp_cyclesMap_mkHomFromSingle K c
  rw [← hc, Category.assoc, ← homologyπ_naturality, hgn]
  simp

/-- **A separating family detects zero objects.** If every morphism `S[-n] ⟶ X` with `S` in the
separating family `P` and `n : ℤ` is zero, then `X` is zero. -/
theorem isZero_of_isSeparating {P : ObjectProperty C} (hP : P.IsSeparating) {X : DerivedCategory C}
    (h : ∀ (n : ℤ) (S : C), P S → ∀ f : (singleFunctor C n).obj S ⟶ X, f = 0) : IsZero X :=
  (isZero_iff_forall_isZero_homologyFunctor_obj X).2 fun n ↦
    isZero_homologyFunctor_obj_of_isSeparating hP (h n)

/-- The shifts of the objects of a separating family `P`, placed in degree zero, detect zero objects
in the unbounded derived category. -/
theorem isZero_of_isSeparating_of_forall_shift_hom_eq_zero {P : ObjectProperty C}
    (hP : P.IsSeparating) {X : DerivedCategory C}
    (h : ∀ S, P S → ∀ (k : ℤ) (f : ((singleFunctor C 0).obj S)⟦k⟧ ⟶ X), f = 0) : IsZero X := by
  refine isZero_of_isSeparating hP fun n S hS f ↦ ?_
  let s := ((singleFunctors C).shiftIso (-n) n 0 (by lia)).app S
  exact (cancel_epi s.hom).1 (by simpa using h S hS (-n) (s.hom ≫ f))

/-- Only the zero objects of the derived category are right orthogonal to all shifts of the objects
of a separating family `P`, placed in degree zero. -/
theorem rightOrthogonal_shiftClosure_map_singleFunctor_eq_isZero {P : ObjectProperty C}
    (hP : P.IsSeparating) :
    ((P.map (singleFunctor C 0)).shiftClosure ℤ).rightOrthogonal = IsZero := by
  refine le_antisymm (fun X hX ↦ ?_) fun X hX Y f _ ↦ hX.eq_of_tgt f 0
  refine isZero_of_isSeparating_of_forall_shift_hom_eq_zero hP fun S hS k f ↦ hX f ?_
  exact ⟨_, k, Iso.refl _, P.prop_map_obj _ hS⟩

/-- The shifts of a separator of `C`, placed in degree zero, detect zero objects in the unbounded
derived category. -/
theorem isZero_of_isSeparator_of_forall_shift_hom_eq_zero {X : DerivedCategory C} {S : C}
    (hS : IsSeparator S) (h : ∀ (k : ℤ) (f : ((singleFunctor C 0).obj S)⟦k⟧ ⟶ X), f = 0) :
    IsZero X := by
  refine isZero_of_isSeparating_of_forall_shift_hom_eq_zero hS ?_
  rintro _ ⟨⟩
  exact h

end DerivedCategory
