/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Generator.Basic

/-!
# Separating families and cohomology in the derived category

Let `C` be an abelian category with a separating family of objects. The cohomology of an object `X`
of `D(C)` in degree `n` is detected by the morphisms `S[-n] ⟶ X` from the objects `S` of the family
placed in degree `n`.

## Main result

* `DerivedCategory.isZero_homologyFunctor_obj_of_isSeparating`: if all these morphisms are zero,
  then `Hⁿ(X) = 0`.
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
    exact this.of_iso ((homologyFunctor C n).mapIso e.symm ≪≫ (homologyFunctorFactors C n).app K)
  refine hP _ _ fun S hS c ↦ ?_
  -- A cocycle `c : S ⟶ Zⁿ(K)` is a morphism of complexes `S[-n] ⟶ K`.
  let g : (single C (.up ℤ) n).obj S ⟶ K := mkHomFromSingle (c ≫ K.iCycles n) (by simp)
  have hg : Q.map g = 0 := by
    have := h S hS ((singleFunctorIsoCompQ C n).hom.app S ≫ Q.map g ≫ e.hom)
    rwa [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at this
  have hgn : homologyMap g n = 0 := by
    rw [← cancel_epi ((homologyFunctorFactors C n).hom.app _),
      ← homologyFunctorFactors_hom_naturality, hg]
    simp
  have hc : (singleObjCyclesSelfIso (.up ℤ) n S).inv ≫ cyclesMap g n = c := by
    simp [← cancel_mono (K.iCycles n), g]
  rw [← hc, Category.assoc, ← homologyπ_naturality, hgn]
  simp

end DerivedCategory
