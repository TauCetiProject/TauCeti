/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SubquotientHull

/-!
# Finiteness of the coalgebra of a neutral Tannakian category

Let `K` be a field, `C` an essentially small abelian `K`-linear category and `ω : C ⥤ ModuleCat K`
a `K`-linear, exact and faithful functor with finite-dimensional values, so that `C` is equivalent
to the finite comodules over `B = ω.ReconstructionCoalgebra`. This file proves that `B` is
finite-dimensional exactly when one object of `C` generates `C` under finite direct sums and
subquotients. For a neutral Tannakian category this says when the affine group `Spec B` is finite.

## Main results

* `CategoryTheory.Functor.moduleFinite_reconstructionCoalgebra_iff_exists_forall_subquotientHull`:
  the finiteness criterion.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20(a).
-/

public section

open CategoryTheory Limits TauCeti

universe w v u

namespace CategoryTheory.Functor

-- An abelian category has finite biproducts; Mathlib keeps this a local instance.
attribute [local instance] Abelian.hasFiniteBiproducts

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]

/-- **Finite group schemes.** The coalgebra of a fibre functor is finite-dimensional exactly when
some object `X` of `C` has every object of `C` in its finite-sum and subquotient hull
(Deligne–Milne, Proposition 2.20(a)). -/
theorem moduleFinite_reconstructionCoalgebra_iff_exists_forall_subquotientHull :
    Module.Finite K ω.ReconstructionCoalgebra ↔ ∃ X : C, ∀ Y, subquotientHull X Y := by
  let E := ω.reconstructionEquivalence
  rw [FGComoduleCat.moduleFinite_iff_exists_forall_subquotientHull]
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨E.inverse.obj X, fun Y ↦ ObjectProperty.prop_of_iso _ (E.unitIso.app Y).symm
      ((E.symm.subquotientHull_obj_iff X (E.functor.obj Y)).2 (hX _))⟩
  · rintro ⟨X, hX⟩
    exact ⟨E.functor.obj X, fun Z ↦ ObjectProperty.prop_of_iso _ (E.counitIso.app Z)
      ((E.subquotientHull_obj_iff X (E.inverse.obj Z)).2 (hX _))⟩

end CategoryTheory.Functor
