/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence
import TauCeti.Algebra.Coalgebra.Comodule.Finite.SubquotientHull

/-!
# Finiteness of the coalgebra of a fibre functor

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

/-- **Finite coalgebras of fibre functors.** The coalgebra of a fibre functor is
finite-dimensional exactly when some object `X` of `C` has every object of `C` in its finite-sum
and subquotient hull (Deligne–Milne, Proposition 2.20(a)). -/
theorem moduleFinite_reconstructionCoalgebra_iff_exists_forall_subquotientHull :
    Module.Finite K ω.ReconstructionCoalgebra ↔ ∃ X : C, ∀ Y, subquotientHull X Y :=
  FGComoduleCat.moduleFinite_iff_exists_forall_subquotientHull.trans
    ω.reconstructionEquivalence.exists_forall_subquotientHull_iff.symm

end CategoryTheory.Functor
