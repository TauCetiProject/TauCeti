/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiniteSemisimple
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.Equivalence

/-!
# Linear reductivity of the reconstructed coalgebra

Let `K` be a field, `C` an essentially small abelian `K`-linear category and `ω : C ⥤ ModuleCat K` a
`K`-linear, exact and faithful functor with finite-dimensional values, so that `C` is equivalent to
the finite comodules over the coalgebra `ω.ReconstructionCoalgebra`
(`CategoryTheory.Functor.reconstructionEquivalence`). This coalgebra is linearly reductive exactly
when `C` is a finite semisimple category. The criterion holds over every field, and no tensor
product on `C` is involved.

## Main results

* `CategoryTheory.Functor.isLinearlyReductive_reconstructionCoalgebra_iff`: linear reductivity is
  finite semisimplicity.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.14 and Proposition 2.23.
-/

public section

open CategoryTheory Limits TauCeti

universe w v u

-- An abelian category has finite biproducts; Mathlib keeps this a local instance. Over a field
-- every module is flat, so finite comodules form an abelian category.
attribute [local instance] Abelian.hasFiniteBiproducts Module.Flat.of_isSemisimpleRing

namespace CategoryTheory.Functor

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]

/-- **Linear reductivity is semisimplicity.** The coalgebra of an abelian category with a fibre
functor is linearly reductive exactly when the category is finite semisimple. The tensor product
plays no role. -/
theorem isLinearlyReductive_reconstructionCoalgebra_iff :
    Coalgebra.IsLinearlyReductive.{u, u, u} K ω.ReconstructionCoalgebra ↔
      IsFiniteSemisimpleCategory C :=
  Coalgebra.isLinearlyReductive_iff_isFiniteSemisimpleCategory.trans
    (IsFiniteSemisimpleCategory.iff_of_equivalence ω.reconstructionEquivalence).symm

end CategoryTheory.Functor
