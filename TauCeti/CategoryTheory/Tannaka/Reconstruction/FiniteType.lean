/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Tensor.Generator
public import TauCeti.CategoryTheory.Monoidal.CartanFamily
public import TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra

/-!
# Finite type of the Hopf algebra of a rigid neutral Tannakian category

Let `K` be a field, `C` an essentially small abelian `K`-linear braided monoidal category with
right duals, and `ω : C ⥤ ModuleCat K` a `K`-linear, exact and faithful braided monoidal
functor with finite-dimensional values, so that `C` is equivalent to the finite comodules over
the commutative Hopf algebra `B = ω.ReconstructionCoalgebra`
(`TauCeti.CategoryTheory.Tannaka.Reconstruction.HopfAlgebra`). This file proves that `B` is a
finitely generated `K`-algebra, that is, the affine group scheme `Spec B` is of finite type,
exactly when one object of `C` tensor-generates `C` with its right dual
(`TauCeti.IsTensorGenerator`): every object is a quotient of a subobject of a finite direct sum
of tensor words `X^{⊗ a} ⊗ (Xᘁ)^{⊗ b}`. The criterion holds over every field.

The proof transports the criterion for finite comodules,
`TauCeti.FGComoduleCat.finiteType_iff_exists_isTensorGenerator`, along the braided monoidal
equivalence `ω.reconstructionEquivalence` with
`CategoryTheory.Equivalence.exists_isTensorGenerator_iff`. The left duals that the antipode of `B`
is built from come from the right duals and the braiding
(`CategoryTheory.BraidedCategory.leftRigidCategoryOfRightRigidCategory`).

In particular `B` is finitely generated if the simple objects of `C` form a Cartan family
(`TauCeti.IsCartanFamily`) with finitely generated index. This is stated with left duals, from which
the antipode of `B` is built.

As a check, the reconstructed Hopf algebra of the identity fibre of `FGModuleCat K` is `K`, so
`FGModuleCat K` has a tensor generator.

## Main results

* `CategoryTheory.Functor.finiteType_reconstructionCoalgebra_iff_exists_isTensorGenerator`: the
  Hopf algebra of `ω` is finitely generated exactly when `C` has a tensor generator.
* `CategoryTheory.Functor.finiteType_reconstructionCoalgebra_of_isCartanFamily`: finite type from a
  Cartan family.
* `TauCeti.FGModuleCat.exists_isTensorGenerator`: the check for the identity fibre.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), Proposition 2.20(b).
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

universe w v u

-- An abelian category has finite biproducts; Mathlib keeps this a local instance.
attribute [local instance] Abelian.hasFiniteBiproducts

namespace CategoryTheory.Functor

variable {K : Type u} [Field K] {C : Type v} [Category.{w} C] [EssentiallySmall.{u} C]
  [Abelian C] (ω : C ⥤ ModuleCat.{u} K) [ω.Additive] [PreservesFiniteLimits ω]
  [ω.PreservesEpimorphisms] [∀ X, Module.Finite K (ω.obj X)]
  [CategoryTheory.Linear K C] [ω.Linear K] [ω.Faithful]
  [MonoidalCategory C] [BraidedCategory C] [ω.Braided] [RightRigidCategory C]

/-- **Finite type is tensor generation.** The Hopf algebra of a rigid neutral Tannakian category
is a finitely generated `K`-algebra exactly when some object of `C` tensor-generates `C` with its
right dual (Deligne–Milne, Proposition 2.20(b)). -/
theorem finiteType_reconstructionCoalgebra_iff_exists_isTensorGenerator :
    Algebra.FiniteType K ω.ReconstructionCoalgebra ↔ ∃ X : C, IsTensorGenerator X :=
  letI := BraidedCategory.leftRigidCategoryOfRightRigidCategory (C := C)
  FGComoduleCat.finiteType_iff_exists_isTensorGenerator.trans
    ω.reconstructionEquivalence.exists_isTensorGenerator_iff

omit [RightRigidCategory C] in
/-- If the simple objects of a rigid neutral Tannakian category form a Cartan family indexed by a
finitely generated `M`, its group is of finite type. -/
theorem finiteType_reconstructionCoalgebra_of_isCartanFamily [LeftRigidCategory C]
    {M : Type*} [Add M] [IsAddFG M] {S : M → C} (hS : IsCartanFamily S) :
    Algebra.FiniteType K ω.ReconstructionCoalgebra :=
  letI := BraidedCategory.rightRigidCategoryOfLeftRigidCategory (C := C)
  ω.finiteType_reconstructionCoalgebra_iff_exists_isTensorGenerator.2 hS.exists_isTensorGenerator

end CategoryTheory.Functor

namespace TauCeti.FGModuleCat

variable (K : Type u) [Field K]

/-- The category of finite-dimensional vector spaces has a tensor generator, because the Hopf
algebra of its identity fibre is `K` (`TauCeti.FGModuleCat.forget₂ReconstructionBialgEquiv`), a
finitely generated `K`-algebra. -/
theorem exists_isTensorGenerator : ∃ X : FGModuleCat.{u} K, IsTensorGenerator X := by
  have : Algebra.FiniteType K
      (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).ReconstructionCoalgebra :=
    .of_surjective (Algebra.ofId K _)
      (algebraMap_forget₂_reconstructionCoalgebra_surjective K)
  exact (forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
    ).finiteType_reconstructionCoalgebra_iff_exists_isTensorGenerator.1 this

end TauCeti.FGModuleCat
