/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Regular.SMul
import TauCeti.Algebra.Homology.HomotopyCategory.Linear

/-!
# Homology on the derived category is linear

For an `R`-linear abelian category `C`, Mathlib makes the derived category `D(C)` an `R`-linear
category. Taking cohomology in a fixed degree is then an `R`-linear functor `D(C) ⥤ C`. In
particular, multiplication by a scalar `r` on an object `M` of `D(C)` induces multiplication by `r`
on every cohomology object `Hⁿ(M)`.

For modules over a commutative ring, it follows that `r` acts injectively on `Hⁿ(M)` exactly when
multiplication by `r` on `M` induces a monomorphism in degree `n`
(`DerivedCategory.mono_homologyFunctor_map_smul_id_iff`).

## Implementation notes

Cohomology on `D(C)` is induced by cohomology on the homotopy category
(`DerivedCategory.homologyFunctorFactorsh`), which is `R`-linear, and a functor out of a
localization is linear as soon as its composite with the localization functor is
(`CategoryTheory.Localization.functor_linear_iff`).
-/

public section

open CategoryTheory

universe v u

namespace DerivedCategory

variable {R : Type*} [Ring R] {C : Type*} [Category* C] [Abelian C] [Linear R C]
  [HasDerivedCategory C]

/-- Taking cohomology in a fixed degree on the derived category is a linear functor. -/
instance (n : ℤ) : (homologyFunctor C n).Linear R :=
  have : Localization.Lifting Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n) (homologyFunctor C n) :=
    ⟨homologyFunctorFactorsh C n⟩
  (Localization.functor_linear_iff Qh (HomotopyCategory.quasiIso C _) R
    (HomotopyCategory.homologyFunctor C _ n) (homologyFunctor C n)).1 inferInstance

/-- Multiplication by `r` on an object `M` of the derived category of `A`-modules induces a
monomorphism on `Hⁿ(M)` exactly when `r` acts injectively on the module `Hⁿ(M)`. -/
theorem mono_homologyFunctor_map_smul_id_iff {A : Type u} [CommRing A]
    [HasDerivedCategory (ModuleCat.{v} A)] {r : A} {M : DerivedCategory (ModuleCat.{v} A)} {n : ℤ} :
    Mono ((homologyFunctor (ModuleCat.{v} A) n).map (r • 𝟙 M)) ↔
      IsSMulRegular ((homologyFunctor (ModuleCat.{v} A) n).obj M) r := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ModuleCat.mono_iff_injective]
  -- the underlying function of `r • 𝟙` is `x ↦ r • x`, whose injectivity is `IsSMulRegular`
  rfl

end DerivedCategory
