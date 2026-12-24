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
import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-!
# Scalar multiplication on the cohomology of complexes of modules

Let `A` be a commutative ring, `r` an element of `A` and `M` an object of the derived category
`D(A)`. Taking cohomology is an `A`-linear functor, so multiplication by `r` on `M` induces
multiplication by `r` on every cohomology module `Hⁿ(M)`. Hence `r` acts injectively on `Hⁿ(M)`
exactly when multiplication by `r` on `M` induces a monomorphism in degree `n`
(`DerivedCategory.mono_homologyFunctor_map_smul_id_iff`).
-/

public section

open CategoryTheory

universe v u

namespace DerivedCategory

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
