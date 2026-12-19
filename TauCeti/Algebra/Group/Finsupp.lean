/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.GroupTheory.Divisible

public import Mathlib.Data.Finsupp.SMulWithZero

/-!
# Additive group properties of finitely supported functions

Coercion to functions is an injective additive monoid homomorphism `(ι →₀ M) →+ (ι → M)`, so
finitely supported functions have trivial additive units whenever their values do. For a
commutative `M` this says that zero-sum-freeness passes to `ι →₀ M`; it is the coefficientwise
form of zero-sum-freeness for monoid algebras and polynomials.

Finitely supported functions inherit divisibility under the pointwise action when the scalar
type has zero and scalar multiplication preserves zero in the values.
-/

public section

namespace TauCeti

/-- Finitely supported functions have trivial additive units when their values do. -/
instance instSubsingletonAddUnitsFinsupp {ι M : Type*} [AddMonoid M]
    [Subsingleton (AddUnits M)] : Subsingleton (AddUnits (ι →₀ M)) :=
  (AddUnits.map_injective (f := FunLike.coeAddMonoidHom (ι →₀ M) ι fun _ ↦ M)
      DFunLike.coe_injective).subsingleton

/-- If the scalar type has zero and the action preserves zero in the values, finitely supported
functions into a divisible additive monoid are divisible under the pointwise action. -/
instance instIsDivisibleByFinsupp {ι M R : Type*} [AddMonoid M] [Zero R]
    [SMulZeroClass R M] [IsDivisibleBy M R] : IsDivisibleBy (ι →₀ M) R :=
  (isDivisibleBy_iff_smul_surjective _ R).2 fun {n} hn x ↦ by
    obtain ⟨y, hy⟩ := Finsupp.mapRange_surjective (fun a : M ↦ n • a) (smul_zero n)
      (IsDivisibleBy.surjective_smul M R hn) x
    exact ⟨y, by ext i; exact congrArg (fun f : ι →₀ M ↦ f i) hy⟩

end TauCeti
