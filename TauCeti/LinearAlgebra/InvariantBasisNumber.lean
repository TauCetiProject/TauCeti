/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import TauCeti.RingTheory.LocalRing.Residue
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic

/-!
# The rank condition along ring homomorphisms, for local rings and for monoid algebras

A semiring `R` satisfies the rank condition when every surjective linear map `Rⁿ → Rᵐ` has
`m ≤ n`; equivalently, `B * A = 1` for an `n × m` matrix `A` and an `m × n` matrix `B` forces
`m ≤ n` (`rankCondition_iff_matrix`). Applying a ring homomorphism `f : R →+* S` to the entries
preserves such a matrix identity, so the rank condition passes from `S` back to `R`.

A possibly noncommutative local ring maps onto the division ring `R ⧸ Ring.jacobson R`, which
satisfies the rank condition. Hence every local ring satisfies the rank condition, and in
particular has invariant basis number. Mathlib provides these instances for commutative rings and
for division rings; the local case is needed to identify the projective `K₀` of a noncommutative
local ring with `ℤ`.

A monoid algebra `R[K]` maps onto `R` by the augmentation, so it satisfies the rank condition
whenever `R` does. In particular an integral group ring `ℤ[π]` has invariant basis number, which
the class in the reduced `K₁` of an isomorphism between based free `ℤ[π]`-modules needs.

## Main results

* `RankCondition.of_ringHom`: if `f : R →+* S` and `S` satisfies the rank condition, so does `R`.
* `IsLocalRing.rankCondition`: a possibly noncommutative local ring satisfies the rank condition.
* `MonoidAlgebra.rankCondition`: a monoid algebra over a ring satisfying the rank condition
  satisfies it.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Springer (1999), Chapter 1,
  §1 (Free modules: invariant basis number and the rank condition).
-/

public section

/-- The rank condition pulls back along ring homomorphisms: a matrix identity `B * A = 1`
over `R` maps to one over `S`. -/
theorem RankCondition.of_ringHom {R S : Type*} [Semiring R] [Semiring S] [RankCondition S]
    (f : R →+* S) : RankCondition R :=
  rankCondition_iff_matrix.mpr fun n m A B h ↦ rankCondition_iff_matrix.mp ‹_› n m (A.map f)
    (B.map f) (by rw [← Matrix.map_mul, h, Matrix.map_one _ f.map_zero f.map_one])

/-- A possibly noncommutative local ring satisfies the rank condition, hence has invariant basis
number: it maps onto the division ring `R ⧸ Ring.jacobson R`. -/
instance (priority := 100) IsLocalRing.rankCondition {R : Type*} [Ring R] [IsLocalRing R] :
    RankCondition R :=
  .of_ringHom (Ideal.Quotient.mk (Ring.jacobson R))

/-- A monoid algebra `R[K]` over a semiring satisfying the rank condition satisfies it too, since it
maps onto `R` by the augmentation. In particular an integral group ring `ℤ[π]` has invariant basis
number. -/
instance MonoidAlgebra.rankCondition {R K : Type*} [Semiring R] [RankCondition R] [Monoid K] :
    RankCondition (MonoidAlgebra R K) :=
  .of_ringHom (MonoidAlgebra.augmentation R K)
