/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Order

/-!
# Linear maps and products preserving nonnegative coordinates

Let `R` be an ordered semiring. The elements of an `R`-module with nonnegative coordinates in a
given basis are the nonnegative linear combinations of the basis vectors. So a linear map carries
every such element to one with nonnegative coordinates in a second basis as soon as it does so for
the basis vectors, and in an algebra whose basis has nonnegative structure constants the product of
two such elements is again one.

## Main results

* `Module.Basis.repr_self_nonneg`: the basis vectors themselves have nonnegative coordinates.
* `Module.Basis.repr_map_nonneg`: a linear map sending the vectors of a basis to elements with
  nonnegative coordinates sends every element with nonnegative coordinates to such an element.
* `Module.Basis.repr_mul_nonneg`: if the products of the basis vectors have nonnegative
  coordinates, then so have the products of any elements with nonnegative coordinates.
-/

public section

namespace Module.Basis

variable {ι κ R M N : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The vectors of a basis have nonnegative coordinates in that basis. -/
theorem repr_self_nonneg [AddCommMonoid M] [Module R M] (b : Basis ι R M) (i j : ι) :
    0 ≤ b.repr (b i) j := by
  rw [b.repr_self]
  exact Finsupp.single_nonneg.mpr zero_le_one j

/-- **A linear map preserves nonnegative coordinates if it does so on the basis vectors**: if every
`φ (b i)` has nonnegative coordinates in the basis `c`, then so has `φ x` for every `x` with
nonnegative coordinates in the basis `b`. -/
theorem repr_map_nonneg [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {F : Type*} [FunLike F M N] [LinearMapClass F R M N] (b : Basis ι R M) (c : Basis κ R N)
    (φ : F) (h : ∀ i j, 0 ≤ c.repr (φ (b i)) j)
    {x : M} (hx : ∀ i, 0 ≤ b.repr x i) (j : κ) : 0 ≤ c.repr (φ x) j := by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
    sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, map_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg (hx i) (h i j)

/-- **Nonnegative structure constants give nonnegative products**: if every product `b i * b j` has
nonnegative coordinates in the basis `b`, then so has `x * y` for all `x` and `y` with nonnegative
coordinates. -/
theorem repr_mul_nonneg {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (b : Basis ι R A)
    (h : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {x y : A}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) (k : ι) : 0 ≤ b.repr (x * y) k :=
  -- `LinearMap.mulRight R y x` and `LinearMap.mulLeft R x y` are both `x * y` by definition
  b.repr_map_nonneg b (LinearMap.mulRight R y)
    (fun i => b.repr_map_nonneg b (LinearMap.mulLeft R (b i)) (h i) hy) hx k

end Module.Basis
