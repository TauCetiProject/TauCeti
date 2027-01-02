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
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Mul

/-!
# Linear maps and products preserving nonnegative coordinates

Let `R` be an ordered semiring. The elements of an `R`-module with nonnegative coordinates in a
given basis are the nonnegative linear combinations of the basis vectors. So a linear map carries
every such element to one with nonnegative coordinates in a second basis as soon as it does so for
the basis vectors, and in an algebra whose basis has nonnegative structure constants the product of
two such elements is again one, and so are the powers of such an element if `1` is one. If `R` is
strictly ordered, no cancellation occurs in a product of two such elements: every basis vector
occurring in a product of basis vectors of the factors occurs in it.

Over `ℤ` an element with nonnegative coordinates is a finite sum of basis vectors, each repeated as
often as its coordinate says. A property that passes to finite sums therefore holds for all such
elements as soon as it holds for the basis vectors. Moreover the basis vectors are indecomposable: a
basis vector is not the sum of two nonzero elements with nonnegative coordinates.

## Main results

* `Module.Basis.repr_self_nonneg`: the basis vectors themselves have nonnegative coordinates.
* `Module.Basis.repr_sum_smul_nonneg`: a finite combination, with nonnegative coefficients, of
  elements with nonnegative coordinates has nonnegative coordinates.
* `Module.Basis.repr_sub_sum_smul_nonneg`: removing finitely many coordinates from an element with
  nonnegative coordinates leaves nonnegative coordinates.
* `Module.Basis.repr_map_nonneg`: a linear map sending the vectors of a basis to elements with
  nonnegative coordinates sends every element with nonnegative coordinates to such an element.
* `Module.Basis.repr_mul_nonneg`: if the products of the basis vectors have nonnegative
  coordinates, then so have the products of any elements with nonnegative coordinates.
* `Module.Basis.repr_pow_nonneg`: under the same hypothesis, and if `1` has nonnegative coordinates,
  the powers of an element with nonnegative coordinates have nonnegative coordinates.
* `Module.Basis.repr_mul_ne_zero`: under the same hypothesis, a basis vector occurring in
  `b i * b j` occurs in `x * y` whenever `b i` occurs in `x` and `b j` occurs in `y`.
* `Module.Basis.eq_sum_sigma_range_of_repr_nonneg`: an element with nonnegative coordinates in a
  basis over `ℤ` is a finite sum of basis vectors.
* `Module.Basis.eq_zero_or_eq_zero_of_add_eq_of_repr_nonneg`: a vector of a basis over `ℤ` is not
  the sum of two nonzero elements with nonnegative coordinates.
-/

public section

namespace Module.Basis

variable {ι κ R M N : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]

/-- The vectors of a basis have nonnegative coordinates in that basis. -/
theorem repr_self_nonneg [AddCommMonoid M] [Module R M] (b : Basis ι R M) (i j : ι) :
    0 ≤ b.repr (b i) j := by
  rw [b.repr_self]
  exact Finsupp.single_nonneg.mpr zero_le_one j

/-- A finite combination `∑ i ∈ s, w i • v i` with nonnegative coefficients of elements with
nonnegative coordinates has nonnegative coordinates. -/
theorem repr_sum_smul_nonneg [AddCommMonoid M] [Module R M] (b : Basis ι R M) {s : Finset κ}
    {w : κ → R} (hw : ∀ i ∈ s, 0 ≤ w i) {v : κ → M} (hv : ∀ i ∈ s, ∀ j, 0 ≤ b.repr (v i) j)
    (j : ι) : 0 ≤ b.repr (∑ i ∈ s, w i • v i) j := by
  rw [map_sum, sum_apply]
  refine Finset.sum_nonneg fun i hi ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul]
  exact mul_nonneg (hw i hi) (hv i hi j)

/-- Removing finitely many coordinates from an element with nonnegative coordinates leaves
nonnegative coordinates. -/
theorem repr_sub_sum_smul_nonneg {ι R M : Type*} [Ring R] [Preorder R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) {x : M} (hx : ∀ i, 0 ≤ b.repr x i) (s : Finset ι) (j : ι) :
    0 ≤ b.repr (x - ∑ i ∈ s, b.repr x i • b i) j := by
  rw [map_sub, sub_apply]
  by_cases hj : j ∈ s
  · rw [b.repr_finsetSum_smul_self_apply s (b.repr x) (absurd hj), sub_self]
  · -- The next lemma is applied with `f := id`, and `b (id i)` unfolds to `b i`.
    have h : b.repr (∑ i ∈ s, b.repr x i • b i) j = 0 :=
      b.repr_sum_smul_apply_eq_zero_of_notMem_image (f := id) _ (by simpa using hj)
    rw [h, sub_zero]
    exact hx j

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

/-- If every product `b i * b j` has nonnegative coordinates in the basis `b`, and so has `1`, then
so has every power of an element with nonnegative coordinates. -/
theorem repr_pow_nonneg {A : Type*} [Semiring A] [Module R A] [SMulCommClass R A A]
    [IsScalarTower R A A] (b : Basis ι R A) (h : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
    (h1 : ∀ i, 0 ≤ b.repr 1 i) {x : A} (hx : ∀ i, 0 ≤ b.repr x i) (n : ℕ) (i : ι) :
    0 ≤ b.repr (x ^ n) i := by
  induction n generalizing i with
  | zero => rw [pow_zero]; exact h1 i
  | succ n ih => rw [pow_succ]; exact b.repr_mul_nonneg h ih hx i

/-- **Nonnegative structure constants exclude cancellation in products of nonnegative elements**: if
every product of basis vectors has nonnegative coordinates in the basis `b`, and `x` and `y` have
nonnegative coordinates, then a basis vector occurring in `b i * b j` occurs in `x * y` whenever
`b i` occurs in `x` and `b j` occurs in `y`. -/
theorem repr_mul_ne_zero {R A : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    [NonUnitalNonAssocSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    (b : Basis ι R A) (h : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {x y : A}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) {i j k : ι} (hi : b.repr x i ≠ 0)
    (hj : b.repr y j ≠ 0) (hk : b.repr (b i * b j) k ≠ 0) : b.repr (x * y) k ≠ 0 := by
  have hnn (i j : ι) : 0 ≤ b.repr x i * (b.repr y j * b.repr (b i * b j) k) :=
    mul_nonneg (hx i) (mul_nonneg (hy j) (h i j k))
  rw [repr_mul]
  exact (Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
    ⟨i, Finsupp.mem_support_iff.2 hi, Finset.sum_pos' (fun j _ => hnn i j)
      ⟨j, Finsupp.mem_support_iff.2 hj, mul_pos ((hx i).lt_of_ne' hi)
        (mul_pos ((hy j).lt_of_ne' hj) ((h i j k).lt_of_ne' hk))⟩⟩).ne'

/-- **An element with nonnegative integer coordinates is a sum of basis vectors**, the vector `b i`
being repeated `b.repr x i` times. -/
theorem eq_sum_sigma_range_of_repr_nonneg [AddCommMonoid M] [Module ℤ M] (b : Basis ι ℤ M) {x : M}
    (hx : ∀ i, 0 ≤ b.repr x i) :
    x = ∑ p ∈ (b.repr x).support.sigma fun i => Finset.range (b.repr x i).toNat, b p.1 := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.toNat_of_nonneg (hx i)]

/-- **The vectors of a basis over `ℤ` are indecomposable** among the elements with nonnegative
coordinates: if `x` and `y` have nonnegative coordinates and `x + y` is a basis vector, then `x = 0`
or `y = 0`. -/
theorem eq_zero_or_eq_zero_of_add_eq_of_repr_nonneg [AddCommMonoid M] [Module ℤ M]
    (b : Basis ι ℤ M) {x y : M} (hx : ∀ j, 0 ≤ b.repr x j) (hy : ∀ j, 0 ≤ b.repr y j) {i : ι}
    (h : x + y = b i) : x = 0 ∨ y = 0 := by
  have key (j : ι) : b.repr x j + b.repr y j = Finsupp.single i 1 j := by
    simpa using congr(b.repr $h j)
  -- The coordinates at `j ≠ i` vanish, and one of the two coordinates at `i` does.
  have hne (j : ι) (hj : j ≠ i) : b.repr x j = 0 ∧ b.repr y j = 0 := by
    have h1 := key j
    rw [Finsupp.single_eq_of_ne hj] at h1
    have h2 := hx j
    have h3 := hy j
    omega
  have hi : b.repr x i = 0 ∨ b.repr y i = 0 := by
    have h1 := key i
    rw [Finsupp.single_eq_same] at h1
    have h2 := hx i
    have h3 := hy i
    omega
  have hzero {z : M} (hz : ∀ j ≠ i, b.repr z j = 0) (hzi : b.repr z i = 0) : z = 0 := by
    refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · exact hzi
    · exact hz j hj
  exact hi.imp (hzero fun j hj => (hne j hj).1) (hzero fun j hj => (hne j hj).2)

end Module.Basis
