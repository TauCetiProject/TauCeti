/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Corestrict

/-!
# Weight submodules of comodule algebras over monoid algebras

Let `M` be a monoid and let `A` be an `R`-algebra with a comodule algebra structure over the monoid
algebra `R[M]`. The coaction decomposes `A` into weight submodules. This file proves that this
decomposition is multiplicative, and draws the consequence for ideals: call an ideal *homogeneous*
if the weight projections preserve it; then products and powers of homogeneous ideals are
homogeneous.

When `M` and `A` are commutative this is an action of the diagonalizable monoid scheme `D(M)` on
`Spec A`, and a homogeneous ideal defines a closed subscheme that the action preserves.

## Main results

* `TauCeti.ComoduleAlgebra.mul_mem_weightSpace`: weights multiply in a comodule algebra.
* `TauCeti.DiagonalizableGroup.one_mem_weightSpace` and
  `TauCeti.DiagonalizableGroup.mul_mem_weightSpace`: the same for a comodule algebra over any
  bialgebra `H` and the weights for a homomorphism `H → R[M]`, for example for the functions on an
  affine group and a diagonalizable subgroup.
* `TauCeti.ComoduleAlgebra.weightProj_mem_mul`: the weight projections preserve a product of ideals
  that they preserve.
* `TauCeti.ComoduleAlgebra.weightProj_mem_pow`: the weight projections preserve the powers of an
  ideal that they preserve.
-/

public section

namespace TauCeti.ComoduleAlgebra

open Comodule

variable {R M A : Type*} [CommSemiring R] [Monoid M] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R M) A]

/-- **Weights multiply in a comodule algebra over `R[M]`**: the product of a function of weight
`m` and a function of weight `n` has weight `m * n`. -/
theorem mul_mem_weightSpace {m n : M} {a b : A} (ha : a ∈ weightSpace R M A m)
    (hb : b ∈ weightSpace R M A n) : a * b ∈ weightSpace R M A (m * n) := by
  rw [mem_weightSpace, ← coactAlgHom_apply] at ha hb ⊢
  rw [map_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
    one_mul]

/-- The weight projections preserve a product of ideals that they preserve. -/
theorem weightProj_mem_mul {I J : Ideal A} (hI : ∀ m, ∀ a ∈ I, weightProj R M A m a ∈ I)
    (hJ : ∀ m, ∀ a ∈ J, weightProj R M A m a ∈ J) (m : M) {a : A} (ha : a ∈ I * J) :
    weightProj R M A m a ∈ I * J := by
  classical
  induction ha using Submodule.mul_induction_on' with
  | mem_mul_mem b hb c hc =>
    -- The weight components of `b * c` are sums of products of weight components.
    rw [← weightDecomposition_sum (R := R) (G := M) b,
      ← weightDecomposition_sum (R := R) (G := M) c, Finsupp.sum, Finsupp.sum,
      Finset.sum_mul_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have hij := mul_mem_weightSpace (weightProj_mem_weightSpace (R := R) i b)
      (weightProj_mem_weightSpace (R := R) j c)
    rcases eq_or_ne m (i * j) with rfl | hm
    · rw [weightProj_of_mem hij]
      exact Ideal.mul_mem_mul (hI i b hb) (hJ j c hc)
    · rw [weightProj_of_mem_of_ne hm hij]
      exact zero_mem _
  | add b _ c _ hb hc => rw [map_add]; exact add_mem hb hc

/-- The weight projections preserve the powers of an ideal that they preserve. -/
theorem weightProj_mem_pow {I : Ideal A} (hI : ∀ m, ∀ a ∈ I, weightProj R M A m a ∈ I)
    (n : ℕ) (m : M) {a : A} (ha : a ∈ I ^ n) : weightProj R M A m a ∈ I ^ n := by
  induction n generalizing m a with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at ha ⊢
    exact weightProj_mem_mul (fun m _ hb ↦ ih m hb) hI m ha

end TauCeti.ComoduleAlgebra

namespace TauCeti.DiagonalizableGroup

variable {R H M A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Monoid M] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A] (π : H →ₐc[R] MonoidAlgebra R M)

/-- The unit of a comodule algebra has weight `1`. -/
theorem one_mem_weightSpace : (1 : A) ∈ weightSpace A π.toCoalgHom 1 := by
  simp [ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]

variable {π} in
/-- **Weights multiply in a comodule algebra**: for a homomorphism `D(M) → G`, the product of a
function of weight `m` and a function of weight `n` has weight `m * n`. -/
theorem mul_mem_weightSpace {m n : M} {a b : A} (ha : a ∈ weightSpace A π.toCoalgHom m)
    (hb : b ∈ weightSpace A π.toCoalgHom n) : a * b ∈ weightSpace A π.toCoalgHom (m * n) := by
  let := ComoduleAlgebra.Corestrict (A := A) π
  rw [weightSpace_eq_comoduleWeightSpace, ← ComoduleAlgebra.toComodule_corestrict] at ha hb ⊢
  exact ComoduleAlgebra.mul_mem_weightSpace ha hb

end TauCeti.DiagonalizableGroup
