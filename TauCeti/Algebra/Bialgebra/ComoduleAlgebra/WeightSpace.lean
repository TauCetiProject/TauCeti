/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations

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
* `TauCeti.ComoduleAlgebra.weightProj_mem_mul`: the weight projections preserve a product of ideals
  that they preserve.
* `TauCeti.ComoduleAlgebra.weightProj_mem_pow`: the weight projections preserve the powers of an
  ideal that they preserve.
* `AlgHom.pointAct_apply_of_mem_weightSpace`: the action of `D(M)` on the value of a function of a
  given weight.
* `TauCeti.ComoduleAlgebra.coeff_orbitAlgHom`: the coefficients of the orbit map of a point.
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

/-! ### Weights and points -/

section Points

variable {R M A : Type*} [CommSemiring R] [CommMonoid M] [Semiring A] [Algebra R A]
  [ComoduleAlgebra R (MonoidAlgebra R M) A]

/-- A point `g` of `D(M)` multiplies the value of a function of weight `m` by the value of the
character `m` at `g`. -/
theorem _root_.AlgHom.pointAct_apply_of_mem_weightSpace {S : Type*} [CommSemiring S] [Algebra R S]
    {m : M} {a : A} (ha : a ∈ weightSpace R M A m) (p : A →ₐ[R] S)
    (g : WithConv (MonoidAlgebra R M →ₐ[R] S)) :
    p.pointAct g a = p a * g.ofConv (MonoidAlgebra.single m 1) := by
  rw [AlgHom.pointAct_apply, mem_weightSpace.mp ha]
  simp

/-- The coefficients of the orbit map of a point `q` for an action of `D(M)` are the values at `q`
of the weight components. -/
@[simp]
theorem coeff_orbitAlgHom (q : A →ₐ[R] R) (a : A) (m : M) :
    (orbitAlgHom (MonoidAlgebra R M) q a).coeff m = q (weightProj R M A m a) := by
  rw [orbitAlgHom_apply, matrixCoefficient_def, weightProj_apply]
  induction coact (R := R) (C := MonoidAlgebra R M) a with
  | add x y hx hy => simp only [map_add, MonoidAlgebra.coeff_add, add_apply, hx, hy]
  | tmul b f => simp [mul_comm]

end Points

end TauCeti.ComoduleAlgebra
