/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Separable
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Hochschild cohomology and derivations of `k` and `M₂(k)`

For a field `k`, the algebras `k` and `M₂(k)` are Morita equivalent and their full Hochschild
cohomologies agree: both are separable, so `HHⁿ⁺¹ = 0`, and `HH⁰` is the centre, one-dimensional
in both cases. The degree-one cocycles, the derivations, are different: there are none on `k`,
while the derivations of `Matrix ι ι k` form a space of dimension `card ι ^ 2 - 1`, three for
`M₂(k)`. They are all inner, and `m ↦ (a ↦ a m - m a)` identifies them with `M₂(k)/k`.

The derivations are the degree-one cohomology of the positive-arity Hochschild complex, which has
no cochains of arity zero; so this is the computation behind the statement that the
positive-arity complex is not Morita-invariant. The identification of the cocycles of the
classical complex used here with the positive-arity `A∞` Hochschild cochains of an algebra
concentrated in degree zero is not made in this file.
-/

public section

open MulOpposite

namespace TauCeti.Examples.MatrixDerivations

variable (k : Type*) [Field k] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The centre of the matrix algebra over a field, as the degree-zero Hochschild cocycles, is
one-dimensional. -/
theorem finrank_hochschildBimoduleCocycles_zero_matrix [Nonempty ι] :
    Module.finrank k (hochschildBimoduleCocycles k (Matrix ι ι k) (Matrix ι ι k) 0) = 1 := by
  let c := MultilinearMap.constLinearEquivOfIsEmpty k (RingHom.id k)
    (fun _ : Fin 0 ↦ Matrix ι ι k) (Matrix ι ι k)
  let f : k →ₗ[k] (Fin 0 → Matrix ι ι k) →ₘₗ[k] Matrix ι ι k :=
    c.toLinearMap ∘ₗ Algebra.linearMap k (Matrix ι ι k)
  have hf : Function.Injective f := c.injective.comp (FaithfulSMul.algebraMap_injective k _)
  have hrange : LinearMap.range f = hochschildBimoduleCocycles k (Matrix ι ι k) _ 0 := by
    ext ψ
    rw [mem_hochschildBimoduleCocycles_zero_iff, LinearMap.mem_range]
    simp only [op_smul_eq_mul, smul_eq_mul]
    constructor
    · rintro ⟨r, rfl⟩ x
      simp [f, c, Algebra.commutes]
    · intro h
      obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_of_commute_single (M := ψ 0)
        fun i j _ ↦ h _
      refine ⟨r, MultilinearMap.ext fun x ↦ ?_⟩
      simp only [f, c, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        Algebra.linearMap_apply, MultilinearMap.constLinearEquivOfIsEmpty_apply,
        MultilinearMap.constOfIsEmpty_apply, Function.const_apply]
      rw [Subsingleton.elim x 0, ← hr, Matrix.algebraMap_eq_diagonal]
      rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hf, Module.finrank_self]

/-- **The derivations of `Matrix ι ι k` have dimension `card ι ^ 2 - 1`**: they are the
degree-one Hochschild cocycles, all inner, modulo the one-dimensional centre. -/
theorem finrank_hochschildBimoduleCocycles_one_matrix [Nonempty ι] :
    Module.finrank k (hochschildBimoduleCocycles k (Matrix ι ι k) (Matrix ι ι k) 1) =
      Fintype.card ι ^ 2 - 1 := by
  have h := (isSeparabilityIdempotent_matrix_sum_single k (Classical.arbitrary ι)
    ).finrank_hochschildBimoduleCocycles_one_add_finrank_zero (Matrix ι ι k)
  rw [finrank_hochschildBimoduleCocycles_zero_matrix, Module.finrank_matrix,
    Module.finrank_self, mul_one] at h
  rw [sq]
  omega

/-- The derivations of `M₂(k)` form a three-dimensional space. -/
theorem finrank_hochschildBimoduleCocycles_one_matrix_two :
    Module.finrank k
      (hochschildBimoduleCocycles k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 1) = 3 :=
  by simp [finrank_hochschildBimoduleCocycles_one_matrix]

/-- The field `k` has no nonzero derivations: its degree-one Hochschild cocycles vanish. -/
theorem hochschildBimoduleCocycles_one_self : hochschildBimoduleCocycles k k k 1 = ⊥ := by
  rw [(isSeparabilityIdempotent_one_tmul_one k).hochschildBimoduleCocycles_one_eq_range k,
    ← hochschildBimoduleCoboundaries_succ, eq_bot_iff]
  intro ψ hψ
  obtain ⟨m, hm⟩ := (mem_hochschildBimoduleCoboundaries_one_iff ψ).mp hψ
  rw [Submodule.mem_bot]
  ext
  rw [hm]
  simp [mul_comm]

/-- `M₂(k)` has the same full Hochschild cohomology as `k` in positive degrees: it vanishes. -/
example (n : ℕ) :
    Subsingleton
      (hochschildBimoduleCohomology k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)
        (n + 1)) :=
  hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent _
    (isSeparabilityIdempotent_matrix_sum_single k 0) n

/-- `HHⁿ⁺¹(k, k) = 0`. -/
example (n : ℕ) : Subsingleton (hochschildBimoduleCohomology k k k (n + 1)) :=
  hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent _
    (isSeparabilityIdempotent_one_tmul_one k) n

/-- `HH⁰(M₂(k), M₂(k))`, the centre, is one-dimensional, as is `HH⁰(k, k) = k`. -/
example :
    Module.finrank k
      (hochschildBimoduleCohomology k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 0) =
      1 := by
  rw [← (LinearEquiv.ofBijective _ ⟨hochschildBimoduleCohomology.mk_zero_injective k _ _ ,
    hochschildBimoduleCohomology.mk_surjective k _ _ 0⟩).finrank_eq]
  exact finrank_hochschildBimoduleCocycles_zero_matrix k (Fin 2)

end TauCeti.Examples.MatrixDerivations
