/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Separable

/-!
# Hochschild cohomology and derivations of `k` and `M₂(k)`

For a field `k`, the algebras `k` and `M₂(k)` are Morita equivalent and their full Hochschild
cohomologies agree: both are separable, so `HHⁿ⁺¹ = 0`, and `HH⁰` is the centre, one-dimensional
in both cases. The examples below prove each of these statements. The degree-one cocycles, the
derivations, are different: there are none on `k`, while the derivations of `M₂(k)` form a
three-dimensional space. They are all inner, and `m ↦ (a ↦ a m - m a)` identifies them with
`M₂(k)/k`.

The derivations are the degree-one cohomology of the positive-arity Hochschild complex, which has
no cochains of arity zero; so this is the computation behind the statement that the
positive-arity complex is not Morita-invariant. The identification of the cocycles of the
classical complex used here with the positive-arity `A∞` Hochschild cochains of an algebra
concentrated in degree zero is not made in this file.
-/

public section

namespace TauCeti.Examples.MatrixDerivations

variable (k : Type*) [Field k]

/-- The derivations of `M₂(k)` form a three-dimensional space. -/
theorem finrank_hochschildBimoduleCocycles_one_matrix_two :
    Module.finrank k
      (hochschildBimoduleCocycles k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 1) = 3 :=
  by simp [finrank_hochschildBimoduleCocycles_one_matrix]

/-- The field `k` has no nonzero derivations. -/
example : hochschildBimoduleCocycles k k k 1 = ⊥ :=
  hochschildBimoduleCocycles_one_self_eq_bot k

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

/-- `HH⁰(M₂(k), M₂(k))`, the centre, is one-dimensional. -/
example :
    Module.finrank k
      (hochschildBimoduleCohomology k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 0) =
      1 := by
  rw [← (hochschildBimoduleCohomology.zeroEquiv k _ _).finrank_eq]
  exact finrank_hochschildBimoduleCocycles_zero_matrix k (Fin 2)

/-- `HH⁰(k, k) = k` is one-dimensional: the dimensions of the derivations, none, and of the
centre add up to `dim k = 1`. -/
example : Module.finrank k (hochschildBimoduleCohomology k k k 0) = 1 := by
  have h := (isSeparabilityIdempotent_one_tmul_one k
    ).finrank_hochschildBimoduleCocycles_one_add_finrank_zero k
  rw [hochschildBimoduleCocycles_one_self_eq_bot, finrank_bot, zero_add,
    Module.finrank_self] at h
  rw [← (hochschildBimoduleCohomology.zeroEquiv k k k).finrank_eq, h]

end TauCeti.Examples.MatrixDerivations
