/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Polynomial.Module.DegreeLT

/-!
# Division by a monic polynomial in a polynomial module: checks

Over `ℤ`, the coordinates of a quotient `ℤ[q] ⧸ f ℤ[q]` by a monic polynomial `f` are the
coefficients of remainders:

* modulo `q - 1`, the degree-one vector `q` and the constant vector `1` have the same class, with
  the single coordinate `1`, their value at `q = 1`;
* modulo `q - 2`, the coordinate of `q² + 3` is its value `7` at `q = 2`;
* modulo `(q - 1) ^ 2`, the vector `q - 1` keeps its first jet: its coordinates are its
  coefficients `(-1, 1)`;
* the constant vector `3` is not a multiple of `q - 1`, as it is a nonzero vector of degree less
  than one;
* the coordinates are natural: the integral vector `3q` and its rational image have the same
  coordinate `3` modulo `q - 1`.
-/

open Polynomial PolynomialModule

/-- Modulo `q - 1` the degree-one vector `q` and the constant vector `1` have the same class: both
have the single coordinate `1`, their value at `q = 1`. -/
example : (Submodule.Quotient.mk (single ℤ 1 1) : PolynomialModule ℤ ℤ ⧸
      (Ideal.span {(X - C 1 : ℤ[X])} • ⊤ : Submodule ℤ[X] (PolynomialModule ℤ ℤ))) =
    Submodule.Quotient.mk (single ℤ 0 1) := by
  refine (quotientSMulTopEquivPi ℤ (monic_X_sub_C 1)).injective ?_
  rw [quotientSMulTopEquivPi_mk_single, quotientSMulTopEquivPi_mk_single,
    modByMonic_X_sub_C_eq_C_eval, modByMonic_X_sub_C_eq_C_eval]
  simp

/-- Modulo `q - 2` the coordinate of the vector `q² + 3` is its value `7` at `q = 2`. -/
example : quotientSMulTopEquivPi ℤ (monic_X_sub_C 2)
    (Submodule.Quotient.mk (single ℤ 2 1 + single ℤ 0 3))
      ⟨0, by rw [natDegree_X_sub_C]; exact Nat.one_pos⟩ = 7 := by
  rw [Submodule.Quotient.mk_add, map_add, quotientSMulTopEquivPi_mk_single,
    quotientSMulTopEquivPi_mk_single, modByMonic_X_sub_C_eq_C_eval,
    modByMonic_X_sub_C_eq_C_eval]
  norm_num

/-- Modulo `(q - 1) ^ 2` the vector `q - 1` keeps its first jet: it has degree less than two, so its
coordinates are its coefficients `(-1, 1)`. -/
example (i : Fin ((X - C 1 : ℤ[X]) ^ 2).natDegree) :
    quotientSMulTopEquivPi ℤ ((monic_X_sub_C (1 : ℤ)).pow 2)
      (Submodule.Quotient.mk (single ℤ 1 1 + single ℤ 0 (-1))) i =
        if (i : ℕ) = 0 then -1 else 1 := by
  have hd : ((X - C 1 : ℤ[X]) ^ 2).natDegree = 2 := by
    rw [(monic_X_sub_C 1).natDegree_pow, natDegree_X_sub_C]
  rw [quotientSMulTopEquivPi_mk_of_mem _
    (add_mem (single_mem_degreeLT (by lia) 1) (single_mem_degreeLT (by lia) (-1)))]
  obtain h | h : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by have := i.isLt; lia
  all_goals simp [h]

/-- The constant vector `3` is not a multiple of `q - 1`: it is a nonzero vector of degree less than
one. -/
example : ¬∃ y : PolynomialModule ℤ ℤ, (X - C 1 : ℤ[X]) • y = single ℤ 0 3 := by
  rintro ⟨y, hy⟩
  have hdeg : single ℤ 0 (3 : ℤ) ∈ degreeLT ℤ ℤ (X - C (1 : ℤ)).natDegree :=
    single_mem_degreeLT (by rw [natDegree_X_sub_C]; exact Nat.one_pos) 3
  have hmul : single ℤ 0 (3 : ℤ) ∈ (Ideal.span {(X - C 1 : ℤ[X])} • ⊤ :
      Submodule ℤ[X] (PolynomialModule ℤ ℤ)).restrictScalars ℤ :=
    (Submodule.restrictScalars_mem ℤ _ _).2
      (hy ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)
  have h0 := (Submodule.disjoint_def.1 (isCompl_degreeLT_span_smul_top
    (M := ℤ) (monic_X_sub_C 1)).disjoint) _ hdeg hmul
  simpa using congrArg (fun v : PolynomialModule ℤ ℤ ↦ v.coeff 0) h0

/-- The coordinates are natural: the integral vector `3q` and its rational image have the same
coordinate `3` modulo `q - 1`. -/
example : quotientSMulTopEquivPi ℚ (monic_X_sub_C (1 : ℤ))
    (Submodule.Quotient.mk (map ℤ (Algebra.linearMap ℤ ℚ) (single ℤ 1 3))) = fun _ ↦ 3 := by
  rw [quotientSMulTopEquivPi_mk_map, quotientSMulTopEquivPi_mk_single,
    modByMonic_X_sub_C_eq_C_eval]
  ext i
  have hi : (i : ℕ) = 0 := by have := i.isLt; have := natDegree_X_sub_C (1 : ℤ); lia
  simp [hi]

