/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Chebyshev

/-!
# Coordinate monomials and powers of the norm

Let `b` be a finite basis of a normed space `E`, and write `x_i = b.repr x i` for the coordinates
of `x`. Powers of the norm and monomials in the coordinates control each other:

* a monomial of degree `|α| = ∑ i, α i` is at most `(C ‖x‖) ^ |α|`, where `C` is the norm of the
  coordinate isomorphism `b.equivFunL` (`Module.Basis.norm_prod_repr_pow_le`);
* `(1 + ‖x‖) ^ k` is at most a constant times `1 + ∑ i, (‖b i‖ ‖x_i‖) ^ k`, so the constant `1` and
  the pure powers of order `k` suffice (`Module.Basis.one_add_norm_pow_le`).

Weights of polynomial growth in `‖x‖` may therefore be replaced by monomials in the coordinates,
as in the description of the Schwartz topology by the seminorms `sup_x |x ^ α| ‖∂ ^ β f x‖`.
-/

public section

namespace Module.Basis

variable {𝕜 E ι : Type*} [Fintype ι]

/-- A monomial in the coordinates of `x` in a finite basis `b` is at most the power of
`‖b.equivFunL‖ * ‖x‖` whose exponent is the degree of the monomial. -/
theorem norm_prod_repr_pow_le [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : Basis ι 𝕜 E) (x : E) (α : ι → ℕ) :
    ‖∏ i, b.repr x i ^ α i‖ ≤
      (‖(b.equivFunL : E →L[𝕜] ι → 𝕜)‖ * ‖x‖) ^ ∑ i, α i := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with i
  rw [norm_pow]
  gcongr
  rw [← b.equivFunL_apply]
  exact (norm_le_pi_norm (b.equivFunL x) i).trans
    ((b.equivFunL : E →L[𝕜] ι → 𝕜).le_opNorm x)

/-- The power `(1 + ‖x‖) ^ k` is at most a constant times the sum of `1` and the `k`-th powers of
the norms of the components `b.repr x i • b i` of `x` in a finite basis `b`. -/
theorem one_add_norm_pow_le [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : Basis ι 𝕜 E) (x : E) (k : ℕ) :
    (1 + ‖x‖) ^ k ≤ (Fintype.card ι + 1) ^ (k - 1) *
      (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k) := by
  obtain _ | k := k
  · simp
  have hx : ‖x‖ ≤ ∑ i, ‖b i‖ * ‖b.repr x i‖ := by
    nth_rw 1 [← b.sum_repr x]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [norm_smul, mul_comm]
  -- Jensen's inequality for the `card ι + 1` numbers `1` and `‖b i‖ * ‖b.repr x i‖`.
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
    (f := fun o : Option ι ↦ o.elim 1 fun i ↦ ‖b i‖ * ‖b.repr x i‖)
    (by rintro (_ | i) - <;> simp only [Option.elim] <;> positivity) k
  simp only [Fintype.sum_option, Option.elim, one_pow, Finset.card_univ, Fintype.card_option,
    Nat.cast_add, Nat.cast_one] at h
  exact (by gcongr : (1 + ‖x‖) ^ (k + 1) ≤ _).trans h

end Module.Basis
