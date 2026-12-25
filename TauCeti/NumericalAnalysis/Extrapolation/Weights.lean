/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Notation
import TauCeti.LinearAlgebra.Matrix.GeneralizedVandermonde

/-!
# Extrapolation weights

Let `T₁, …, T_k` be the results of a one-step method of order `p` over one interval of length `H`
with `n₁, …, n_k` equal steps. The error of `Tᵢ` expands in the powers `(H / nᵢ) ^ (p + q)`, and
extrapolation combines the results with weights `wᵢ` that sum to one and cancel the first `k - 1`
of these powers: `∑ᵢ wᵢ = 1` and `∑ᵢ wᵢ / nᵢ ^ (p + q) = 0` for `q < k - 1`.

For `p ≥ 1` and distinct step numbers these `k` equations have a unique solution, since the
functions `1, x ^ p, …, x ^ (p + k - 2)` form a Chebyshev system on the positive half-line. For
`p = 0` and `k ≥ 2` they contradict each other. For `k = 2` the weights are those of Richardson
extrapolation.

## Main statements

* `TauCeti.existsUnique_extrapolationWeights`: existence and uniqueness of the weights.

## References

* E. Hairer, S. P. Nørsett, G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, §II.9, (9.3)–(9.4), p. 224.
-/

public section

namespace TauCeti

/-- **Extrapolation weights.** For `p ≥ 1` and `k ≥ 1` distinct step numbers `nᵢ ≥ 1` there are
unique weights with `∑ᵢ wᵢ = 1` and `∑ᵢ wᵢ / nᵢ ^ (p + q) = 0` for `q < k - 1`. -/
theorem existsUnique_extrapolationWeights {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) {n : Fin k → ℕ+}
    (hn : Function.Injective n) :
    ∃! w : Fin k → ℝ, ∑ i, w i = 1 ∧ ∀ q < k - 1, ∑ i, w i / ((n i : ℕ) : ℝ) ^ (p + q) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- The equations prescribe the moments of `w` at the points `1 / nᵢ` for the exponents
  -- `0, p, …, p + m - 1`.
  have h := existsUnique_forall_sum_mul_pow_eq (x := fun i ↦ ((n i : ℕ) : ℝ)⁻¹)
    (a := Fin.cons 0 fun q : Fin m ↦ p + q) (fun i ↦ inv_pos.2 (Nat.cast_pos.2 (n i).pos))
    (fun i j hij ↦ hn (PNat.coe_injective (Nat.cast_injective (inv_injective hij))))
    (Fin.cons_injective_iff.2 ⟨fun ⟨q, hq⟩ ↦ (Nat.add_pos_left hp q).ne' hq,
      fun q r hqr ↦ Fin.ext (by simpa using hqr)⟩)
    (Fin.cons 1 fun _ ↦ 0)
  -- The moment of exponent `0` is `∑ᵢ wᵢ`, and that of exponent `p + q` is `∑ᵢ wᵢ / nᵢ ^ (p + q)`.
  simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, pow_zero, inv_one, mul_one,
    inv_pow, div_eq_mul_inv, Fin.forall_iff, Nat.add_sub_cancel] using h

end TauCeti
