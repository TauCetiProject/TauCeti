/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Vandermonde determinants with the top power replaced

Let `a₀, …, aₙ` be distinct elements of a field and `f₀, …, fₙ` arbitrary values. Replacing the
last column `(aᵢ ^ n)ᵢ` of the Vandermonde matrix of `a` by `(fᵢ)ᵢ` multiplies its determinant by
the divided difference

`f[a₀, …, aₙ] = ∑ᵢ fᵢ / ∏_{j ≠ i} (aᵢ - aⱼ)`,

the coefficient of `X ^ n` in the polynomial of degree at most `n` that interpolates the values
`fᵢ` at the nodes `aᵢ` (Mathlib's `Lagrange.coeff_eq_sum`; this is the Newton coefficient of
`TauCeti.LinearAlgebra.Lagrange.Newton`). For `fᵢ = aᵢ ^ n` the divided difference is `1`, and
for `fᵢ = aᵢ ^ k` with `k < n` it is `0`.

Such determinants appear when a Vandermonde-type determinant has all but one of its columns given
by powers, for instance in the rank-one case of the Harish-Chandra–Itzykson–Zuber integral.

## Main results

* `Matrix.det_updateCol_vandermonde_last`: the determinant of the Vandermonde matrix with its last
  column replaced is the Vandermonde determinant times the divided difference.
-/

public section

open Finset Polynomial

namespace Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Vandermonde determinant with the top power replaced.** For distinct nodes `a₀, …, aₙ`,
replacing the last column `(aᵢ ^ n)ᵢ` of the Vandermonde matrix by `(fᵢ)ᵢ` gives the Vandermonde
determinant times the divided difference `∑ᵢ fᵢ / ∏_{j ≠ i} (aᵢ - aⱼ)`. -/
theorem det_updateCol_vandermonde_last {a : Fin (n + 1) → K} (ha : Function.Injective a)
    (f : Fin (n + 1) → K) :
    ((vandermonde a).updateCol (Fin.last n) f).det =
      (vandermonde a).det * ∑ i, f i / ∏ j ∈ univ.erase i, (a i - a j) := by
  classical
  -- `f` is the Vandermonde matrix applied to the coefficients of its interpolating polynomial.
  set P := Lagrange.interpolate univ a f
  have hP : P.degree < #(univ : Finset (Fin (n + 1))) := Lagrange.degree_interpolate_lt _ ha.injOn
  have heval (i : Fin (n + 1)) : P.eval (a i) = f i :=
    Lagrange.eval_interpolate_at_node f ha.injOn (mem_univ i)
  have hf : vandermonde a *ᵥ (fun k ↦ P.coeff k) = f := by
    funext i
    have hdeg : P.natDegree < n + 1 := by
      rw [card_univ, Fintype.card_fin] at hP
      rcases eq_or_ne P 0 with h | h
      · simp [h]
      · exact (natDegree_lt_iff_degree_lt h).2 hP
    rw [← heval, eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    simp [mulVec, dotProduct, vandermonde_apply, mul_comm]
  have hcramer (c : Fin (n + 1) → K) :
      cramer (vandermonde a) (vandermonde a *ᵥ c) = (vandermonde a).det • c := by
    simp [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec]
  have hcoeff := Lagrange.coeff_eq_sum ha.injOn hP
  rw [card_univ, Fintype.card_fin, add_tsub_cancel_right] at hcoeff
  simp only [heval] at hcoeff
  -- By Cramer's rule only the coefficient of `X ^ n` survives.
  calc ((vandermonde a).updateCol (Fin.last n) f).det
      = cramer (vandermonde a) f (Fin.last n) := (cramer_apply _ _ _).symm
    _ = (vandermonde a).det * P.coeff n := by
        simpa [hf] using congrFun (hcramer fun k ↦ P.coeff k) (Fin.last n)
    _ = _ := by rw [hcoeff]

end Matrix
