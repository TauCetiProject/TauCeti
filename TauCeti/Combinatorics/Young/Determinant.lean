/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.LinearAlgebra.Matrix.Determinant.OffsetSign

/-!
# Signs in Jacobi–Trudi determinants

For a Young diagram `μ` with at most `a` rows, inserting the sign
`(-1)^(μ.rowLen i - i + j)` into the entries of its Jacobi–Trudi matrix multiplies the
determinant by `(-1)^|μ|`. The coefficient family may take values in any commutative ring
and must vanish at negative indices. This identifies signed complementary-coefficient
determinants with the unsigned determinants used for Schur decorations.
-/

public section

namespace TauCeti

/-- In the Jacobi–Trudi shape of a Young diagram `μ` with at most `a` rows, entries indexed
by `μ.rowLen i - i + j`, inserting the sign `(-1)^(μ.rowLen i - i + j)` multiplies the
determinant by `(-1)^|μ|`. -/
theorem det_neg_one_pow_toNat_mul_rowLen {R : Type*} [CommRing R]
    (x : ℤ → R) (hx : ∀ r < 0, x r = 0) (μ : YoungDiagram) {a : ℕ} (hμ : μ.colLen 0 ≤ a) :
    (Matrix.of fun i j : Fin a ↦ (-1 : R) ^ ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ)).toNat *
        x ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det =
      (-1 : R) ^ μ.card *
        (Matrix.of fun i j : Fin a ↦ x ((μ.rowLen i : ℤ) - (i : ℤ) + (j : ℤ))).det := by
  refine (det_neg_one_pow_toNat_mul x hx (fun i : Fin a ↦ (μ.rowLen i : ℤ) - (i : ℤ))
    (fun j : Fin a ↦ (j : ℤ))).trans (congrArg (· * _) ?_)
  rw [← Finset.prod_mul_distrib, μ.card_eq_sum_range_rowLen hμ, ← Fin.sum_univ_eq_sum_range,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmod : (((μ.rowLen i : ℤ) - (i : ℤ)).natAbs + ((i : ℕ) : ℤ).natAbs) % 2 =
      μ.rowLen i % 2 := by omega
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]


end TauCeti
