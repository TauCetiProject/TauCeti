/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Vandermonde determinants with one node removed

Write `Δ(v) = ∏_{i < j} (vⱼ - vᵢ)` for the determinant of the Vandermonde matrix of
`v₀, …, vₙ`, and `v^(j)` for the nodes without `vⱼ`. Collecting the factors that contain `vⱼ` gives
`(-1)ʲ Δ(v) = ∏_{i ≠ j} (vᵢ - vⱼ) · Δ(v^(j))`. Over a field, the product is up to sign the inverse
of the nodal weight `wⱼ = ∏_{i ≠ j} (vⱼ - vᵢ)⁻¹` of Lagrange interpolation, so
`wⱼ Δ(v) = (-1)^(n + j) Δ(v^(j))`. Cofactor expansions of alternants produce the minors
`Δ(v^(j))`, and this identity turns them into interpolation weights.

## Main results

* `Matrix.neg_one_pow_mul_det_vandermonde`: the factorization over a commutative ring.
* `Matrix.nodalWeight_mul_det_vandermonde`: the form with the nodal weight, over a field.
-/

public section

open Finset

namespace Matrix

/-- The Vandermonde determinant of `v₀, …, vₙ`, with the factors containing the node `vⱼ` collected:
`(-1)ʲ Δ(v) = ∏_{i ≠ j} (vᵢ - vⱼ) · Δ(v^(j))`, where `v^(j)` lists the other nodes in order. -/
theorem neg_one_pow_mul_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (v : Fin (n + 1) → R)
    (j : Fin (n + 1)) :
    (-1) ^ (j : ℕ) * (vandermonde v).det =
      (∏ i, (v (j.succAbove i) - v j)) * (vandermonde (v ∘ j.succAbove)).det := by
  -- Move the node `vⱼ` to the front; for the first node the identity is a regrouping of factors.
  have h := TauCeti.det_vandermonde_comp_perm v j.cycleRange.symm
  have hs : ((Equiv.Perm.sign j.cycleRange.symm : ℤ) : R) = (-1) ^ (j : ℕ) := by
    simp [Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  have h₀ (w : Fin (n + 1) → R) : (vandermonde w).det =
      (∏ i : Fin n, (w i.succ - w 0)) * (vandermonde (w ∘ Fin.succ)).det := by
    simp only [det_vandermonde, Fin.prod_univ_succ (n := n), Fin.prod_Ioi_zero, Fin.prod_Ioi_succ,
      Function.comp_apply]
  rw [hs] at h
  rw [← h, h₀]
  simp [Function.comp_def]

/-- The nodal weight `wⱼ = ∏_{i ≠ j} (vⱼ - vᵢ)⁻¹` of a node `vⱼ` different from the other nodes is,
up to sign, a quotient of Vandermonde determinants: `wⱼ Δ(v) = (-1)^(n + j) Δ(v^(j))`, where `v^(j)`
lists the nodes other than `vⱼ` in order. -/
theorem nodalWeight_mul_det_vandermonde {F : Type*} [Field F] {n : ℕ} {v : Fin (n + 1) → F}
    {j : Fin (n + 1)} (hv : ∀ i ≠ j, v i ≠ v j) :
    Lagrange.nodalWeight univ v j * (vandermonde v).det =
      (-1) ^ (n + j : ℕ) * (vandermonde (v ∘ j.succAbove)).det := by
  have hw : Lagrange.nodalWeight univ v j * ∏ i, (v (j.succAbove i) - v j) = (-1) ^ n := by
    have h : Lagrange.nodalWeight univ v j = ∏ i, (v j - v (j.succAbove i))⁻¹ := by
      simp only [Lagrange.nodalWeight, ← filter_ne' univ, prod_filter]
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.succAbove_ne]
    have hi (i : Fin n) : (v j - v (j.succAbove i))⁻¹ * (v (j.succAbove i) - v j) = -1 := by
      rw [← neg_sub (v j), mul_neg, inv_mul_cancel₀ (sub_ne_zero.2 (hv _ (j.succAbove_ne i)).symm)]
    rw [h, ← prod_mul_distrib]
    simp [hi]
  have hj : ((-1 : F) ^ (j : ℕ)) * (-1) ^ (j : ℕ) = 1 := by simp [← mul_pow]
  rw [pow_add, ← hw]
  linear_combination Lagrange.nodalWeight univ v j * (-1) ^ (j : ℕ) *
    neg_one_pow_mul_det_vandermonde v j - Lagrange.nodalWeight univ v j * (vandermonde v).det * hj

end Matrix
