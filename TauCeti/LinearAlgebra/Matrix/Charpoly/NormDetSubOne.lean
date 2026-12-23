/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp

/-!
# Lower bounds for `‖det (Z - 1)‖` from a polynomial killing `Z`

Let `K` be a normed field and `Z` an `n × n` matrix over `K` killed by `∏_{y ∈ μ} (X - y)` for a
multiset `μ`. The characteristic polynomial of `Z` then divides a power of this product, so it
splits, and its roots lie in `μ` (`Matrix.mem_of_mem_roots_charpoly_of_aeval_eq_zero`). So if each
`y ∈ μ` is at distance at least `c ≥ 0` from `1`, the determinant of `Z - 1`, the product of the
`λ - 1` over the characteristic roots `λ`, has norm at least `c ^ n`
(`Matrix.pow_card_le_norm_det_sub_one`).

## Main results

* `Matrix.pow_card_le_norm_det_sub_one`: the lower bound `c ^ n ≤ ‖det (Z - 1)‖`.

## Provenance

Adapted from `New.Selmer.ellVal_det_sub_one_le_card_mul` in
`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here with norms for any normed field and any lower bound
`c` on the distances from `1`.
-/

public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a normed field, let `Z` be a matrix killed by `∏_{y ∈ μ} (X - y)`. If every `y ∈ μ` is at
distance at least `c ≥ 0` from `1`, then `c ^ n ≤ ‖det (Z - 1)‖`, `n` the size of `Z`. -/
theorem pow_card_le_norm_det_sub_one {K : Type*} [NormedField K]
    {Z : Matrix n n K} {μ : Multiset K} (h_kill : aeval Z (μ.map fun y ↦ X - C y).prod = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y ∈ μ, c ≤ ‖y - 1‖) :
    c ^ Fintype.card n ≤ ‖(Z - 1).det‖ := by
  -- The characteristic polynomial of `Z` divides `(∏ (X - y)) ^ n`, so it splits.
  have hq : (μ.map fun y ↦ X - C y).prod.Splits := Splits.multisetProd fun f hf ↦ by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C y
  have hq0 : (μ.map fun y ↦ X - C y).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y).ne_zero
  have hsplit : Z.charpoly.Splits := by
    have h := Z.charpoly_dvd_charpoly_aeval_comp (μ.map fun y ↦ X - C y).prod
    rw [h_kill, charpoly_zero (R := K), pow_comp, X_comp] at h
    exact (hq.pow _).of_dvd (pow_ne_zero _ hq0) h
  have h_det := det_aeval_eq_prod_roots_charpoly_of_splits hsplit (X - 1)
  simp only [map_sub, aeval_X, map_one, eval_sub, eval_X, eval_one] at h_det
  rw [h_det, ← Z.charpoly_natDegree_eq_dim, hsplit.natDegree_eq_card_roots]
  set s := Z.charpoly.roots.map fun x ↦ x - 1
  calc c ^ Multiset.card Z.charpoly.roots = (s.map fun _ ↦ c).prod := by simp [s]
    _ ≤ (s.map norm).prod := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hc0) fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hc y (mem_of_mem_roots_charpoly_of_aeval_eq_zero h_kill hy)
    _ = ‖s.prod‖ := (map_multiset_prod (normHom (α := K)) s).symm

end Matrix
