/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Lower bounds for `‖det (Z - 1)‖` from a polynomial killing `Z`

Let `K` be an algebraically closed normed field and `Z` an `n × n` matrix over `K` killed by
`∏_{y ∈ μ} (X - y)` for a multiset `μ`. Every characteristic root of `Z` is then in `μ`, so if each
`y ∈ μ` is at distance at least `c ≥ 0` from `1`, the determinant of `Z - 1`, the product of the
`λ - 1` over the characteristic roots `λ`, has norm at least `c ^ n`
(`Matrix.pow_card_le_norm_det_sub_one`).

## Main results

* `Matrix.mem_of_mem_roots_charpoly_of_aeval_eq_zero`: the characteristic roots of a matrix killed
  by `∏_{y ∈ μ} (X - y)` lie in `μ`.
* `Matrix.pow_card_le_norm_det_sub_one`: the lower bound `c ^ n ≤ ‖det (Z - 1)‖`.

## Provenance

Adapted from `New.Selmer.ellVal_det_sub_one_le_card_mul` in
`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here with norms for any algebraically closed normed field
and any lower bound `c` on the distances from `1`.
-/

public section

open Polynomial

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a field, the characteristic roots of a matrix `Z` killed by `∏_{y ∈ μ} (X - y)` lie
in `μ`. -/
theorem mem_of_mem_roots_charpoly_of_aeval_eq_zero {K : Type*} [Field K]
    {Z : Matrix n n K} {μ : Multiset K} (h_kill : aeval Z (μ.map fun y ↦ X - C y).prod = 0)
    {x : K} (hx : x ∈ Z.charpoly.roots) : x ∈ μ := by
  have : Nonempty n := by
    by_contra h
    simp [not_nonempty_iff.1 h, charpoly_isEmpty] at hx
  have h_mem : eval x (μ.map fun y ↦ X - C y).prod ∈ spectrum K (0 : Matrix n n K) :=
    h_kill ▸ spectrum.subset_polynomial_aeval Z _
      ⟨x, mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hx), rfl⟩
  simpa [spectrum.zero_eq, eval_multiset_prod, Multiset.prod_eq_zero_iff, sub_eq_zero] using h_mem

/-- Over an algebraically closed normed field, let `Z` be a matrix killed by `∏_{y ∈ μ} (X - y)`.
If every `y ∈ μ` is at distance at least `c ≥ 0` from `1`, then `c ^ n ≤ ‖det (Z - 1)‖`, `n` the
size of `Z`. -/
theorem pow_card_le_norm_det_sub_one {K : Type*} [NormedField K] [IsAlgClosed K]
    {Z : Matrix n n K} {μ : Multiset K} (h_kill : aeval Z (μ.map fun y ↦ X - C y).prod = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ y ∈ μ, c ≤ ‖y - 1‖) :
    c ^ Fintype.card n ≤ ‖(Z - 1).det‖ := by
  have key (s : Multiset K) (hs : ∀ x ∈ s, c ≤ ‖x - 1‖) :
      c ^ Multiset.card s ≤ ‖(s.map fun x ↦ x - 1).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons, norm_mul,
        mul_comm ‖a - 1‖]
      exact mul_le_mul (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
        (hs a (Multiset.mem_cons_self a s)) hc0 (norm_nonneg _)
  have h_det := det_aeval_eq_prod_roots_charpoly Z (X - 1)
  simp only [map_sub, aeval_X, map_one, eval_sub, eval_X, eval_one] at h_det
  rw [h_det, ← card_roots_charpoly_of_isAlgClosed Z]
  exact key _ fun x hx ↦ hc x (mem_of_mem_roots_charpoly_of_aeval_eq_zero h_kill hx)

end Matrix
