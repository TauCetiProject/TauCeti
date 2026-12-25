/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.LinearAlgebra.Charpoly.Aeval.Basic
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Topology.Instances.Matrix

/-!
# Norms of characteristic roots

Over a normed field, the norm of the determinant of a square matrix is the product of the norms of
its characteristic roots in any algebraically closed normed extension, counted with algebraic
multiplicity. For a real matrix, `|det A|` is the product of the moduli of its complex
characteristic roots.

If a matrix `Z` of size `n` is killed by `∏_{y ∈ μ} (X - y)` for a multiset `μ`, its characteristic
polynomial divides a power of this product, so it splits, and its roots lie in `μ`. So if each
`y ∈ μ` is at distance at least `c ≥ 0` from `1`, the determinant of `Z - 1`, the product of the
`λ - 1` over the characteristic roots `λ`, has norm at least `c ^ n`.

The characteristic roots of the matrices in a compact set are bounded: the coefficients of the
characteristic polynomial are continuous, so they are bounded on the set, and Cauchy's bound
`Polynomial.IsRoot.norm_lt_add_one` bounds the roots of a monic polynomial by its coefficients.

## Main declarations

* `Matrix.norm_det_eq_prod_map_norm_aroots_charpoly`: `‖det A‖ = ∏ ‖λ‖` over the characteristic
  roots `λ` of `A` in an algebraically closed normed extension.
* `Matrix.logMahlerMeasure_charpoly_map_eq_sum_aroots`: the logarithmic Mahler measure of the
  characteristic polynomial over `ℂ` is `∑ log⁺ ‖λ‖` over the complex characteristic roots.
* `Matrix.pow_card_le_norm_det_sub_one`: the lower bound `c ^ n ≤ ‖det (Z - 1)‖` for a matrix `Z`
  killed by `∏_{y ∈ μ} (X - y)`, where `0 ≤ c ≤ ‖y - 1‖` for `y ∈ μ`.
* `IsCompact.exists_forall_norm_le_of_isRoot_charpoly`: the characteristic roots of the matrices
  of a compact set are bounded.

## Provenance

`Matrix.pow_card_le_norm_det_sub_one` is adapted from `New.Selmer.ellVal_det_sub_one_le_card_mul` in
`src/New/Congruences/GaloisRepresentations/RowsAndColumnsFromLabels.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), stated here with norms for any normed field and any lower bound
`c` on the distances from `1`.
-/

public section

open Polynomial

namespace Matrix

/-- The norm of the determinant of a square matrix over a normed field `K` is the product of the
norms of its characteristic roots in an algebraically closed normed `K`-algebra `Ω`, counted with
algebraic multiplicity. For a real matrix and `Ω = ℂ`, `|det A|` is the product of the moduli of
its complex characteristic roots. -/
theorem norm_det_eq_prod_map_norm_aroots_charpoly {n K Ω : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] [NormedField Ω] [NormedAlgebra K Ω] [IsAlgClosed Ω] (A : Matrix n n K) :
    ‖A.det‖ = ((A.charpoly.aroots Ω).map (‖·‖)).prod := by
  rw [← norm_algebraMap' Ω, RingHom.map_det, RingHom.mapMatrix_apply,
    det_eq_prod_roots_charpoly, roots_charpoly_map_eq_aroots, Multiset.norm_prod]

/-- The logarithmic Mahler measure of the characteristic polynomial after mapping the entries
of `A` to `ℂ` is the sum of `log⁺ ‖λ‖` over its complex roots, counted with multiplicity. -/
theorem logMahlerMeasure_charpoly_map_eq_sum_aroots {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Algebra R ℂ] (A : Matrix n n R) :
    (A.map (algebraMap R ℂ)).charpoly.logMahlerMeasure =
      ((A.charpoly.aroots ℂ).map fun z ↦ Real.posLog ‖z‖).sum := by
  simp [logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, (charpoly_monic _).leadingCoeff,
    roots_charpoly_map_eq_aroots]

/-- Over a normed field, let `Z` be a matrix killed by `∏_{y ∈ μ} (X - y)`. If every `y ∈ μ` is at
distance at least `c ≥ 0` from `1`, then `c ^ n ≤ ‖det (Z - 1)‖`, `n` the size of `Z`. -/
theorem pow_card_le_norm_det_sub_one {n K : Type*} [Fintype n] [DecidableEq n]
    [NormedField K] {Z : Matrix n n K} {μ : Multiset K}
    (h_kill : aeval Z (μ.map fun y ↦ X - C y).prod = 0) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ y ∈ μ, c ≤ ‖y - 1‖) :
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

/-- Over a normed field, the roots of the characteristic polynomials of the matrices in a compact
set `Ω` are bounded: there is `C` with `‖a‖ ≤ C` for every root `a` of `A.charpoly`, `A ∈ Ω`. -/
theorem IsCompact.exists_forall_norm_le_of_isRoot_charpoly {n K : Type*} [Fintype n]
    [DecidableEq n] [NormedField K] {Ω : Set (Matrix n n K)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ A ∈ Ω, ∀ a : K, A.charpoly.IsRoot a → ‖a‖ ≤ C := by
  obtain ⟨B, hB⟩ := hΩ.bddAbove_image (f := fun A : Matrix n n K ↦
    ∑ k ∈ Finset.range (Fintype.card n), ‖A.charpoly.coeff k‖)
    (continuous_finsetSum _ fun k _ ↦ (Matrix.continuous_charpoly_coeff k).norm).continuousOn
  refine ⟨B + 1, fun A hA a ha ↦ (ha.norm_lt_add_one (Matrix.charpoly_monic A) fun i hi ↦ ?_).le⟩
  rw [Matrix.charpoly_natDegree_eq_dim] at hi
  exact (Finset.single_le_sum (f := fun k ↦ ‖A.charpoly.coeff k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.2 hi)).trans (hB (Set.mem_image_of_mem _ hA))
