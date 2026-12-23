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
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.Topology.Instances.Matrix

/-!
# Norms of characteristic roots

Over a normed field, the norm of the determinant of a square matrix is the product of the norms of
its characteristic roots in any algebraically closed normed extension, counted with algebraic
multiplicity. For a real matrix, `|det A|` is the product of the moduli of its complex
characteristic roots.

The characteristic roots of the matrices in a compact set are bounded: the coefficients of the
characteristic polynomial are continuous, so they are bounded on the set, and Cauchy's bound
`Polynomial.IsRoot.norm_lt_add_one` bounds the roots of a monic polynomial by its coefficients.

## Main declarations

* `Matrix.norm_det_eq_prod_map_norm_aroots_charpoly`: `‖det A‖ = ∏ ‖λ‖` over the characteristic
  roots `λ` of `A` in an algebraically closed normed extension.
* `Matrix.logMahlerMeasure_charpoly_map_eq_sum_aroots`: the logarithmic Mahler measure of the
  characteristic polynomial over `ℂ` is `∑ log⁺ ‖λ‖` over the complex characteristic roots.
* `IsCompact.exists_forall_norm_le_of_isRoot_charpoly`: the characteristic roots of the matrices
  of a compact set are bounded.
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
