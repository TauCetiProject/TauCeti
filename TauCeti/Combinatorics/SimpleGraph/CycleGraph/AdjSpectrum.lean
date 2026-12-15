/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# The adjacency spectrum of the cycle

The adjacency matrix of the cycle `Cₙ = cycleGraph n`, `n ≥ 3`, has the eigenvalues
`2 cos (2π j / n)`, `j = 0, …, n - 1`, counted with multiplicity
(Brouwer–Haemers, *Spectra of Graphs*, §1.4.3).

Indexed by `ZMod n` through `ZMod.finEquiv`, the adjacency matrix of `Cₙ` is the circulant
matrix whose first column is `e₁ + e₋₁`. The discrete Fourier transform diagonalises every
circulant (`TauCeti.charpoly_circulant`), and the Fourier coefficient of `e₁ + e₋₁` at `k` is
`ζ⁻ᵏ + ζᵏ = 2 cos (2π k / n)` for `ζ = e^{2πi/n}`. So the complex characteristic polynomial of
`A(Cₙ)` is `∏ₖ (X - 2 cos (2π k / n))`; as it has real coefficients, so is the real one, and
the adjacency spectrum is its multiset of roots. The values at `j` and `n - j` coincide, so most
eigenvalues are double; the multiset records this.

## Main results

* `SimpleGraph.reindex_adjMatrix_cycleGraph`: indexed by `ZMod n`, `A(Cₙ)` is the circulant
  matrix with first column `e₁ + e₋₁`.
* `SimpleGraph.charpoly_adjMatrix_cycleGraph`: `χ_{A(Cₙ)} = ∏_{j < n} (X - 2 cos (2π j / n))`.
* `SimpleGraph.adjSpectrum_cycleGraph`: `A(Cₙ)` has spectrum `{2 cos (2π j / n) | j < n}`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.3,
  pp. 8–9.
-/

public section

open Finset Matrix Polynomial Real

namespace SimpleGraph

variable {n : ℕ}

/-- Indexed by `ZMod n` through `ZMod.finEquiv`, the adjacency matrix of the cycle `Cₙ`,
`n ≥ 3`, is the circulant matrix whose first column is `e₁ + e₋₁`: the vertices `i` and `j` are
adjacent exactly when `i - j = ±1`. -/
theorem reindex_adjMatrix_cycleGraph (R : Type*) [AddMonoidWithOne R] [NeZero n] (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix R).reindex (ZMod.finEquiv n).toEquiv (ZMod.finEquiv n).toEquiv =
      circulant (Pi.single 1 1 + Pi.single (-1) 1) := by
  have : Fact (2 < n) := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set e := ZMod.finEquiv (m + 2)
  have hadj (a b : Fin (m + 2)) :
      (cycleGraph (m + 2)).Adj a b ↔ e a - e b = 1 ∨ e a - e b = -1 := by
    rw [cycleGraph_adj, ← map_sub, ← map_one e, ← map_neg, e.injective.eq_iff,
      e.injective.eq_iff, ← neg_sub a, neg_eq_iff_eq_neg]
  have hne : (1 : ZMod (m + 2)) ≠ -1 := ZMod.neg_one_ne_one.symm
  ext i j
  simp only [reindex_apply, submatrix_apply, adjMatrix_apply, hadj, RingEquiv.toEquiv_eq_coe,
    circulant_apply, Pi.add_apply, Pi.single_apply]
  by_cases ha : i - j = 1
  · simp [ha, hne]
  · by_cases hb : i - j = -1 <;> simp [ha, hb, hne.symm]

/-- **The characteristic polynomial of the cycle.** For `n ≥ 3`, the adjacency matrix of the
cycle `Cₙ` has characteristic polynomial `∏_{j < n} (X - 2 cos (2π j / n))`. -/
theorem charpoly_adjMatrix_cycleGraph (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ j ∈ range n, (X - C (2 * cos (2 * π * j / n))) := by
  have : NeZero n := ⟨by omega⟩
  -- The Fourier coefficients of `e₁ + e₋₁` are the claimed eigenvalues.
  have hdft (k : ZMod n) : ZMod.dft (Pi.single 1 1 + Pi.single (-1) 1 : ZMod n → ℂ) k =
      ((2 * cos (2 * π * k.val / n) : ℝ) : ℂ) := by
    rw [ZMod.dft_apply]
    simp only [Pi.add_apply, smul_add, sum_add_distrib, Pi.single_apply, smul_ite, smul_zero,
      sum_ite_eq', mem_univ, ite_true]
    simp only [smul_eq_mul, mul_one, one_mul, neg_mul, neg_neg, AddChar.map_neg_eq_inv,
      ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    push_cast
    rw [Complex.two_cos, ← Complex.exp_neg, add_comm]
    congr 2 <;> ring
  -- The complex characteristic polynomial, from the diagonalisation of the circulant.
  have hC : ((cycleGraph n).adjMatrix ℂ).charpoly =
      ∏ k : ZMod n, (X - C (((2 * cos (2 * π * k.val / n) : ℝ) : ℂ))) := by
    rw [← charpoly_reindex (ZMod.finEquiv n).toEquiv, reindex_adjMatrix_cycleGraph ℂ hn,
      TauCeti.charpoly_circulant]
    simp_rw [hdft]
  apply Polynomial.map_injective (algebraMap ℝ ℂ) RCLike.ofReal_injective
  rw [← charpoly_map, adjMatrix_map, hC, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap]
  exact prod_nbij' ZMod.val (fun j ↦ (j : ZMod n)) (fun k _ ↦ mem_range.2 (ZMod.val_lt k))
    (fun _ _ ↦ mem_univ _) (fun k _ ↦ ZMod.natCast_zmod_val k)
    (fun j hj ↦ ZMod.val_cast_of_lt (mem_range.1 hj)) (fun _ _ ↦ rfl)

/-- **The spectrum of the cycle.** For `n ≥ 3`, the adjacency spectrum of the cycle `Cₙ` is
`{2 cos (2π j / n) | j < n}`, with multiplicity. -/
theorem adjSpectrum_cycleGraph (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectrum =
      (Multiset.range n).map fun j : ℕ ↦ 2 * cos (2 * π * j / n) := by
  rw [adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_cycleGraph hn, prod_eq_multiset_prod]
  simpa [Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C ((Multiset.range n).map fun j : ℕ ↦ 2 * cos (2 * π * j / n))

end SimpleGraph
