/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Data.ZMod.FinEquiv

/-!
# The adjacency spectrum of the cycle

For `n ≥ 3`, the adjacency matrix of the cycle `Cₙ = cycleGraph n` has the `n` eigenvalues
`2 cos (2π j / n)`, `j = 0, …, n - 1`, counted with multiplicity: the values at `j` and `n - j`
coincide, so every eigenvalue other than `2` (and `-2` for even `n`) is double
(Brouwer–Haemers, *Spectra of Graphs*, §1.4.3, p. 9).

Read through `ZMod.finEquiv : Fin n ≃+* ZMod n`, the adjacency matrix of `Cₙ` is the circulant
matrix whose first column is the indicator of `{1, -1}`: the neighbours of `x` are `x + 1` and
`x - 1`. The discrete Fourier matrix diagonalises every circulant matrix, with diagonal the
discrete Fourier transform of the first column (`TauCeti.charpoly_circulant`,
`TauCeti.circulant_mulVec_stdAddChar_mul`). Here that transform takes the value
`ζ^{-j} + ζ^{j} = 2 cos (2π j / n)` at `j`, where `ζ = exp (2π i / n)`. Hence the characters
`x ↦ exp (2π i j x / n)` are eigenvectors with these eigenvalues, the characteristic polynomial
of the adjacency matrix is `∏_{j < n} (X - 2 cos (2π j / n))`, and the adjacency spectrum is the
multiset of its roots.

The bound `n ≥ 3` is needed: `cycleGraph 2` is `K₂`, with spectrum `1, -1`, while the formula
gives `2, -2`; and `cycleGraph 1` is a single vertex with spectrum `0`, while the formula gives
`2`.

## Main results

* `SimpleGraph.adjMatrix_cycleGraph_eq_submatrix_circulant`: through `ZMod.finEquiv`, the
  adjacency matrix of `Cₙ` is the circulant matrix with first column
  `Pi.single 1 1 + Pi.single (-1) 1`.
* `ZMod.dft_single_one_add_single_neg_one`: the discrete Fourier transform of that first column
  is `2 cos (2π j / n)` at `j`.
* `SimpleGraph.adjMatrix_cycleGraph_mulVec_exp`: the characters `x ↦ exp (2π i j x / n)` are
  eigenvectors of the adjacency matrix of `Cₙ` with eigenvalue `2 cos (2π j / n)`.
* `SimpleGraph.charpoly_adjMatrix_cycleGraph`: the characteristic polynomial of the adjacency
  matrix of `Cₙ` is `∏_{j < n} (X - 2 cos (2π j / n))`.
* `SimpleGraph.adjSpectrum_cycleGraph`: the adjacency spectrum of `Cₙ` is the multiset of the
  values `2 cos (2π j / n)`, `j = 0, …, n - 1`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.3,
  pp. 8–9.
* The discrete Fourier spectrum of circulant graphs on `ZMod n` is also formalized, with its own
  definitions, in Google DeepMind's `formal-papers`,
  `PaperLib/Combinatorics/SpectralGraph/CirculantSpectrum.lean`
  (`SimpleGraph.adjMatrix_circulantGraph_mulVec_stdAddChar`); this file uses the circulant
  matrices of Mathlib and `TauCeti.Analysis.Fourier.ZMod.Matrix` instead.
-/

public section

open Finset Matrix Polynomial Real

/-- **The Fourier transform of the first column of the cycle.** The discrete Fourier transform
of `Pi.single 1 1 + Pi.single (-1) 1 : ZMod n → ℂ`, the indicator of `{1, -1}` when `n ≥ 3`,
takes the value `ζ^{-j} + ζ^{j} = 2 cos (2π j / n)` at `j`, where `ζ = exp (2π i / n)`. -/
theorem ZMod.dft_single_one_add_single_neg_one {n : ℕ} [NeZero n] (j : ℕ) :
    ZMod.dft (Pi.single 1 1 + Pi.single (-1) 1 : ZMod n → ℂ) (j : ZMod n) =
      ((2 * cos (2 * π * j / n) : ℝ) : ℂ) := by
  rw [map_add, Pi.add_apply]
  simp only [ZMod.dft_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_mul, neg_mul, neg_neg]
  rw [← Int.cast_natCast (R := ZMod n), ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  push_cast
  -- `2 cos θ = exp (θ i) + exp (-θ i)`
  rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero, add_comm]
  ring_nf

namespace SimpleGraph

variable {n : ℕ}

/-- **The adjacency matrix of the cycle is circulant.** For `n ≥ 3`, read through
`ZMod.finEquiv : Fin n ≃+* ZMod n`, the adjacency matrix of `cycleGraph n` is the circulant
matrix whose first column is the indicator `Pi.single 1 1 + Pi.single (-1) 1` of `{1, -1}`. -/
theorem adjMatrix_cycleGraph_eq_submatrix_circulant {R : Type*} [AddZeroClass R] [One R] [NeZero n]
    (hn : 3 ≤ n) :
    (cycleGraph n).adjMatrix R =
      (circulant (Pi.single 1 1 + Pi.single (-1) 1 : ZMod n → R)).submatrix
        (ZMod.finEquiv n) (ZMod.finEquiv n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  ext u v
  rw [adjMatrix_apply, submatrix_apply, circulant_apply, Pi.add_apply, ← map_sub]
  simp only [cycleGraph_adj (n := m + 1)]
  set e := ZMod.finEquiv (m + 3)
  have : Fact (2 < m + 3) := ⟨by omega⟩
  have h1 : (1 : ZMod (m + 3)) ≠ -1 := ZMod.neg_one_ne_one.symm
  have he1 : e (u - v) = 1 ↔ u - v = 1 := by rw [← map_one e, e.injective.eq_iff]
  have he2 : e (u - v) = -1 ↔ v - u = 1 := by
    rw [← map_one e, ← map_neg, e.injective.eq_iff, ← neg_sub, neg_inj]
  simp only [Pi.single_apply, he1, he2]
  split_ifs <;> simp_all

/-- **The eigenvectors of the cycle.** For `n ≥ 3` and every `j`, the character
`x ↦ exp (2π i j x / n)` of `Fin n` satisfies `A(Cₙ) v = 2 cos (2π j / n) v`. Its value at `0`
is `1`, so it is an eigenvector with eigenvalue `2 cos (2π j / n)`. -/
theorem adjMatrix_cycleGraph_mulVec_exp (hn : 3 ≤ n) (j : ℕ) :
    (cycleGraph n).adjMatrix ℂ *ᵥ (fun x : Fin n ↦ Complex.exp (2 * π * Complex.I * j * x / n)) =
      ((2 * cos (2 * π * j / n) : ℝ) : ℂ) •
        fun x : Fin n ↦ Complex.exp (2 * π * Complex.I * j * x / n) := by
  have : NeZero n := ⟨by omega⟩
  -- the vector is the character `y ↦ ζ^{y j}` of `ZMod n`, read through `ZMod.finEquiv`
  have hvec : (fun x : Fin n ↦ Complex.exp (2 * π * Complex.I * j * x / n)) =
      (fun y : ZMod n ↦ ZMod.stdAddChar (y * (j : ZMod n))) ∘ ZMod.finEquiv n := by
    funext x
    rw [Function.comp_apply, ZMod.finEquiv_apply, ← Nat.cast_mul,
      ← Int.cast_natCast (R := ZMod n), ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  rw [adjMatrix_cycleGraph_eq_submatrix_circulant hn, hvec, ← RingEquiv.coe_toEquiv,
    submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    TauCeti.circulant_mulVec_stdAddChar_mul, ZMod.dft_single_one_add_single_neg_one,
    Pi.smul_comp]

/-- **The characteristic polynomial of the cycle.** For `n ≥ 3`, the characteristic polynomial
of the adjacency matrix of `Cₙ` is `∏_{j < n} (X - 2 cos (2π j / n))`. -/
theorem charpoly_adjMatrix_cycleGraph (hn : 3 ≤ n) :
    ((cycleGraph n).adjMatrix ℝ).charpoly =
      ∏ j ∈ range n, (X - C (2 * cos (2 * π * j / n))) := by
  have : NeZero n := ⟨by omega⟩
  -- compare the images in `ℂ[X]`, where the circulant structure applies
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  have hsub (M : Matrix (ZMod n) (ZMod n) ℂ) :
      (M.submatrix (ZMod.finEquiv n) (ZMod.finEquiv n)).charpoly = M.charpoly :=
    charpoly_reindex (ZMod.finEquiv n).toEquiv.symm M
  rw [← charpoly_map, adjMatrix_map, adjMatrix_cycleGraph_eq_submatrix_circulant hn, hsub,
    TauCeti.charpoly_circulant, Polynomial.map_prod, ← ZMod.prod_val_eq_prod_range]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap,
    ← ZMod.dft_single_one_add_single_neg_one, ZMod.natCast_zmod_val]

/-- **The adjacency spectrum of the cycle** (Brouwer–Haemers, §1.4.3): for `n ≥ 3`, `Cₙ` has
the adjacency eigenvalues `2 cos (2π j / n)`, `j = 0, …, n - 1`, counted with multiplicity. -/
theorem adjSpectrum_cycleGraph (hn : 3 ≤ n) :
    (cycleGraph n).adjSpectrum =
      (Multiset.range n).map (fun j : ℕ ↦ 2 * Real.cos (2 * Real.pi * j / n)) := by
  rw [adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_cycleGraph hn,
    Finset.prod_eq_multiset_prod, Finset.range_val]
  simpa only [Multiset.map_map, Function.comp_def] using
    roots_multiset_prod_X_sub_C ((Multiset.range n).map fun j : ℕ ↦ 2 * cos (2 * π * j / n))

end SimpleGraph
