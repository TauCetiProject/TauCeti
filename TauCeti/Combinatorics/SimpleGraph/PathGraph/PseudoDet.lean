/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.LinearAlgebra.Matrix.PseudoDet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.FiniteProduct
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# The generalized determinant of the Laplacian of a path

The product of the nonzero Laplacian eigenvalues of the path on `n ≥ 1` vertices is `n`
(`SimpleGraph.pseudoDet_lapMatrix_pathGraph`). The eigenvalues are `2 - 2 cos (π k / n)` for
`k = 0, …, n - 1` (`SimpleGraph.lapSpectrum_pathGraph`), only `k = 0` gives `0`, and the product of
the others is `Real.prod_two_sub_two_mul_cos_pi_mul_div`.

By the matrix-tree theorem this product is the number of vertices times the number of spanning
trees, which is `1` for a path.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.3 and
  §1.4.4.
-/

public section

open Finset Real

namespace SimpleGraph

/-- **The generalized determinant of the Laplacian of the path on `n ≥ 1` vertices is `n`.** -/
theorem pseudoDet_lapMatrix_pathGraph {n : ℕ} (hn : 0 < n) :
    Matrix.pseudoDet ((pathGraph n).lapMatrix ℝ) = n := by
  -- every eigenvalue but the one for `k = 0` is nonzero
  have hne {k : ℕ} (hk : k ∈ Ico 1 n) : 2 - 2 * cos (π * k / n) ≠ 0 := by
    obtain ⟨hk₁, hkn⟩ := mem_Ico.1 hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have _ : (0 : ℝ) < k := by exact_mod_cast hk₁
    have h₀ : 0 < π * k / n := by positivity
    have h₁ : π * k / n < 2 * π := by
      rw [div_lt_iff₀ hn']
      have : (k : ℝ) < n := by exact_mod_cast hkn
      nlinarith [pi_pos]
    intro h
    exact h₀.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) h₁).1 (by linarith))
  have hr : Multiset.range n = 0 ::ₘ (Ico 1 n).val := by
    rw [← insert_val_of_notMem (by simp), ← range_val]
    congr 1
    ext k
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [((pathGraph n).isHermitian_lapMatrix ℝ).pseudoDet_eq_prod_filter_roots_charpoly,
    ← lapSpectrum_eq_roots_charpoly, lapSpectrum_pathGraph, hr, Multiset.map_cons,
    Multiset.filter_cons_of_neg _ (by simp), Multiset.filter_eq_self.2, ← prod_eq_multiset_prod,
    Real.prod_two_sub_two_mul_cos_pi_mul_div hn]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hx
  exact hne hk

end SimpleGraph
