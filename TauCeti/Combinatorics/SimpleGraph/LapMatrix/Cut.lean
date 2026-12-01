/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Basic

/-!
# Laplacian bounds on cuts

For a set `S` of vertices of a finite simple graph `G`, the quadratic form of the Laplacian `L` at
the indicator vector `𝟙_S` counts the edges leaving `S`: `𝟙_Sᵀ L 𝟙_S = #(G.interedges S Sᶜ)`
(`SimpleGraph.dotProduct_lapMatrix_mulVec_indicator`, in `LapMatrix/Basic.lean`). On `n ≥ 1`
vertices the vector `𝟙_S - (|S|/n) 𝟙` is orthogonal to `𝟙`, has the
same quadratic form and squared norm `|S| (n - |S|) / n`; comparing its Rayleigh quotient with the
algebraic connectivity `ν_{n-1}` and the largest Laplacian eigenvalue `ν₁` gives
`ν_{n-1} |S| (n - |S|) / n ≤ #(G.interedges S Sᶜ) ≤ ν₁ |S| (n - |S|) / n`.

## Main results

* `SimpleGraph.cut_bounds`: the number of edges leaving `S` lies between
  `ν_{n-1} |S| (n - |S|) / n` and `ν₁ |S| (n - |S|) / n`.

## References

* D. Cvetkovic, P. Rowlinson, S. Simic, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Theorem 7.5.1, p. 200.
* B. Mohar, *Graph Laplacians*, Chapter 4 of L. W. Beineke, R. J. Wilson (eds.), *Topics in
  Algebraic Graph Theory*, Cambridge University Press (2005), Lemma 4.1, p. 123.

The cut bounds and their proof are adapted from lean-ASGT, `ASGT/LaplacianSpectra/Bounds.lean`
(`cut_bounds`, stated there with the row sums `∑ x ∈ S, #{y ∈ Sᶜ | G.Adj x y}`).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Spectral bounds on cuts.** On a nonempty vertex type with `n` vertices, for every set `S` of
vertices, the number of edges from `S` to its complement lies between `ν_{n-1} |S| (n - |S|) / n`
and `ν₁ |S| (n - |S|) / n`, where `ν_{n-1}` is the algebraic connectivity and `ν₁` the largest
Laplacian eigenvalue. -/
theorem cut_bounds [Nonempty V] (S : Finset V) :
    G.algebraicConnectivity * #S * (Fintype.card V - #S) / Fintype.card V ≤
      (#(G.interedges S Sᶜ) : ℝ) ∧
    (#(G.interedges S Sᶜ) : ℝ) ≤
      G.largestLapEigenvalue * #S * (Fintype.card V - #S) / Fintype.card V := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set v : V → ℝ := (S : Set V).indicator 1
  set u : V → ℝ := v - (#S / n) • 1
  have hv1 : v ⬝ᵥ 1 = #S := by simp [v, dotProduct, Set.indicator_apply]
  have hvv : v ⬝ᵥ v = #S := by
    simp [v, dotProduct, Set.indicator_apply, apply_ite (fun t : ℝ ↦ t * t)]
  have h11 : (1 : V → ℝ) ⬝ᵥ 1 = n := by simp [n]
  have hu : ∑ x, u x = 0 := by
    have : ∑ x, u x = u ⬝ᵥ 1 := by simp [dotProduct]
    rw [this, sub_dotProduct, smul_dotProduct, hv1, h11, smul_eq_mul, div_mul_cancel₀ _ hn.ne',
      sub_self]
  have huu : u ⬝ᵥ u = #S * (n - #S) / n := by
    simp only [u, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hv1, hvv,
      h11, dotProduct_comm (1 : V → ℝ) v, smul_eq_mul]
    field_simp
    ring
  -- `L 𝟙 = 0` and `L` is symmetric, so the quadratic form at `u` is the one at `v`.
  have hL1 : G.lapMatrix ℝ *ᵥ 1 = 0 := G.lapMatrix_mulVec_one_eq_zero (R := ℝ)
  have h1L : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_lapMatrix ℝ G).eq, hL1, zero_dotProduct]
  have hq : u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) = #(G.interedges S Sᶜ) := by
    rw [← G.dotProduct_lapMatrix_mulVec_indicator S]
    simp only [u, mulVec_sub, mulVec_smul, hL1, smul_zero, sub_zero, sub_dotProduct,
      smul_dotProduct, h1L, smul_zero, sub_zero, v]
  have hlo := G.algebraicConnectivity_mul_dotProduct_self_le hu
  have hhi := G.dotProduct_mulVec_le_largestLapEigenvalue_mul u
  rw [hq, huu] at hlo hhi
  constructor
  · calc _ = G.algebraicConnectivity * (#S * (n - #S) / n) := by ring
      _ ≤ _ := hlo
  · calc _ ≤ G.largestLapEigenvalue * (#S * (n - #S) / n) := hhi
      _ = _ := by ring

end SimpleGraph
