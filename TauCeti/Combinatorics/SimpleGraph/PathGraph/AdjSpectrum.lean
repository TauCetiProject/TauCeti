/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The adjacency spectrum of the path

The adjacency matrix of the path `Pₙ = pathGraph n` has the `n` simple eigenvalues
`2 cos (π j / (n + 1))`, `j = 1, …, n` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.4, p. 9).

For every `j` the vector `x ↦ sin (π j (x + 1) / (n + 1))` satisfies
`A(Pₙ) v = 2 cos (π j / (n + 1)) v`: at an interior vertex this is the product formula
`sin (a - b) + sin (a + b) = 2 sin a cos b`, and at the two ends the missing neighbours would
carry the values at `-1` and at `n`, where the sine vanishes. For `1 ≤ j ≤ n` the vector is
nonzero and the `n` eigenvalues are distinct, because `cos` is injective on `[0, π]`; so they
exhaust the spectrum.

## Main results

- `TauCeti.pathSinVec` : the `j`-th sine vector of `pathGraph n`.
- `SimpleGraph.adjMatrix_pathGraph_mulVec_pathSinVec` : the sine vectors are eigenvectors.
- `SimpleGraph.adjSpectrum_pathGraph` :
  `A(Pₙ)` has spectrum `{2 cos (π (j + 1) / (n + 1)) | j < n}`.
- `SimpleGraph.largestEigenvalue_pathGraph` : the largest eigenvalue of `Pₙ` is
  `2 cos (π / (n + 1))`.
- `SimpleGraph.strictAntiOn_pathSpectrum` : the eigenvalue parametrization is strictly
  antitone on its index range.
- `SimpleGraph.le_two_mul_cos_two_pi_div_of_mem_adjSpectrum` : the second eigenvalue bound.
- `SimpleGraph.largestEigenvalue_pathGraph_four` : the largest eigenvalue of `P₄` is the golden
  ratio.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4, p. 9.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), §2.6, p. 47.
* The open tight-binding chain spectrum was previously formalised in
  `leanprover-community/physlib` (PRs #1708, #1901).
-/

public section

open Finset Matrix Real

namespace TauCeti

/-- The `j`-th sine vector of the path on `n` vertices, `x ↦ sin (π j (x + 1) / (n + 1))`. -/
noncomputable def pathSinVec (n j : ℕ) (x : Fin n) : ℝ :=
  sin (π * j / (n + 1) * (x + 1))

/-- Evaluation of `pathSinVec n j` at vertex `x`. -/
@[simp]
theorem pathSinVec_apply (n j : ℕ) (x : Fin n) :
    pathSinVec n j x = sin (π * j / (n + 1) * (x + 1)) := by
  rfl

/-- For `1 ≤ j ≤ n`, the sine vector `pathSinVec n j` is nonzero: its value at vertex `0` is
`sin (π j / (n + 1)) > 0`. -/
theorem pathSinVec_ne_zero {n j : ℕ} (hj0 : 1 ≤ j) (hjn : j ≤ n) : pathSinVec n j ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, by omega⟩
  simp only [pathSinVec_apply, Nat.cast_zero, zero_add, mul_one, Pi.zero_apply] at h0
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hpos : 0 < π * j / (n + 1) := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    positivity
  have hlt : π * j / (n + 1) < π := by
    rw [div_lt_iff₀ hn]
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    nlinarith [pi_pos]
  linarith [sin_pos_of_pos_of_lt_pi hpos hlt]

end TauCeti

namespace SimpleGraph

open TauCeti

private lemma sin_three_term_recurrence (β t : ℝ) :
    sin (β * (t - 1 + 1)) + sin (β * (t + 1 + 1)) = 2 * cos β * sin (β * (t + 1)) := by
  have h := Real.two_mul_sin_mul_cos (β * (t + 1)) β
  rw [show β * (t + 1) + β = β * (t + 1 + 1) by ring,
    show β * (t + 1) - β = β * (t - 1 + 1) by ring] at h
  linarith

private lemma sin_vanish_right (n j : ℕ) :
    sin (π * j / (n + 1) * ((n : ℝ) + 1)) = 0 := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, mul_comm, sin_nat_mul_pi]

/-- **The sine vectors are eigenvectors of the adjacency matrix of the path**: for every `j`, the
vector `pathSinVec n j` satisfies `A(Pₙ) v = 2 cos (π j / (n + 1)) v`; it is nonzero for
`1 ≤ j ≤ n` (`TauCeti.pathSinVec_ne_zero`). -/
theorem adjMatrix_pathGraph_mulVec_pathSinVec (n j : ℕ) :
    (pathGraph n).adjMatrix ℝ *ᵥ pathSinVec n j =
      (2 * cos (π * j / (n + 1))) • pathSinVec n j := by
  ext x
  set β := π * j / (n + 1) with hβ
  let f : ℝ → ℝ := fun t ↦ sin (β * (t + 1))
  have hpred : (if h : 0 < (x : ℕ) then pathSinVec n j ⟨(x : ℕ) - 1, by omega⟩ else 0) =
      f ((x : ℝ) - 1) := by
    split_ifs with h
    · simp [f, pathSinVec_apply, hβ, Nat.cast_sub h]
    · simp [f, show (x : ℝ) = 0 by norm_cast; omega]
  have hsucc : (if h : (x : ℕ) + 1 < n then pathSinVec n j ⟨(x : ℕ) + 1, h⟩ else 0) =
      f ((x : ℝ) + 1) := by
    split_ifs with h
    · simp [f, pathSinVec_apply, hβ]
    · have hxn : (x : ℝ) + 1 = n := by norm_cast; omega
      simp [f, hxn, hβ, sin_vanish_right]
  rw [adjMatrix_mulVec_apply, sum_neighborFinset_pathGraph, hpred, hsucc, Pi.smul_apply,
    smul_eq_mul, pathSinVec_apply, ← hβ]
  exact (sin_three_term_recurrence β x).trans (by ring)

/-- **The adjacency spectrum of the path** (Brouwer–Haemers, §1.4.4; Cvetković–Rowlinson–Simić,
§2.6): `A(Pₙ)` has the `n` simple eigenvalues `2 cos (π (j + 1) / (n + 1))` for `j = 0, …, n - 1`.
-/
theorem adjSpectrum_pathGraph (n : ℕ) :
    (pathGraph n).adjSpectrum =
      (Multiset.range n).map fun j : ℕ ↦ 2 * cos (π * ((j : ℝ) + 1) / (n + 1)) := by
  set g : ℕ → ℝ := fun j ↦ 2 * cos (π * ((j : ℝ) + 1) / (n + 1)) with hg
  have hmem {j : ℕ} (hj : j < n) : g j ∈ (pathGraph n).adjSpectrum := by
    rw [mem_adjSpectrum_iff]
    refine mem_spectrum_iff_exists_mulVec_eq_smul.2
      ⟨pathSinVec n (j + 1), pathSinVec_ne_zero (by omega) hj, ?_⟩
    simpa [hg, Nat.cast_add, Nat.cast_one] using adjMatrix_pathGraph_mulVec_pathSinVec n (j + 1)
  have hnodup : ((Multiset.range n).map g).Nodup := by
    have h := (Polynomial.Chebyshev.roots_U_real_nodup n).map
      (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0))
    simpa [Multiset.map_map, Function.comp_def, g, mul_comm π] using h
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro θ hθ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hθ
  exact hmem (Multiset.mem_range.1 hj)

/-- The eigenvalue parametrization of the path is strictly antitone on its index range:
`j ↦ 2 cos (π (j + 1) / (n + 1))` decreases strictly for `j ≤ n`, since the angles
`π (j + 1) / (n + 1)` lie in `[0, π]` where `cos` is strictly antitone
(`Real.strictAntiOn_cos`). This is the ordering step behind
`largestEigenvalue_pathGraph` and `le_two_mul_cos_two_pi_div_of_mem_adjSpectrum`. -/
theorem strictAntiOn_pathSpectrum (n : ℕ) :
    StrictAntiOn (fun j : ℕ => 2 * cos (π * ((j : ℝ) + 1) / (n + 1))) {j | j ≤ n} := by
  intro a ha b hb hab
  simp only [Set.mem_setOf_eq] at ha hb
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hangle : π * ((a : ℝ) + 1) / (n + 1) < π * ((b : ℝ) + 1) / (n + 1) := by
    rw [div_lt_div_right hn]
    have : (a : ℝ) < b := by exact_mod_cast hab
    nlinarith [pi_pos]
  have hmem : ∀ j : ℕ, j ≤ n → π * ((j : ℝ) + 1) / (n + 1) ∈ Set.Icc (0 : ℝ) π := by
    intro j hj
    constructor
    · positivity
    · rw [div_le_iff₀ hn]
      have : (j : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hj
      nlinarith [pi_pos]
  have hcos := Real.strictAntiOn_cos (hmem a ha) (hmem b hb) hangle
  dsimp only
  linarith

/-- **The largest eigenvalue of the path** is `2 cos (π / (n + 1))`, the eigenvalue at `j = 1`. -/
theorem largestEigenvalue_pathGraph (n : ℕ) [Nonempty (Fin n)] :
    (pathGraph n).largestEigenvalue = 2 * cos (π / (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h0 : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
  refine le_antisymm ?_ ?_
  · have hmem := (pathGraph n).largestEigenvalue_mem_adjSpectrum
    rw [adjSpectrum_pathGraph] at hmem
    obtain ⟨j, hj, hj_eq⟩ := Multiset.mem_map.1 hmem
    rw [← hj_eq]
    have hj_lt : j < n := Multiset.mem_range.1 hj
    have hanti := (strictAntiOn_pathSpectrum n).antitoneOn
      (show (0 : ℕ) ≤ n by omega) (show j ≤ n by omega) (Nat.zero_le j)
    have h0 : (fun j : ℕ => 2 * cos (π * ((j : ℝ) + 1) / (n + 1))) 0 =
        2 * cos (π / (n + 1)) := by
      congr 2
      push_cast
      ring
    rw [h0] at hanti
    exact hanti
  · apply le_largestEigenvalue_of_mem_adjSpectrum
    rw [adjSpectrum_pathGraph]
    exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 h0, by simp⟩

/-- For `2 ≤ N`, `2 cos (2π / (N + 1))` is the greatest eigenvalue of `A(P_N)` strictly below
`λ₁(P_N)`: every eigenvalue `μ < λ₁(P_N)` satisfies `μ ≤ 2 cos (2π / (N + 1))`. The
eigenvalue list is `adjSpectrum_pathGraph` and the ordering is
`strictAntiOn_pathSpectrum`. -/
theorem le_two_mul_cos_two_pi_div_of_mem_adjSpectrum {N : ℕ} [Nonempty (Fin N)] {μ : ℝ}
    (hμ : μ ∈ (SimpleGraph.pathGraph N).adjSpectrum)
    (hlt : μ < (SimpleGraph.pathGraph N).largestEigenvalue) :
    μ ≤ 2 * cos (2 * π / (N + 1)) := by
  rw [adjSpectrum_pathGraph] at hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  have hj_lt : j < N := Multiset.mem_range.1 hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [largestEigenvalue_pathGraph] at hlt
    simp at hlt
  · have hanti := (strictAntiOn_pathSpectrum N).antitoneOn
      (show (1 : ℕ) ≤ N by omega) (show j ≤ N by omega) hj0
    have h1 : (fun j : ℕ => 2 * cos (π * ((j : ℝ) + 1) / (N + 1))) 1 =
        2 * cos (2 * π / (N + 1)) := by
      congr 2
      push_cast
      ring
    rw [h1] at hanti
    exact hanti

/-- **The largest eigenvalue of `P₄` is the golden ratio**: `2 cos (π / 5) = (1 + √5) / 2`. -/
theorem largestEigenvalue_pathGraph_four : (pathGraph 4).largestEigenvalue = Real.goldenRatio := by
  rw [largestEigenvalue_pathGraph, Real.goldenRatio]
  norm_num [cos_pi_div_five]
  ring

end SimpleGraph
