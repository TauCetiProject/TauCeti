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
import TauCeti.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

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
- `TauCeti.sum_sq_pathSinVec` : for `1 ≤ j ≤ n`, the squared norm of `pathSinVec n j` is
  `(n + 1) / 2`.
- `TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div` : the eigenvalue parametrization
  `j ↦ 2 cos (π (j + 1) / (n + 1))` is strictly antitone on its index range.
- `SimpleGraph.adjMatrix_pathGraph_mulVec_pathSinVec` : the sine vectors are eigenvectors.
- `SimpleGraph.two_smul_one_sub_adjMatrix_pathGraph_mulVec_pathSinVec` : the sine vectors are
  eigenvectors of `2 • 1 - A(Pₙ)`.
- `SimpleGraph.adjSpectrum_pathGraph` :
  `A(Pₙ)` has spectrum `{2 cos (π (j + 1) / (n + 1)) | j < n}`.
- `SimpleGraph.largestEigenvalue_pathGraph` : the largest eigenvalue of `Pₙ` is
  `2 cos (π / (n + 1))`.
- `SimpleGraph.largestEigenvalue_pathGraph_four` : the largest eigenvalue of `P₄` is the golden
  ratio.
- `SimpleGraph.le_two_mul_cos_two_pi_div_pathGraph_of_mem_adjSpectrum_of_lt_largestEigenvalue` :
  for `[Nonempty (Fin N)]`, every eigenvalue of `A(P_N)` strictly below `λ₁(P_N)` is at most
  `2 cos (2π / (N + 1))`.
- `SimpleGraph.two_mul_cos_two_pi_div_mem_adjSpectrum_pathGraph` : for `2 ≤ N`, that bound is
  attained: `2 cos (2π / (N + 1))` is the `j = 1` eigenvalue of `A(P_N)`.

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

/-- Telescoping identity `2 sin θ ∑_{m < n} cos (2 θ (m + 1)) = sin ((2 n + 1) θ) - sin θ`. -/
private theorem two_mul_sin_mul_sum_cos (θ : ℝ) (n : ℕ) :
    2 * sin θ * ∑ m ∈ range n, cos (2 * θ * (m + 1)) = sin ((2 * n + 1) * θ) - sin θ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = 2 * θ * ((k : ℝ) + 1) + θ := by
      push_cast; ring
    have h2 : (2 * (k : ℝ) + 1) * θ = 2 * θ * ((k : ℝ) + 1) - θ := by ring
    rw [h1, h2, sin_add, sin_sub]
    ring

/-- For `1 ≤ j ≤ n`, the sine vector `pathSinVec n j` has squared norm `(n + 1) / 2`. -/
theorem sum_sq_pathSinVec {n j : ℕ} (hj0 : 1 ≤ j) (hjn : j ≤ n) :
    ∑ x : Fin n, pathSinVec n j x ^ 2 = ((n : ℝ) + 1) / 2 := by
  set θ : ℝ := π * j / (n + 1) with hθ
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hθpos : 0 < θ := by
    have : (0 : ℝ) < j := by exact_mod_cast hj0
    positivity
  have hθlt : θ < π := by
    rw [hθ, div_lt_iff₀ hn1]
    have : (j : ℝ) < n + 1 := by exact_mod_cast Nat.lt_succ_of_le hjn
    nlinarith [Real.pi_pos]
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθpos hθlt
  have hcos : ∑ m ∈ range n, cos (2 * θ * (m + 1)) = -1 := by
    have h := two_mul_sin_mul_sum_cos θ n
    have hper : sin ((2 * (n : ℝ) + 1) * θ) = - sin θ := by
      have : (2 * (n : ℝ) + 1) * θ = (j : ℝ) * (2 * π) - θ := by
        rw [hθ]; field_simp; ring
      rw [this, Real.sin_nat_mul_two_pi_sub]
    rw [hper] at h
    have h' : 2 * sin θ * (∑ m ∈ range n, cos (2 * θ * (m + 1)) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  have hz : ∀ x : Fin n, pathSinVec n j x ^ 2 = sin (θ * (((x : ℕ) : ℝ) + 1)) ^ 2 :=
    fun x => rfl
  simp_rw [hz]
  rw [Fin.sum_univ_eq_sum_range (fun m => sin (θ * ((m : ℝ) + 1)) ^ 2) n]
  have hsq : ∀ m ∈ range n, sin (θ * ((m : ℝ) + 1)) ^ 2 =
      1 / 2 - cos (2 * θ * (m + 1)) / 2 := by
    intro m _
    rw [sin_sq_eq_half_sub]; ring_nf
  rw [sum_congr rfl hsq, sum_sub_distrib, ← sum_div, ← sum_div, hcos]
  simp
  ring

/-- The eigenvalue parametrization of the path is strictly antitone on its index range:
`j ↦ 2 cos (π (j + 1) / (n + 1))` decreases strictly for `j ≤ n`. The angles are the
Chebyshev nodes `Polynomial.Chebyshev.node (n + 1) (j + 1)`, whose ordering is
`Polynomial.Chebyshev.node_lt`. This is the ordering step behind
`SimpleGraph.largestEigenvalue_pathGraph`. -/
theorem strictAntiOn_two_mul_cos_pi_mul_add_one_div (n : ℕ) :
    StrictAntiOn (fun j : ℕ => 2 * cos (π * ((j : ℝ) + 1) / (n + 1))) {j | j ≤ n} := by
  intro a _ha b hb hab
  simp only [Set.mem_ofPred_eq] at hb
  have hnode := Polynomial.Chebyshev.node_lt (n := n + 1) (i := a + 1) (j := b + 1)
    (Nat.succ_le_succ hb) (Nat.succ_lt_succ hab)
  simp only [Polynomial.Chebyshev.node] at hnode
  push_cast at hnode
  dsimp only
  simp only [mul_comm π]
  exact mul_lt_mul_of_pos_left hnode (by norm_num)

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

/-- The sine vectors are eigenvectors of `2 • 1 - A(Pₙ)`: `pathSinVec n j` has eigenvalue
`2 - 2 cos (π j / (n + 1))`. -/
theorem two_smul_one_sub_adjMatrix_pathGraph_mulVec_pathSinVec (n j : ℕ) :
    ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (pathGraph n).adjMatrix ℝ) *ᵥ pathSinVec n j =
      (2 - 2 * cos (π * j / (n + 1))) • pathSinVec n j := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, adjMatrix_pathGraph_mulVec_pathSinVec, sub_smul]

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

/-- **The largest eigenvalue of the path** is `2 cos (π / (n + 1))`, the eigenvalue at `j = 1`. -/
theorem largestEigenvalue_pathGraph (n : ℕ) [Nonempty (Fin n)] :
    (pathGraph n).largestEigenvalue = 2 * cos (π / (n + 1)) := by
  have h0 : 0 < n := Fin.pos_iff_nonempty.2 inferInstance
  refine le_antisymm ?_ ?_
  · have hmem := (pathGraph n).largestEigenvalue_mem_adjSpectrum
    rw [adjSpectrum_pathGraph] at hmem
    obtain ⟨j, hj, hj_eq⟩ := Multiset.mem_map.1 hmem
    rw [← hj_eq]
    have hj_lt : j < n := Multiset.mem_range.1 hj
    simpa using (TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div n).antitoneOn
      (Nat.zero_le n) hj_lt.le (Nat.zero_le j)
  · apply le_largestEigenvalue_of_mem_adjSpectrum
    rw [adjSpectrum_pathGraph]
    exact Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 h0, by simp⟩

/-- **The largest eigenvalue of `P₄` is the golden ratio**: `2 cos (π / 5) = (1 + √5) / 2`. -/
theorem largestEigenvalue_pathGraph_four : (pathGraph 4).largestEigenvalue = Real.goldenRatio := by
  rw [largestEigenvalue_pathGraph]
  norm_num only
  exact TauCeti.two_mul_cos_pi_div_five_eq_goldenRatio

/-- Every eigenvalue of `A(P_N)` strictly below `λ₁(P_N)` is at most
`2 cos (2π / (N + 1))`. -/
theorem le_two_mul_cos_two_pi_div_pathGraph_of_mem_adjSpectrum_of_lt_largestEigenvalue {N : ℕ}
    [Nonempty (Fin N)] {μ : ℝ} (hμ : μ ∈ (pathGraph N).adjSpectrum)
    (hlt : μ < (pathGraph N).largestEigenvalue) :
    μ ≤ 2 * cos (2 * π / (N + 1)) := by
  rw [adjSpectrum_pathGraph] at hμ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hμ
  have hj_lt : j < N := Multiset.mem_range.1 hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [largestEigenvalue_pathGraph] at hlt
    simp at hlt
  · -- The ordering step is the strict antitonicity of the path parametrization.
    have h1N : (1 : ℕ) ≤ N := by omega
    have hle : (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) j ≤
        (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) 1 :=
      (TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div N).antitoneOn h1N hj_lt.le hj0
    simp only [] at hle
    have e : π * (((1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = 2 * π / ((N : ℝ) + 1) := by
      push_cast
      ring
    rw [e] at hle
    exact hle

/-- For `2 ≤ N`, the second-level bound is attained: `2 cos (2π / (N + 1))` is the `j = 1`
eigenvalue of `A(P_N)`. -/
theorem two_mul_cos_two_pi_div_mem_adjSpectrum_pathGraph {N : ℕ} (hN : 2 ≤ N) :
    2 * cos (2 * π / ((N : ℝ) + 1)) ∈ (pathGraph N).adjSpectrum := by
  rw [adjSpectrum_pathGraph]
  refine Multiset.mem_map.2 ⟨1, Multiset.mem_range.2 (by omega : 1 < N), ?_⟩
  have e : (2 : ℝ) * π / ((N : ℝ) + 1) = π * (((1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) := by
    push_cast
    ring
  rw [e]

end SimpleGraph
