/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The gap between the two largest adjacency eigenvalues of the path

For `N ≥ 2`, the two largest eigenvalues of the adjacency matrix `A(P_N)` of the path graph on
`N` vertices are `2 cos (π / (N + 1))` and `2 cos (2π / (N + 1))` (Brouwer–Haemers, *Spectra
of Graphs*, Springer Universitext (2012), §1.4.4, p. 9), and `adjSpectrumGap N` is their
difference. Positivity is the strict antitonicity of the path eigenvalue
parametrization (`TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div`).

## Main results

* `adjSpectrumGap_def` : unfolding equation of `adjSpectrumGap N`.
* `adjSpectrumGap_pos` : positive for `1 ≤ N`.
* `adjSpectrumGap_four` : `φ - (φ - 1) = 1` at `N = 4` (`largestEigenvalue_pathGraph_four`).
-/

public section

namespace TauCeti.AdjSpectrumPd

open Real

/-- The spectral gap `2 cos (π / (N + 1)) - 2 cos (2π / (N + 1))` of the path: for `2 ≤ N` it is
the difference of the two largest eigenvalues of `A(P_N)` (for `N = 1` the path has a single
eigenvalue and the formula is only a number). -/
noncomputable def adjSpectrumGap (N : ℕ) : ℝ :=
  2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1))

/-- Evaluation of `adjSpectrumGap N`. -/
theorem adjSpectrumGap_def (N : ℕ) : adjSpectrumGap N =
    2 * cos (π / (N + 1)) - 2 * cos (2 * π / (N + 1)) := by
  rfl

/-- The spectral gap of the path is positive for `1 ≤ N`. -/
theorem adjSpectrumGap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < adjSpectrumGap N := by
  -- The gap is the drop `f 0 - f 1` of the strictly antitone path parametrization.
  have hmono := TauCeti.strictAntiOn_two_mul_cos_pi_mul_add_one_div N
  have hlt : (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) 1 <
      (fun k : ℕ => 2 * cos (π * ((k : ℝ) + 1) / ((N : ℝ) + 1))) 0 :=
    hmono (Nat.zero_le N) hN (by norm_num)
  simp only [] at hlt
  have e0 : π * (((0 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = π / ((N : ℝ) + 1) := by
    push_cast
    ring
  have e1 : π * (((1 : ℕ) : ℝ) + 1) / ((N : ℝ) + 1) = 2 * π / ((N : ℝ) + 1) := by
    push_cast
    ring
  rw [e0, e1] at hlt
  rw [adjSpectrumGap]
  linarith

/-- At `N = 4` the spectral gap of the path is `φ - (φ - 1) = 1`. -/
@[simp]
theorem adjSpectrumGap_four : adjSpectrumGap 4 = 1 := by
  have hφ : 2 * cos (π / 5) = goldenRatio := by
    rw [← SimpleGraph.largestEigenvalue_pathGraph_four, SimpleGraph.largestEigenvalue_pathGraph]
    norm_num
  -- Doubled-angle form for `cos_two_mul`.
  have e : 2 * π / 5 = 2 * (π / 5) := by ring
  have h2 : 2 * cos (2 * π / 5) = goldenRatio ^ 2 - 2 := by
    rw [← hφ, e, cos_two_mul]; ring
  have h5 : ((4 : ℕ) : ℝ) + 1 = 5 := by norm_num
  rw [adjSpectrumGap, h5, h2, hφ, goldenRatio_sq]
  ring

end TauCeti.AdjSpectrumPd
