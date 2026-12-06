/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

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
@[expose]
noncomputable def pathSinVec (n j : ℕ) (x : Fin n) : ℝ :=
  sin (π * j / (n + 1) * (x + 1))

/-- Evaluation of `pathSinVec n j` at vertex `x`. -/
@[simp]
theorem pathSinVec_apply (n j : ℕ) (x : Fin n) :
    pathSinVec n j x = sin (π * j / (n + 1) * (x + 1)) :=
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
  have h1 : β * (t - 1 + 1) = β * (t + 1) - β := by ring
  have h2 : β * (t + 1 + 1) = β * (t + 1) + β := by ring
  simp only [h1, h2, sin_sub, sin_add]
  ring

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
  have hrec := sin_three_term_recurrence β
  have hleft : sin (β * ((0 : ℝ) - 1 + 1)) = 0 := by simp
  have hright : sin (β * ((n : ℝ) + 1)) = 0 := sin_vanish_right n j
  rw [adjMatrix_mulVec_apply, sum_neighborFinset_pathGraph, Pi.smul_apply, smul_eq_mul,
    pathSinVec_apply, ← hβ]
  have hx := x.isLt
  split_ifs with h0 h1 <;> (try simp only [pathSinVec_apply, ← hβ]) <;> push_cast
  · -- Interior vertex: `0 < x` and `x + 1 < n`.
    rw [Nat.cast_sub (by omega)]; push_cast
    linarith [hrec x]
  · -- Right endpoint: `0 < x` and `x + 1 = n`.
    have hxn : (x : ℝ) + 1 = n := by norm_cast; omega
    rw [Nat.cast_sub (by omega)]; push_cast
    have := hrec x
    rw [show (x : ℝ) + 1 + 1 = (n : ℝ) + 1 by linarith, hright] at this
    linarith
  · -- Left endpoint: `x = 0` and `1 < n`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have := hrec 0
    rw [hleft] at this
    rw [hx0]
    linarith
  · -- Isolated vertex: `x = 0` and `n = 1`.
    have hx0 : (x : ℝ) = 0 := by norm_cast; omega
    have hn1 : (n : ℝ) = 1 := by norm_cast; omega
    have h2 : sin (β * ((0 : ℝ) + 1 + 1)) = 0 := by
      simpa [hn1, add_assoc] using hright
    have := hrec 0
    rw [hleft, h2] at this
    rw [hx0]
    linarith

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
  have hinj : ∀ a ∈ Multiset.range n, ∀ b ∈ Multiset.range n, g a = g b → a = b := by
    intro a ha b hb hab
    rw [Multiset.mem_range] at ha hb
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hI {k : ℕ} (hk : k < n) : π * ((k : ℝ) + 1) / (n + 1) ∈ Set.Icc 0 π := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn]
      have : (k : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hk.le
      nlinarith [pi_pos]
    have hc : cos (π * ((a : ℝ) + 1) / (n + 1)) = cos (π * ((b : ℝ) + 1) / (n + 1)) := by
      simp only [hg] at hab; linarith
    have := injOn_cos (hI ha) (hI hb) hc
    rw [div_left_inj₀ hn.ne', mul_right_inj' pi_pos.ne'] at this
    exact_mod_cast (by linarith : (a : ℝ) = b)
  have hnodup : ((Multiset.range n).map g).Nodup := (Multiset.nodup_range n).map_on hinj
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnodup).2 ?_) (by simp)
  intro θ hθ
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hθ
  exact hmem (Multiset.mem_range.1 hj)

end SimpleGraph
