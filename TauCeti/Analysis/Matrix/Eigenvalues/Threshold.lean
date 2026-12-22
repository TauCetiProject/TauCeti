/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Counting the eigenvalues of a Hermitian matrix above a threshold

Let `A` be a Hermitian matrix of size `N` with eigenvalues `λ₁ ≥ ⋯ ≥ λ_N`, which Mathlib lists
with multiplicity as `hA.eigenvalues₀ : Fin N → ℝ` (zero-based, so `λ_{j+1}` is
`hA.eigenvalues₀ j`). The number of eigenvalues at least a threshold `c`, counted with
multiplicity, is `#{i | c ≤ hA.eigenvalues i}`. Since the sorted list is antitone, this number is
`p` exactly when the first `p` sorted eigenvalues are at least `c` and the others are below it, that
is, `λ_p ≥ c > λ_{p+1}` for `0 < p < N`. Such a threshold exists exactly when the sorted list drops
strictly between the indices below `p` and the others; for `0 < p < N` this is the spectral gap
`λ_{p+1} < λ_p`.

Thresholds counting a given number of eigenvalues are the usual way to single out the top `p`
eigenvalues of a second-moment matrix without choosing eigenvectors, as in the description of
principal subspaces. This file translates between such counts and gaps in the sorted spectrum.

## Main statements

* `Matrix.IsHermitian.lt_card_le_eigenvalues_iff`: the sorted eigenvalue at index `j` is at least
  `c` exactly when `j` is below the number of eigenvalues at least `c`.
* `Matrix.IsHermitian.card_le_eigenvalues_eq_iff`: exactly `p` eigenvalues are at least `c` iff
  `p ≤ N` and the sorted eigenvalues at least `c` are those of index below `p`;
  `Matrix.IsHermitian.card_le_eigenvalues_eq_iff_of_lt` is the form `λ_p ≥ c > λ_{p+1}` for
  `0 < p < N`.
* `Matrix.IsHermitian.exists_card_le_eigenvalues_eq_iff`: some threshold counts exactly `p`
  eigenvalues iff `p ≤ N` and every sorted eigenvalue of index below `p` exceeds every other one;
  `Matrix.IsHermitian.exists_card_le_eigenvalues_eq_iff_of_lt` is the gap form `λ_{p+1} < λ_p`.
* `Matrix.IsHermitian.le_eigenvalues_iff_of_card_eq`: two thresholds counting the same number of
  eigenvalues select the same eigenvalues.
-/

public section

open Finset

namespace Matrix.IsHermitian

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}

/-- The sorted eigenvalue of index `j` of a Hermitian matrix is at least `c` exactly when `j` is
below the number of eigenvalues at least `c`, counted with multiplicity. -/
theorem lt_card_le_eigenvalues_iff (hA : A.IsHermitian) (c : ℝ) (j : Fin (Fintype.card ι)) :
    (j : ℕ) < #{i | c ≤ hA.eigenvalues i} ↔ c ≤ hA.eigenvalues₀ j := by
  rw [← Fintype.card_subtype, hA.card_eigenvalues_eq_card_eigenvalues₀ (c ≤ ·)]
  exact Tuple.lt_card_ge_iff_apply_ge_of_antitone hA.eigenvalues₀_antitone

/-- Exactly `p` eigenvalues of a Hermitian matrix of size `N`, counted with multiplicity, are at
least `c` iff `p ≤ N` and the sorted eigenvalues at least `c` are exactly those of index
below `p`. -/
theorem card_le_eigenvalues_eq_iff (hA : A.IsHermitian) {c : ℝ} {p : ℕ} :
    #{i | c ≤ hA.eigenvalues i} = p ↔
      p ≤ Fintype.card ι ∧ ∀ j : Fin (Fintype.card ι), c ≤ hA.eigenvalues₀ j ↔ (j : ℕ) < p := by
  have hle : #{i | c ≤ hA.eigenvalues i} ≤ Fintype.card ι :=
    (card_filter_le _ _).trans_eq card_univ
  refine ⟨?_, fun ⟨_, h⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hle, fun j ↦ (hA.lt_card_le_eigenvalues_iff c j).symm⟩
  -- Compare the count `k` with `p` at the index `min k p`, which lies below `N`.
  set k := #{i | c ≤ hA.eigenvalues i}
  rcases lt_trichotomy k p with hkp | hkp | hkp
  · exact absurd ((hA.lt_card_le_eigenvalues_iff c ⟨k, by omega⟩).2 ((h _).2 hkp)) (lt_irrefl k)
  · exact hkp
  · exact absurd ((h _).1 ((hA.lt_card_le_eigenvalues_iff c ⟨p, by omega⟩).1 hkp)) (lt_irrefl p)

/-- For `0 < p < N`, exactly `p` eigenvalues of a Hermitian matrix of size `N`, counted with
multiplicity, are at least `c` iff `λ_p ≥ c > λ_{p+1}`, where `λ_{j+1}` is the sorted eigenvalue
`hA.eigenvalues₀ j`. -/
theorem card_le_eigenvalues_eq_iff_of_lt (hA : A.IsHermitian) {c : ℝ} {p : ℕ} (hp : 0 < p)
    (hpN : p < Fintype.card ι) :
    #{i | c ≤ hA.eigenvalues i} = p ↔
      c ≤ hA.eigenvalues₀ ⟨p - 1, by omega⟩ ∧ hA.eigenvalues₀ ⟨p, hpN⟩ < c := by
  rw [card_le_eigenvalues_eq_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨(h _).2 (by simp only; omega), lt_of_not_ge fun h' ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨hpN.le, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩⟩
  · exact lt_irrefl p ((h _).1 h')
  · by_contra hjp
    exact (hj.trans (hA.eigenvalues₀_antitone (Fin.mk_le_of_le_val (by omega)))).not_gt h₂
  · exact h₁.trans (hA.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega)))

/-- Some threshold `c` has exactly `p` eigenvalues of a Hermitian matrix of size `N`, counted with
multiplicity, at least `c` iff `p ≤ N` and every sorted eigenvalue of index below `p` is larger
than every sorted eigenvalue of index at least `p`. -/
theorem exists_card_le_eigenvalues_eq_iff (hA : A.IsHermitian) {p : ℕ} :
    (∃ c : ℝ, #{i | c ≤ hA.eigenvalues i} = p) ↔
      p ≤ Fintype.card ι ∧ ∀ i j : Fin (Fintype.card ι), (i : ℕ) < p → p ≤ (j : ℕ) →
        hA.eigenvalues₀ j < hA.eigenvalues₀ i := by
  simp only [card_le_eigenvalues_eq_iff]
  refine ⟨fun ⟨c, hp, h⟩ ↦ ⟨hp, fun i j hi hj ↦ ?_⟩, fun ⟨hp, h⟩ ↦ ?_⟩
  · exact (lt_of_not_ge fun h' ↦ (Nat.not_lt.2 hj) ((h j).1 h')).trans_le ((h i).2 hi)
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · -- A threshold above every eigenvalue counts none of them.
    obtain ⟨b, hb⟩ := (Set.finite_range hA.eigenvalues₀).bddAbove
    exact ⟨b + 1, hp, fun j ↦ iff_of_false
      (fun h' ↦ (h'.trans (hb ⟨j, rfl⟩)).not_gt (lt_add_one b)) (Nat.not_lt_zero _)⟩
  · -- The threshold `λ_p` counts the first `p` eigenvalues.
    refine ⟨hA.eigenvalues₀ ⟨p - 1, by omega⟩, hp, fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩⟩
    · by_contra hjp
      exact hj.not_gt (h _ j (by simp only; omega) (by omega))
    · exact hA.eigenvalues₀_antitone (Fin.le_def.2 (by simp only; omega))

/-- For `0 < p < N`, some threshold `c` has exactly `p` eigenvalues of a Hermitian matrix of size
`N`, counted with multiplicity, at least `c` iff the sorted eigenvalues have a gap
`λ_{p+1} < λ_p` there, where `λ_{j+1}` is `hA.eigenvalues₀ j`. Then `c = λ_p` is such a
threshold, by `Matrix.IsHermitian.card_le_eigenvalues_eq_iff_of_lt`. -/
theorem exists_card_le_eigenvalues_eq_iff_of_lt (hA : A.IsHermitian) {p : ℕ} (hp : 0 < p)
    (hpN : p < Fintype.card ι) :
    (∃ c : ℝ, #{i | c ≤ hA.eigenvalues i} = p) ↔
      hA.eigenvalues₀ ⟨p, hpN⟩ < hA.eigenvalues₀ ⟨p - 1, by omega⟩ := by
  simp only [hA.card_le_eigenvalues_eq_iff_of_lt hp hpN]
  exact ⟨fun ⟨c, h₁, h₂⟩ ↦ h₂.trans_le h₁, fun h ↦ ⟨_, le_rfl, h⟩⟩

/-- Two thresholds counting the same number of eigenvalues of a Hermitian matrix, with
multiplicity, select the same eigenvalues. So any function of the eigenvalues that depends only on
which of them are at least the threshold, such as the spectral projection onto the eigenspaces of
the eigenvalues at least the threshold, depends only on the count. -/
theorem le_eigenvalues_iff_of_card_eq (hA : A.IsHermitian) {c c' : ℝ}
    (h : #{i | c ≤ hA.eigenvalues i} = #{i | c' ≤ hA.eigenvalues i}) (i : ι) :
    c ≤ hA.eigenvalues i ↔ c' ≤ hA.eigenvalues i := by
  rw [← hA.eigenvalues₀_equivOfCardEq_symm, ← lt_card_le_eigenvalues_iff, h,
    lt_card_le_eigenvalues_iff]

end Matrix.IsHermitian
