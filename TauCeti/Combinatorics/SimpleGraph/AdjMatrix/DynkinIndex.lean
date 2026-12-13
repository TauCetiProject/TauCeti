/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Number
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Irreducible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The index of a Dynkin diagram

The index (largest adjacency eigenvalue) of the diagram of a simply-laced Dynkin type `t` is
`2 cos (π / h)`, where `h` is the Coxeter number of `t`. By Smith's theorem
(`SimpleGraph.Connected.largestEigenvalue_lt_two_iff`) these diagrams are exactly the connected
graphs of index below `2`, so this computes the index of every such graph. Since the Coxeter
numbers of the simply-laced types of a given rank are distinct, the index tells these diagrams
apart.

Type `Aₙ` is the path graph, whose spectrum is known
(`SimpleGraph.largestEigenvalue_pathGraph`). For the other types we exhibit an eigenvector with
positive entries for the eigenvalue `λ = 2 cos (π / h)`. On a connected graph a positive
eigenvector belongs to the index (Perron–Frobenius,
`SimpleGraph.Connected.largestEigenvalue_eq_of_pos`), so `λ` is the index.

* For `Dₙ` (`h = 2n - 2`), the eigenvector is `sin ((n - j) π / h)` at the node `j` of the long
  arm and `1 / 2` at the two short leaves.
* For `E₆`, `E₇`, `E₈` (`h = 12, 18, 30`), the entries are polynomials in `λ`, positive because
  `λ² > 3` (as `cos (π / h) > cos (π / 6) = √3 / 2`,
  `TauCeti.sqrt_three_div_two_lt_cos_pi_div`), and the eigenvector equation at the branch node is
  a polynomial equation in `λ`. It follows from `2 cos (π / 6) = √3` and the multiple angle
  formulas: `2 cos (k x)` is a polynomial in `2 cos x`, and `π / 6 = k π / h` for `k = 2, 3, 5`.

## Main results

* `TauCeti.DynkinType.largestEigenvalue_diagramGraph_cartanMatrix`: the index of the diagram of a
  valid simply-laced Dynkin type `t` is `2 cos (π / t.coxeterNumber)`.
* `TauCeti.DynkinType.largestEigenvalue_diagramGraph_cartanMatrix_D`,
  `TauCeti.DynkinType.largestEigenvalue_diagramGraph_cartanMatrix_E6`,
  `TauCeti.DynkinType.largestEigenvalue_diagramGraph_cartanMatrix_E7`,
  `TauCeti.DynkinType.largestEigenvalue_diagramGraph_cartanMatrix_E8`: the individual types.
* `TauCeti.DynkinType.injOn_adjSpectrum_diagramGraph_cartanMatrix`: distinct valid simply-laced
  Dynkin types have diagrams with distinct adjacency spectra.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §3.1.1,
  p. 35, and the proof of Proposition 14.4.6, pp. 208–209.
-/

public section

open SimpleGraph Matrix Real

namespace TauCeti.DynkinType

/-! ### The exceptional types -/

/-- **The index of `E₆` is `2 cos (π / 12)`.** -/
theorem largestEigenvalue_diagramGraph_cartanMatrix_E6 :
    (diagramGraph (CartanMatrix.E 6)).largestEigenvalue = 2 * cos (π / 12) := by
  have hc := sqrt_three_div_two_lt_cos_pi_div (x := 12) (by norm_num)
  set L := 2 * cos (π / 12) with hL
  have hL0 : 0 < L := by linarith [sqrt_nonneg 3]
  have hL3 : 3 < L ^ 2 := by nlinarith [sq_sqrt (zero_le_three (α := ℝ)), sqrt_nonneg 3]
  -- `2 cos (π / 6) = L² - 2` squares to `3`
  have hm : L ^ 4 - 4 * L ^ 2 + 1 = 0 := by
    have h2 : 2 * cos (π / 6) = L ^ 2 - 2 := by
      rw [hL, show π / 6 = 2 * (π / 12) by ring, cos_two_mul]; ring
    linear_combination 4 * sq_cos_pi_div_six - (2 * cos (π / 6) + L ^ 2 - 2) * h2
  have hpos : ∀ i, 0 < ![L, L ^ 2 - 1, L ^ 2, L * (L ^ 2 - 1), L ^ 2, L] i := by
    intro i; fin_cases i <;> simp [abs_of_pos hL0] <;> nlinarith
  refine Connected.largestEigenvalue_eq_of_pos
    (by simpa using connected_diagramGraph_cartanMatrix valid_E6) hpos ?_
  ext i
  -- at each node this is a polynomial identity in `L`, except at the branch node `3`, where it is
  -- the equation `L⁴ - 4L² + 1 = 0`
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, adjMatrix_apply, CartanMatrix.E] <;>
    linarith [hm]

/-- **The index of `E₇` is `2 cos (π / 18)`.** -/
theorem largestEigenvalue_diagramGraph_cartanMatrix_E7 :
    (diagramGraph (CartanMatrix.E 7)).largestEigenvalue = 2 * cos (π / 18) := by
  have hc := sqrt_three_div_two_lt_cos_pi_div (x := 18) (by norm_num)
  set L := 2 * cos (π / 18) with hL
  have hL0 : 0 < L := by linarith [sqrt_nonneg 3]
  have hL3 : 3 < L ^ 2 := by nlinarith [sq_sqrt (zero_le_three (α := ℝ)), sqrt_nonneg 3]
  -- `2 cos (π / 6) = L³ - 3L` squares to `3`
  have hm : L ^ 6 - 6 * L ^ 4 + 9 * L ^ 2 - 3 = 0 := by
    have h3 : 2 * cos (π / 6) = L ^ 3 - 3 * L := by
      rw [hL, show π / 6 = 3 * (π / 18) by ring, cos_three_mul]; ring
    linear_combination 4 * sq_cos_pi_div_six - (2 * cos (π / 6) + L ^ 3 - 3 * L) * h3
  have hpos : ∀ i, 0 < ![L * (L ^ 2 - 2), (L ^ 2 - 1) * (L ^ 2 - 2), L ^ 2 * (L ^ 2 - 2),
      L * (L ^ 2 - 1) * (L ^ 2 - 2), (L ^ 2 - 1) ^ 2, L * (L ^ 2 - 1), L ^ 2 - 1] i := by
    intro i; fin_cases i <;> simp [abs_of_pos hL0] <;>
      nlinarith [mul_pos hL0 (by nlinarith : (0 : ℝ) < L ^ 2 - 2)]
  refine Connected.largestEigenvalue_eq_of_pos
    (by simpa using connected_diagramGraph_cartanMatrix valid_E7) hpos ?_
  ext i
  -- at each node this is a polynomial identity in `L`, except at the branch node `3`, where it is
  -- the equation `L⁶ - 6L⁴ + 9L² - 3 = 0`
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, adjMatrix_apply, CartanMatrix.E] <;>
    linarith [hm]

/-- **The index of `E₈` is `2 cos (π / 30)`.** -/
theorem largestEigenvalue_diagramGraph_cartanMatrix_E8 :
    (diagramGraph (CartanMatrix.E 8)).largestEigenvalue = 2 * cos (π / 30) := by
  have hc := sqrt_three_div_two_lt_cos_pi_div (x := 30) (by norm_num)
  set L := 2 * cos (π / 30) with hL
  have hL0 : 0 < L := by linarith [sqrt_nonneg 3]
  have hL3 : 3 < L ^ 2 := by nlinarith [sq_sqrt (zero_le_three (α := ℝ)), sqrt_nonneg 3]
  -- `2 cos (π / 6) = L⁵ - 5L³ + 5L` squares to `3`, and `(L² - 3)` is the spurious factor
  have hm : L ^ 8 - 7 * L ^ 6 + 14 * L ^ 4 - 8 * L ^ 2 + 1 = 0 := by
    -- the quintuple angle formula, through the rescaled Chebyshev polynomial `C₅`
    have h5 : 2 * cos (π / 6) = L ^ 5 - 5 * L ^ 3 + 5 * L := by
      have hC : (Polynomial.Chebyshev.C ℝ 5).eval L = L ^ 5 - 5 * L ^ 3 + 5 * L := by
        -- unfold `C₅` through the recurrence `C (k + 2) = X * C (k + 1) - C k`
        have h3 : Polynomial.Chebyshev.C ℝ 3 = _ := Polynomial.Chebyshev.C_add_two ℝ 1
        have h4 : Polynomial.Chebyshev.C ℝ 4 = _ := Polynomial.Chebyshev.C_add_two ℝ 2
        have h5 : Polynomial.Chebyshev.C ℝ 5 = _ := Polynomial.Chebyshev.C_add_two ℝ 3
        simp [h5, h4, h3, Polynomial.Chebyshev.C_two, Polynomial.Chebyshev.C_one]
        ring
      rw [← hC, hL, Polynomial.Chebyshev.C_two_mul_real_cos]
      push_cast; ring_nf
    have h : (L ^ 2 - 3) * (L ^ 8 - 7 * L ^ 6 + 14 * L ^ 4 - 8 * L ^ 2 + 1) = 0 := by
      linear_combination 4 * sq_cos_pi_div_six -
        (2 * cos (π / 6) + L ^ 5 - 5 * L ^ 3 + 5 * L) * h5
    exact (mul_eq_zero.1 h).resolve_left (by linarith)
  have hU4 : 0 < L ^ 4 - 3 * L ^ 2 + 1 := by nlinarith
  have hU3 : 0 < L ^ 3 - 2 * L := by nlinarith
  have hU2 : 0 < L ^ 2 - 1 := by nlinarith
  have hpos : ∀ i, 0 < ![L * (L ^ 4 - 3 * L ^ 2 + 1), (L ^ 2 - 1) * (L ^ 4 - 3 * L ^ 2 + 1),
      L ^ 2 * (L ^ 4 - 3 * L ^ 2 + 1), L * (L ^ 2 - 1) * (L ^ 4 - 3 * L ^ 2 + 1),
      L * (L ^ 2 - 1) * (L ^ 3 - 2 * L), L * (L ^ 2 - 1) * (L ^ 2 - 1),
      L * (L ^ 2 - 1) * L, L * (L ^ 2 - 1)] i := by
    intro i; fin_cases i <;> simp <;> nlinarith [mul_pos hL0 hU2, mul_pos hL0 hU3, mul_pos hL0 hU4]
  refine Connected.largestEigenvalue_eq_of_pos
    (by simpa using connected_diagramGraph_cartanMatrix valid_E8) hpos ?_
  ext i
  -- at each node this is a polynomial identity in `L`, except at the branch node `3`, where it is
  -- the equation `L⁸ - 7L⁶ + 14L⁴ - 8L² + 1 = 0`
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ, adjMatrix_apply, CartanMatrix.E] <;>
    linarith [hm]

/-! ### Type `D` -/

/-- In the diagram of `Dₙ`, each short leaf is adjacent only to the branch node `2`. -/
private lemma neighborFinset_diagramGraph_D_of_lt_two {n j : ℕ} (hn : 3 ≤ n) (hj : j < 2) :
    (diagramGraph (CartanMatrix.D n)).neighborFinset ⟨j, by omega⟩ = {⟨2, by omega⟩} := by
  ext k
  rw [← cartanMatrix_D]
  simp only [mem_neighborFinset, diagramGraph_D_adj hn, Finset.mem_singleton, Fin.ext_iff]
  omega

/-- In the diagram of `Dₙ`, the branch node `2` is adjacent to the two short leaves and to `3`. -/
private lemma neighborFinset_diagramGraph_D_two {n : ℕ} (hn : 4 ≤ n) :
    (diagramGraph (CartanMatrix.D n)).neighborFinset ⟨2, by omega⟩ =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩} := by
  ext k
  rw [← cartanMatrix_D]
  simp only [mem_neighborFinset, diagramGraph_D_adj (by omega : 3 ≤ n), Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff, true_and]
  omega

/-- In the diagram of `Dₙ`, an inner node `j` of the long arm is adjacent to `j - 1` and `j + 1`. -/
private lemma neighborFinset_diagramGraph_D_of_inner {n j : ℕ} (hj : 3 ≤ j) (hjn : j + 1 < n) :
    (diagramGraph (CartanMatrix.D n)).neighborFinset ⟨j, by omega⟩ =
      {⟨j - 1, by omega⟩, ⟨j + 1, hjn⟩} := by
  ext k
  rw [← cartanMatrix_D]
  simp only [mem_neighborFinset, diagramGraph_D_adj (by omega : 3 ≤ n), Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

/-- In the diagram of `D_{j+1}`, the end `j` of the long arm is adjacent only to `j - 1`. -/
private lemma neighborFinset_diagramGraph_D_last {j : ℕ} (hj : 3 ≤ j) :
    (diagramGraph (CartanMatrix.D (j + 1))).neighborFinset ⟨j, by omega⟩ = {⟨j - 1, by omega⟩} := by
  ext k
  rw [← cartanMatrix_D]
  simp only [mem_neighborFinset, diagramGraph_D_adj (by omega : 3 ≤ j + 1),
    Finset.mem_singleton, Fin.ext_iff]
  omega

/-- The positive eigenvector of `Dₙ` for `λ = 2 cos θ`, `θ = π / (2n - 2)`: it is `1 / 2` on the
two short leaves and `sin ((n - j) θ)` at the node `j` of the long arm. -/
private lemma adjMatrix_D_mulVec_eigenvector {n : ℕ} (hn : 4 ≤ n) {θ : ℝ}
    (hθn : ((n : ℝ) - 1) * θ = π / 2) :
    (diagramGraph (CartanMatrix.D n)).adjMatrix ℝ *ᵥ
        (fun j : Fin n ↦ if (j : ℕ) < 2 then 1 / 2 else sin (((n : ℝ) - j) * θ)) =
      (2 * cos θ) • fun j : Fin n ↦ if (j : ℕ) < 2 then 1 / 2 else sin (((n : ℝ) - j) * θ) := by
  -- `(n - 2) θ` and `(n - 3) θ` are complementary to `θ` and `2θ`
  have hc : sin (((n : ℝ) - 2) * θ) = cos θ := by
    rw [← sin_pi_div_two_sub, ← hθn]; ring_nf
  have hc2 : sin (((n : ℝ) - 3) * θ) = cos (2 * θ) := by
    rw [← sin_pi_div_two_sub, ← hθn]; ring_nf
  ext ⟨j, hj⟩
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  rcases (by omega : j < 2 ∨ j = 2 ∨ (3 ≤ j ∧ j + 1 < n) ∨ j + 1 = n) with h | rfl | h | h
  · -- a short leaf: `sin ((n - 2) θ) = cos θ`
    rw [neighborFinset_diagramGraph_D_of_lt_two (by omega) h, Finset.sum_singleton]
    simp [hc, (by omega : j ≤ 1)]
    ring
  · -- the branch node: `1 / 2 + 1 / 2 + cos (2θ) = 2 cos θ · cos θ`
    rw [neighborFinset_diagramGraph_D_two hn, Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    simp [hc, hc2, cos_two_mul]
    ring
  · -- an inner node of the long arm: `sin (a + θ) + sin (a - θ) = 2 cos θ sin a`
    rw [neighborFinset_diagramGraph_D_of_inner h.1 h.2,
      Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega)]
    dsimp only
    simp only [show ¬ j - 1 < 2 by omega, show ¬ j + 1 < 2 by omega, show ¬ j < 2 by omega,
      ↓reduceIte]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    rw [show ((n : ℝ) - (j - 1)) * θ = ((n : ℝ) - j) * θ + θ by ring,
      show ((n : ℝ) - (j + 1)) * θ = ((n : ℝ) - j) * θ - θ by ring, sin_add, sin_sub]
    ring
  · -- the end of the long arm: `sin (2θ) = 2 cos θ sin θ`
    obtain rfl : n = j + 1 := h.symm
    rw [neighborFinset_diagramGraph_D_last (by omega), Finset.sum_singleton]
    dsimp only
    simp only [show ¬ j - 1 < 2 by omega, show ¬ j < 2 by omega, ↓reduceIte]
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    rw [show ((j : ℝ) + 1 - (j - 1)) * θ = 2 * θ by ring, show ((j : ℝ) + 1 - j) * θ = θ by ring,
      sin_two_mul]
    ring

/-- **The index of `Dₙ` is `2 cos (π / (2n - 2))`** for `n ≥ 4`. -/
theorem largestEigenvalue_diagramGraph_cartanMatrix_D {n : ℕ} (hn : 4 ≤ n) [Nonempty (Fin n)] :
    (diagramGraph (CartanMatrix.D n)).largestEigenvalue = 2 * cos (π / (2 * ((n : ℝ) - 1))) := by
  set θ := π / (2 * ((n : ℝ) - 1)) with hθ
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 < θ := div_pos pi_pos (by linarith)
  have hθn : ((n : ℝ) - 1) * θ = π / 2 := by
    rw [hθ]; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]
  -- the entries `sin ((n - j) θ)`, `2 ≤ j < n`, have `0 < (n - j) θ < (n - 1) θ = π / 2`
  have hpos : ∀ j : Fin n, 0 < if (j : ℕ) < 2 then 1 / 2 else sin (((n : ℝ) - j) * θ) := by
    intro j
    split_ifs with hj
    · norm_num
    · have hj1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
      exact sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith [pi_pos, hj2])
  exact Connected.largestEigenvalue_eq_of_pos
    (by simpa using connected_diagramGraph_cartanMatrix (valid_D.2 hn)) hpos
    (adjMatrix_D_mulVec_eigenvector hn hθn)

/-! ### All simply-laced types -/

/-- **The index of a Dynkin diagram.** The largest adjacency eigenvalue of the diagram of a valid
simply-laced Dynkin type `t` is `2 cos (π / h)`, where `h` is the Coxeter number of `t`. -/
theorem largestEigenvalue_diagramGraph_cartanMatrix {t : DynkinType} (ht : t.Valid)
    (hs : t.IsSimplyLaced) [Nonempty (Fin t.rank)] :
    (diagramGraph t.cartanMatrix).largestEigenvalue = 2 * cos (π / t.coxeterNumber) := by
  cases t with
  | A n =>
    have : Nonempty (Fin n) := ‹Nonempty (Fin (A n).rank)›
    rw [coxeterNumber_A, Nat.cast_add_one]
    -- the diagram of `Aₙ` is the path graph, up to the choice of decidability instance
    convert largestEigenvalue_pathGraph n using 3
    · exact rank_A n
    · exact heq_of_eq ((congrArg diagramGraph (cartanMatrix_A n)).trans
        (diagramGraph_cartanMatrix_A n))
  | D n =>
    have hn := valid_D.1 ht
    have : Nonempty (Fin n) := ‹Nonempty (Fin (D n).rank)›
    rw [cartanMatrix_D, coxeterNumber_D, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    exact largestEigenvalue_diagramGraph_cartanMatrix_D hn
  | E6 => simpa using largestEigenvalue_diagramGraph_cartanMatrix_E6
  | E7 => simpa using largestEigenvalue_diagramGraph_cartanMatrix_E7
  | E8 => simpa using largestEigenvalue_diagramGraph_cartanMatrix_E8
  | B n | C n | F4 | G2 => simp at hs

/-- **Simply-laced Dynkin diagrams have distinct adjacency spectra**: the diagrams of distinct
valid simply-laced Dynkin types are not cospectral. The index alone does not tell them apart,
since `A₁₁` and `E₆` both have Coxeter number `12`; the spectrum also records the rank. -/
theorem injOn_adjSpectrum_diagramGraph_cartanMatrix :
    {t : DynkinType | t.Valid ∧ t.IsSimplyLaced}.InjOn
      fun t ↦ (diagramGraph t.cartanMatrix).adjSpectrum := by
  rintro t ⟨ht, hs⟩ t' ⟨ht', hs'⟩ h
  have : Nonempty (Fin t.rank) := ⟨⟨0, rank_pos ht⟩⟩
  have : Nonempty (Fin t'.rank) := ⟨⟨0, rank_pos ht'⟩⟩
  refine injOn_rank_coxeterNumber ⟨ht, hs⟩ ⟨ht', hs'⟩ (Prod.ext ?_ ?_)
  · simpa using congrArg Multiset.card h
  · have hθ := largestEigenvalue_eq_of_adjSpectrum_eq h
    rw [largestEigenvalue_diagramGraph_cartanMatrix ht hs,
      largestEigenvalue_diagramGraph_cartanMatrix ht' hs'] at hθ
    -- `π / h` lies in `[0, π]`, where `cos` is injective
    have hmem {s : DynkinType} (hs : s.Valid) : π / s.coxeterNumber ∈ Set.Icc 0 π :=
      ⟨by positivity, div_le_self pi_pos.le (by exact_mod_cast coxeterNumber_pos hs)⟩
    have := injOn_cos (hmem ht) (hmem ht') (by linarith)
    simpa [div_eq_mul_inv, pi_ne_zero] using this

end TauCeti.DynkinType
