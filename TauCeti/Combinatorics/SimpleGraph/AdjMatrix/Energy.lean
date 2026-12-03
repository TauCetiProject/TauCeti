/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# The energy of a graph

`SimpleGraph.energy` is the sum `E = ∑ |θᵢ|` of the absolute values of the adjacency eigenvalues
of a finite simple graph. With `n` vertices and `m` edges:

* `SimpleGraph.two_mul_sqrt_le_energy`: `2√m ≤ E`;
* `SimpleGraph.energy_le_sqrt`: `E ≤ √(2mn)`;
* `SimpleGraph.sqrt_det_le_energy`: `√(2m + n(n-1)|det A|^{2/n}) ≤ E`;
* `SimpleGraph.energy_bounds`: the three bounds together;
* `SimpleGraph.energy_eq_two_mul_of_rat`: a rational energy is an even integer.

All the bounds start from `E² = 2m + ∑_{i ≠ j} |θᵢθⱼ|` (`SimpleGraph.sq_energy`), which combines
`∑ θᵢ² = 2m` with the expansion of a squared sum. The off-diagonal sum is at least
`|∑_{i ≠ j} θᵢθⱼ| = |(∑ θᵢ)² - ∑ θᵢ²| = 2m`, and at least `n(n-1)` times the geometric mean
`|det A|^{2/n}` of its terms by the AM–GM inequality. The upper bound is Cauchy–Schwarz. For
integrality, `E` is twice the sum of the positive parts of the eigenvalues
(`SimpleGraph.energy_eq_two_mul_sum_posPart`), each eigenvalue is a root of the monic integer
characteristic polynomial (`SimpleGraph.isIntegral_adjEigenvalues`), and a rational number
integral over `ℤ` is an integer.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Exercise 3.10, p. 65.
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Proposition 9.2.2, p. 270.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Universitext, Springer (2014), Theorem 3.27,
  p. 40.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **energy** of a graph: the sum of the absolute values of its adjacency eigenvalues. -/
noncomputable def energy : ℝ :=
  ∑ i, |G.adjEigenvalues i|

theorem energy_def : G.energy = ∑ i, |G.adjEigenvalues i| := by
  rw [energy]

theorem energy_nonneg : 0 ≤ G.energy := by
  rw [energy_def]
  exact sum_nonneg fun i _ ↦ abs_nonneg _

/-- The energy vanishes exactly when the graph has no edges. -/
@[simp]
theorem energy_eq_zero_iff : G.energy = 0 ↔ G = ⊥ := by
  rw [energy_def, sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (G.adjEigenvalues i))]
  simpa only [mem_univ, forall_const, abs_eq_zero, funext_iff, Pi.zero_apply] using
    G.adjEigenvalues_eq_zero_iff

/-- The energy of the edgeless graph is zero. -/
@[simp]
theorem energy_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).energy = 0 :=
  (energy_eq_zero_iff _).mpr rfl

/-- The square of the energy is twice the number of edges plus the sum of `|θᵢθⱼ|` over the
pairs of distinct indices. -/
theorem sq_energy :
    G.energy ^ 2 = 2 * #G.edgeFinset + ∑ p ∈ univ.offDiag,
      |G.adjEigenvalues p.1 * G.adjEigenvalues p.2| := by
  simp only [energy_def, sq_sum_eq_sum_sq_add_sum_offDiag, sq_abs, abs_mul,
    sum_adjEigenvalues_sq]

/-- The energy is twice the sum of the positive parts of the adjacency eigenvalues, since the
eigenvalues sum to zero. -/
theorem energy_eq_two_mul_sum_posPart : G.energy = 2 * ∑ i, (G.adjEigenvalues i)⁺ := by
  have h : ∑ i, (G.adjEigenvalues i)⁺ - ∑ i, (G.adjEigenvalues i)⁻ = 0 := by
    rw [← sum_sub_distrib]
    simp_rw [posPart_sub_negPart]
    exact G.sum_adjEigenvalues
  rw [sub_eq_zero] at h
  rw [energy_def, ← sum_congr rfl fun i _ ↦ posPart_add_negPart (G.adjEigenvalues i),
    sum_add_distrib, ← h, two_mul]

/-- The absolute value of the determinant of the adjacency matrix is the product of the absolute
values of the adjacency eigenvalues. -/
theorem abs_det_adjMatrix : |(G.adjMatrix ℝ).det| = ∏ i, |G.adjEigenvalues i| := by
  rw [(G.isHermitian_adjMatrix ℝ).det_eq_prod_eigenvalues₀, abs_prod, adjEigenvalues_def]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Every adjacency eigenvalue is integral over `ℤ`: it is a root of the monic integer
characteristic polynomial of the adjacency matrix. -/
theorem isIntegral_adjEigenvalues (i : Fin (Fintype.card V)) :
    IsIntegral ℤ (G.adjEigenvalues i) := by
  refine ⟨(G.adjMatrix ℤ).charpoly, (G.adjMatrix ℤ).charpoly_monic, ?_⟩
  rw [← aeval_def, aeval_def, eval₂_eq_eval_map, ← charpoly_map, adjMatrix_map,
    (G.isHermitian_adjMatrix ℝ).charpoly_eq_prod_eigenvalues₀, eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp [adjEigenvalues_def])

/-- **The lower bound** `2√m ≤ E`. -/
theorem two_mul_sqrt_le_energy : 2 * √(#G.edgeFinset) ≤ G.energy := by
  have h := G.sq_energy
  have hsq := sq_sum_eq_sum_sq_add_sum_offDiag univ G.adjEigenvalues
  rw [sum_adjEigenvalues, sum_adjEigenvalues_sq] at hsq
  have hS : 2 * (#G.edgeFinset : ℝ) ≤ ∑ p ∈ univ.offDiag,
      |G.adjEigenvalues p.1 * G.adjEigenvalues p.2| :=
    (le_of_eq (by linarith)).trans ((neg_le_abs _).trans (abs_sum_le_sum_abs _ _))
  rw [← Real.sqrt_sq G.energy_nonneg, ← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **The upper bound** `E ≤ √(2mn)`, by Cauchy–Schwarz. -/
theorem energy_le_sqrt : G.energy ≤ √(2 * #G.edgeFinset * Fintype.card V) := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i ↦ |G.adjEigenvalues i|)
  simp only [sq_abs, sum_adjEigenvalues_sq, card_univ, Fintype.card_fin] at h
  rw [← Real.sqrt_sq G.energy_nonneg, energy_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The off-diagonal sum of `|θᵢθⱼ|` is at least `n(n-1)` times `|det A|^{2/n}`, by the AM–GM
inequality on its `n(n-1)` terms. -/
theorem card_mul_abs_det_rpow_le_sum_offDiag :
    Fintype.card V * (Fintype.card V - 1) * |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / Fintype.card V) ≤
      ∑ p ∈ univ.offDiag, |G.adjEigenvalues p.1 * G.adjEigenvalues p.2| := by
  have hS : 0 ≤ ∑ p ∈ univ.offDiag, |G.adjEigenvalues p.1 * G.adjEigenvalues p.2| :=
    sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hn | hn
  · have h0 : (Fintype.card V : ℝ) * (Fintype.card V - 1) = 0 := by
      obtain h | h : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
      all_goals simp [h]
    rwa [h0, zero_mul]
  have hN : (#(univ : Finset (Fin (Fintype.card V))).offDiag : ℝ) =
      Fintype.card V * (Fintype.card V - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self _),
      Nat.cast_mul]
    ring
  have hn₁ : (1 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hNpos : (0 : ℝ) < Fintype.card V * (Fintype.card V - 1) := by nlinarith
  have h₁ : ∏ p ∈ univ.offDiag, |G.adjEigenvalues p.1| =
      (∏ i, |G.adjEigenvalues i|) ^ (Fintype.card V - 1) := by
    simpa using prod_offDiag_fst univ fun i ↦ |G.adjEigenvalues i|
  have h₂ : ∏ p ∈ univ.offDiag, |G.adjEigenvalues p.2| =
      (∏ i, |G.adjEigenvalues i|) ^ (Fintype.card V - 1) := by
    simpa using prod_offDiag_snd univ fun i ↦ |G.adjEigenvalues i|
  have hprod : ∏ p ∈ univ.offDiag, |G.adjEigenvalues p.1 * G.adjEigenvalues p.2| =
      |(G.adjMatrix ℝ).det| ^ (2 * (Fintype.card V - 1)) := by
    simp only [abs_mul]
    rw [prod_mul_distrib, h₁, h₂, ← pow_add, ← two_mul, G.abs_det_adjMatrix]
  have hamgm := Real.geom_mean_le_arith_mean univ.offDiag (fun _ ↦ 1)
    (fun p ↦ |G.adjEigenvalues p.1 * G.adjEigenvalues p.2|) (fun _ _ ↦ zero_le_one)
    (by simp only [sum_const, nsmul_eq_mul, mul_one, hN]; exact hNpos) fun _ _ ↦ abs_nonneg _
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hN, hprod] at hamgm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)] at hamgm
  rw [mul_comm, ← le_div_iff₀ hNpos]
  convert hamgm using 2
  push_cast [Nat.cast_sub (one_le_two.trans hn)]
  field_simp

/-- **The determinant bound** `√(2m + n(n-1)|det A|^{2/n}) ≤ E`. -/
theorem sqrt_det_le_energy :
    √(2 * #G.edgeFinset + Fintype.card V * (Fintype.card V - 1) *
      |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / Fintype.card V)) ≤ G.energy := by
  rw [← Real.sqrt_sq G.energy_nonneg, G.sq_energy]
  exact Real.sqrt_le_sqrt (by linarith [G.card_mul_abs_det_rpow_le_sum_offDiag])

/-- **Energy bounds.** `2√m ≤ E ≤ √(2mn)` and `E ≥ √(2m + n(n-1)|det A|^{2/n})`. -/
theorem energy_bounds :
    2 * √(#G.edgeFinset) ≤ G.energy ∧
      G.energy ≤ √(2 * #G.edgeFinset * Fintype.card V) ∧
      √(2 * #G.edgeFinset + Fintype.card V * (Fintype.card V - 1) *
          |(G.adjMatrix ℝ).det| ^ ((2 : ℝ) / Fintype.card V)) ≤ G.energy :=
  ⟨G.two_mul_sqrt_le_energy, G.energy_le_sqrt, G.sqrt_det_le_energy⟩

/-- **Rational energy is an even integer.** -/
theorem energy_eq_two_mul_of_rat (h : ∃ q : ℚ, G.energy = q) : ∃ k : ℕ, G.energy = 2 * k := by
  obtain ⟨q, hq⟩ := h
  have hE := G.energy_eq_two_mul_sum_posPart
  set S := ∑ i, (G.adjEigenvalues i)⁺
  have hSint : IsIntegral ℤ S := IsIntegral.sum _ fun i _ ↦ by
    rw [posPart_eq_ite]
    split_ifs
    · exact G.isIntegral_adjEigenvalues i
    · exact isIntegral_zero
  have hSq : S = ((q / 2 : ℚ) : ℝ) := by push_cast; linarith
  rw [hSq] at hSint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective (x := q / 2)).mp hSint)
  have hS : S = y := by rw [hSq, ← hy]; simp
  have hy0 : (0 : ℝ) ≤ y := hS ▸ sum_nonneg fun i _ ↦ posPart_nonneg _
  exact ⟨y.toNat, by rw [hE, hS, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast hy0)]⟩

end SimpleGraph
