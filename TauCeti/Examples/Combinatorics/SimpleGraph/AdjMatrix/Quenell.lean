/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Prod
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Quenell
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.Spectrum.BoxProd
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Complement
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Hamming
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Sum

/-!
# Quenell's bound and the Alon–Boppana bound on small graphs

Quenell's bound `SimpleGraph.lt_adjEigenvalues_of_le_diam` says that if every vertex has degree at
least `k` and the diameter `D` is at least `4`, then `θ₂ > 2 √(k - 1) cos (π / (⌊D / 2⌋ + 1))`.
This file evaluates it on two graphs and compares it with the true value of `θ₂`.

* The `4`-dimensional cube `Q₄` is `4`-regular with diameter `4` and `θ₂ = 2`
  (`SimpleGraph.secondAdjEigenvalue_hypercube`). The bound reads `2 √3 cos (π / 3) = √3 < θ₂`.
* The prism `C₁₀ □ K₂` over the `10`-cycle is `3`-regular with diameter `6` and
  `θ₂ = 1 + 2 cos (π / 5) = (3 + √5) / 2 ≈ 2.62`. The bound reads `2 √2 cos (π / 4) = 2 < θ₂`.

The Alon–Boppana bound `SimpleGraph.alon_boppana` gives `θ₂ ≥ 2 √(d - 1) - ε` only for `d`-regular
graphs with enough vertices; the threshold depends on `d` and `ε`.

* The complete graph `K_(d + 1)` is `d`-regular with `θ₂ = -1`, so no bound of this form holds for
  all `d`-regular graphs.
* Two disjoint copies of `K₄` are `3`-regular and disconnected, so the degree `3` occurs twice and
  `θ₂ = 3 ≥ 2 √2`.

## References

* G. T. Quenell, *Eigenvalue comparisons in graph theory*, Pacific J. Math. 176 (1996),
  no. 2, 443–461, Theorem 6.2.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Proposition 4.1.1, p. 67 (the Alon–Boppana bound).
-/

public section

open SimpleGraph Real

namespace TauCeti.QuenellExample

/-! ### The `4`-dimensional cube -/

-- `Q₄` is `4`-regular with diameter `4`.
example : (hypercube 4).IsRegularOfDegree 4 ∧ (hypercube 4).diam = 4 :=
  ⟨by simpa using hammingGraph_isRegularOfDegree 4 Bool, hammingGraph_diam⟩

-- `θ₂(Q₄) = 2`.
example : (hypercube 4).secondAdjEigenvalue = 2 := by
  rw [secondAdjEigenvalue_hypercube four_ne_zero]
  norm_num

-- Quenell's bound for `m = 2` on `Q₄`: `θ₂ > 2 √3 cos (π / 3) = √3`.
example : √3 < (hypercube 4).secondAdjEigenvalue := by
  have hdeg (v : Fin 4 → Bool) : 4 ≤ (hypercube 4).degree v := by
    simp [hammingGraph_isRegularOfDegree 4 Bool v]
  have h := lt_adjEigenvalues_of_le_diam (hypercube 4) hdeg ⟨1, by simp⟩ le_rfl (by simp)
  rw [hammingGraph_diam, ← secondAdjEigenvalue_eq] at h
  refine lt_of_eq_of_lt ?_ h
  norm_num
  ring

/-! ### The prism over the `10`-cycle -/

/-- The prism `C₁₀ □ K₂` over the `10`-cycle is `3`-regular. -/
theorem isRegularOfDegree_prism :
    (cycleGraph 10 □ (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree 3 := by
  have htop : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using IsRegularOfDegree.top (V := Fin 2)
  exact (isRegularOfDegree_cycleGraph (by norm_num)).boxProd htop

/-- The prism `C₁₀ □ K₂` over the `10`-cycle has diameter `5 + 1 = 6`. -/
theorem diam_prism : (cycleGraph 10 □ (⊤ : SimpleGraph (Fin 2))).diam = 6 := by
  rw [diam_boxProd (connected_iff_ediam_ne_top.1 connected_cycleGraph)
    (connected_iff_ediam_ne_top.1 connected_top), diam_cycleGraph, diam_top]

/-- On the `10`-cycle, `cos (2 π j / 10) ≤ cos (π / 5)` for `0 < j < 10`: after `j = 0`, the
largest value is attained at `j = 1` and `j = 9`. -/
private theorem cos_two_pi_mul_div_ten_le {j : ℕ} (hj0 : j ≠ 0) (hj : j < 10) :
    cos (2 * π * j / 10) ≤ cos (π / 5) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj0
  have hj9 : (j : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ hj
  rcases le_or_gt j 5 with hj5 | hj5
  · have hj5' : (j : ℝ) ≤ 5 := by exact_mod_cast hj5
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])
  · -- Reflect `j` to `10 - j`, between `1` and `4`.
    have hj6 : (6 : ℝ) ≤ j := by exact_mod_cast hj5
    rw [← cos_two_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])

-- `θ₂` of the prism over the `10`-cycle is `1 + 2 cos (π / 5)`: the spectrum is
-- `2 cos (2 π j / 10) ± 1` for `j < 10`, and only `θ₁ = 3` (at `j = 0`) exceeds the value at
-- `j = 1`.
example : (cycleGraph 10 □ (⊤ : SimpleGraph (Fin 2))).secondAdjEigenvalue =
    1 + 2 * cos (π / 5) := by
  set P := cycleGraph 10 □ (⊤ : SimpleGraph (Fin 2))
  have hmem {θ : ℝ} : θ ∈ P.adjSpectrum ↔
      (∃ j : ℕ, j < 10 ∧ 2 * cos (2 * π * j / 10) + 1 = θ) ∨
        ∃ j : ℕ, j < 10 ∧ 2 * cos (2 * π * j / 10) - 1 = θ := by
    simp only [P, adjSpectrum_boxProd_top, adjSpectrum_cycleGraph (by norm_num : 3 ≤ 10),
      Multiset.map_map, Function.comp_def, Multiset.mem_add, Multiset.mem_nsmul,
      Multiset.mem_map, Multiset.mem_range, Fintype.card_fin]
    norm_num
  -- `isRegularOfDegree_prism` and `IsRegularOfDegree.largestEigenvalue_eq` see different
  -- instances of local finiteness of `P`; counting the neighbours with `Nat.card` identifies them.
  have hθ₁ : P.largestEigenvalue = 3 := by
    rw [IsRegularOfDegree.largestEigenvalue_eq (k := 3) fun v ↦ by
      have h := isRegularOfDegree_prism v
      rw [← card_neighborSet_eq_degree, Fintype.card_eq_nat_card] at h ⊢
      exact h]
    norm_num
  have hcos : cos (π / 5) < 1 := by
    rw [cos_pi_div_five]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), sqrt_nonneg 5]
  have hcos0 : 0 < cos (π / 5) := by
    rw [cos_pi_div_five]
    positivity
  refine le_antisymm ?_ ?_
  · -- `θ₂ < θ₁ = 3` as the prism is connected, and the values below `3` are at most
    -- `1 + 2 cos (π / 5)`.
    have hcard : 2 ≤ Fintype.card (Fin 10 × Fin 2) := by simp
    have hlt := (connected_cycleGraph.boxProd connected_top
      ).secondAdjEigenvalue_lt_largestEigenvalue (G := P) hcard
    rw [hθ₁] at hlt
    rcases hmem.1 (Multiset.mem_of_mem_erase (P.secondAdjEigenvalue_mem_erase_adjSpectrum hcard))
      with ⟨j, hj, hθ⟩ | ⟨j, hj, hθ⟩ <;> rw [← hθ] at hlt ⊢
    · rcases eq_or_ne j 0 with rfl | hj0
      · norm_num at hlt
      · linarith [cos_two_pi_mul_div_ten_le hj0 hj]
    · linarith [cos_le_one (2 * π * j / 10)]
  · -- The value at `j = 1` is not `θ₁`, so it survives the removal of one copy of `θ₁`.
    refine P.le_secondAdjEigenvalue_of_mem_erase_adjSpectrum
      ((Multiset.mem_erase_of_ne (by rw [hθ₁]; linarith)).2 (hmem.2 (.inl ⟨1, by norm_num, ?_⟩)))
    rw [show 2 * π * ((1 : ℕ) : ℝ) / 10 = π / 5 by push_cast; ring]
    ring

-- Quenell's bound for `m = 2` on the prism over the `10`-cycle: `θ₂ > 2 √2 cos (π / 4) = 2`.
example : 2 < (cycleGraph 10 □ (⊤ : SimpleGraph (Fin 2))).secondAdjEigenvalue := by
  -- The degree bound is proved against the instance of local finiteness that Quenell's bound
  -- sees, through the instance-free `Nat.card` of the neighbour set.
  have h := lt_adjEigenvalues_of_le_diam _ (k := 3) (fun v ↦ by
      have h := isRegularOfDegree_prism v
      rw [← card_neighborSet_eq_degree, Fintype.card_eq_nat_card] at h ⊢
      exact h.ge) ⟨1, by simp⟩ le_rfl (by rw [diam_prism]; norm_num)
  rw [diam_prism, ← secondAdjEigenvalue_eq] at h
  norm_num at h
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-! ### Checks of the Alon–Boppana bound -/

-- The complete graph `K_(d + 1)`, `d ≥ 1`, is `d`-regular with `θ₂ = -1`.
example {d : ℕ} (hd : 1 ≤ d) : (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d ∧
    (⊤ : SimpleGraph (Fin (d + 1))).secondAdjEigenvalue = -1 := by
  refine ⟨by simpa using IsRegularOfDegree.top (V := Fin (d + 1)), ?_⟩
  rw [secondAdjEigenvalue_eq _ (by simp; omega)]
  exact adjEigenvalues_top_of_ne_zero one_ne_zero

-- Two disjoint copies of `K₄` have `θ₂ = 3 ≥ 2 √2`: the degree `3` occurs twice in the spectrum.
example [DecidableRel ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).Adj] :
    ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).secondAdjEigenvalue = 3 ∧
      2 * √((3 : ℝ) - 1) ≤ 3 := by
  have hspec : ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).adjSpectrum =
      (3 ::ₘ Multiset.replicate 3 (-1)) + (3 ::ₘ Multiset.replicate 3 (-1)) := by
    rw [adjSpectrum_sum, adjSpectrum_top]
    norm_num
  have hle {θ : ℝ} (h : θ ∈ ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).adjSpectrum) :
      θ ≤ 3 := by
    rw [hspec] at h
    simp only [Multiset.mem_add, Multiset.mem_cons, Multiset.mem_replicate] at h
    rcases h with (rfl | ⟨-, rfl⟩) | (rfl | ⟨-, rfl⟩) <;> norm_num
  have hθ₁ : ((⊤ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).largestEigenvalue = 3 :=
    le_antisymm (hle (largestEigenvalue_mem_adjSpectrum _))
      (le_largestEigenvalue_of_mem_adjSpectrum _ (by simp [hspec]))
  refine ⟨le_antisymm ((secondAdjEigenvalue_le_largestEigenvalue _).trans_eq hθ₁)
    (le_secondAdjEigenvalue_of_mem_erase_adjSpectrum _ ?_), ?_⟩
  · rw [hθ₁, hspec, Multiset.cons_add, Multiset.erase_cons_head]
    simp
  · nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 - 1 by norm_num), sqrt_nonneg ((3 : ℝ) - 1)]

end TauCeti.QuenellExample
