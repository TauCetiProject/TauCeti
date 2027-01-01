/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
public import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Basic

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.RootsOfUnity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Regular
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Sandwich
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.Symmetry
import TauCeti.Combinatorics.SimpleGraph.LovaszTheta.ThreeForms
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The Lovász theta function of odd cycles

For odd `n ≥ 3`, the Lovász theta function of the cycle `Cₙ = SimpleGraph.cycleGraph n` is

`ϑ(Cₙ) = n cos (π / n) / (1 + cos (π / n))`.

For `n = 5` this is `√5`, the value that with the strong square of the pentagon determines the
Shannon capacity of `C₅`; for `n = 3` it is `ϑ(K₃) = 1`. Both hypotheses are needed: `C₄` is
bipartite with `ϑ(C₄) = 2`, while the formula gives `4 cos (π / 4) / (1 + cos (π / 4)) < 2`;
and `cycleGraph 1` is a single vertex with `ϑ = 1`, while the formula gives `0` through
division by `1 + cos π = 0`.

## Main results

* `SimpleGraph.lovaszTheta_cycleGraph`: `ϑ(Cₙ) = n cos (π / n) / (1 + cos (π / n))` for odd
  `n ≥ 3`.
* `SimpleGraph.lovaszTheta_cycleGraph_five`: `ϑ(C₅) = √5`.
* `SimpleGraph.lovaszTheta_compl_cycleGraph`: `ϑ(Cₙᶜ) = (1 + cos (π / n)) / cos (π / n)` for odd
  `n ≥ 3`.
* `SimpleGraph.lovaszTheta_cycleGraph_mul_two_sub_smallestEigenvalue`: every cycle `Cₙ`, `n ≥ 3`,
  odd or even, attains the ratio bound `SimpleGraph.lovaszTheta_mul_le`.

## Implementation notes

Write `c = cos (π / n)` and, for `0 ≤ k < n`, `Cₖ` and `Sₖ` for the vectors
`v ↦ cos (2π k v / n)` and `v ↦ sin (2π k v / n)` on the vertices.

* *Upper bound* (Knuth, (22.14)–(22.17)). The matrix `A = J + x · adj` with
  `x = -n / (2 (1 + c))` equals `1` at the nonadjacent pairs. By the discrete orthogonality of
  cosines, `(1 + c) (t • 1 - A) = ∑_{0 < k < n} (c + cos (2π k / n)) (Cₖ Cₖᵀ + Sₖ Sₖᵀ)` for
  `t = n c / (1 + c)`; this is the spectral decomposition of the circulant `t • 1 - A`. For odd
  `n` every `cos (2π k / n)` is at least `-c`, so `t • 1 - A` is positive semidefinite and
  `ϑ(Cₙ) ≤ t` by the eigenvalue form of `ϑ`.
* *Lower bound* (Knuth, (22.2)–(22.5)). With `n = 2m + 1`, the Gram matrix `c J + Cₘ Cₘᵀ + Sₘ Sₘᵀ`
  of the vectors `(√c, cos (2π m v / n), sin (2π m v / n))` has entries
  `c + cos (2π m (u - v) / n)`, which vanish on the edges since `2π m / n = π - π / n`. It has
  trace `n (1 + c)` and, since `∑ v, Cₘ v = ∑ v, Sₘ v = 0`, entry sum `n² c`; normalized to trace
  `1` it is admissible in the semidefinite form of `ϑ` with value `t`.

## References

* D. E. Knuth, *The sandwich theorem*, Electron. J. Combin. 1 (1994), #A1, §22, (22.2)–(22.17),
  pp. 24–27, where (22.12) is the value on the complement.
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979), 1–7.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

variable {n : ℕ}

/-- The **spectral identity** behind the upper bound: for `c = cos (π / n)`, the sum
`∑_{k < n} (c + cos (2π k / n)) cos (2π k (i - j) / n)` is `n c` on the diagonal, `n / 2` at the
edges of `Cₙ`, and `0` elsewhere. -/
private theorem sum_cos_add_cos_mul (h₃ : 3 ≤ n) (i j : Fin n) :
    ∑ k ∈ range n, (cos (π / n) + cos (2 * π * k / n)) *
        (cos (2 * π * k * i / n) * cos (2 * π * k * j / n) +
          sin (2 * π * k * i / n) * sin (2 * π * k * j / n)) =
      (if i = j then n * cos (π / n) else 0) +
        if (cycleGraph n).Adj i j then (n : ℝ) / 2 else 0 := by
  set d : ℤ := (i : ℤ) - j with hd
  -- Each term is a combination of the cosines `cos (2π k e / n)` with `e = d, d + 1, d - 1`.
  have hterm (k : ℕ) : (cos (π / n) + cos (2 * π * k / n)) *
      (cos (2 * π * k * i / n) * cos (2 * π * k * j / n) +
        sin (2 * π * k * i / n) * sin (2 * π * k * j / n)) =
      cos (π / n) * cos (2 * π * k * d / n) + cos (2 * π * k * ((d + 1 : ℤ) : ℝ) / n) / 2 +
        cos (2 * π * k * ((d - 1 : ℤ) : ℝ) / n) / 2 := by
    rw [show 2 * π * k * (d : ℝ) / n = 2 * π * k * i / n - 2 * π * k * j / n by
        rw [hd]; push_cast; ring,
      show 2 * π * k * ((d + 1 : ℤ) : ℝ) / n =
        2 * π * k * i / n - 2 * π * k * j / n + 2 * π * k / n by rw [hd]; push_cast; ring,
      show 2 * π * k * ((d - 1 : ℤ) : ℝ) / n =
        2 * π * k * i / n - 2 * π * k * j / n - 2 * π * k / n by rw [hd]; push_cast; ring]
    simp only [cos_add, cos_sub, sin_sub]
    ring
  rw [sum_congr rfl fun k _ ↦ hterm k, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div,
    ← sum_div, sum_range_cos_two_pi_mul_mul_div, sum_range_cos_two_pi_mul_mul_div,
    sum_range_cos_two_pi_mul_mul_div]
  -- Each divisibility condition is a linear condition on the values of `i` and `j`: an integer
  -- `e` with `|e| ≤ n` is divisible by `n` exactly when it is `-n`, `0` or `n`.
  have hdvd {e : ℤ} (h₁ : -n ≤ e) (h₂ : e ≤ n) : (n : ℤ) ∣ e ↔ e = -n ∨ e = 0 ∨ e = n := by
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> simp⟩
    rcases h₁.lt_or_eq, h₂.lt_or_eq with ⟨h₁ | h₁, h₂ | h₂⟩
    · exact Or.inr (Or.inl (Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 ⟨h₁, h₂⟩)))
    all_goals omega
  have := i.isLt
  have := j.isLt
  simp only [hdvd (e := d) (by omega) (by omega), hdvd (e := d + 1) (by omega) (by omega),
    hdvd (e := d - 1) (by omega) (by omega),
    TauCeti.cycleGraph_adj_iff_val (show n ≠ 1 by omega), Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | ring

/-- **The upper bound for odd cycles.** For odd `n ≥ 3`,
`ϑ(Cₙ) ≤ n cos (π / n) / (1 + cos (π / n))`, certified by the circulant `A = J + x · adj` with
`x = -n / (2 (1 + cos (π / n)))`, which equals `1` at the nonadjacent pairs. -/
private theorem lovaszTheta_cycleGraph_le (hn : Odd n) (h₃ : 3 ≤ n) :
    (cycleGraph n).lovaszTheta ≤ n * cos (π / n) / (1 + cos (π / n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set c := cos (π / n)
  have hc : 0 < 1 + c := by
    linarith [TauCeti.cos_pi_div_pos (x := n) (by exact_mod_cast h₃)]
  -- The rank-two pieces `(c + cos (2π k / n)) (Cₖ Cₖᵀ + Sₖ Sₖᵀ)` of the spectral decomposition.
  set Cv : ℕ → Fin n → ℝ := fun k i ↦ cos (2 * π * k * i / n) with hCv
  set Sv : ℕ → Fin n → ℝ := fun k i ↦ sin (2 * π * k * i / n) with hSv
  set M : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (c + cos (2 * π * k / n)) •
    (vecMulVec (Cv k) (Cv k) + vecMulVec (Sv k) (Sv k)) with hM_def
  have hM : ∀ i j, ∑ k ∈ Ico 1 n, M k i j = (if i = j then n * c else 0) +
      (if (cycleGraph n).Adj i j then (n : ℝ) / 2 else 0) - (1 + c) := by
    intro i j
    have h := sum_cos_add_cos_mul h₃ i j
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), zero_add] at h
    simp only [hM_def, hCv, hSv, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
      smul_eq_mul]
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, cos_zero, sin_zero, mul_one,
      add_zero] at h
    linarith
  set A : Matrix (Fin n) (Fin n) ℝ :=
    of fun i j ↦ if (cycleGraph n).Adj i j then 1 - n / (2 * (1 + c)) else 1
  refine (cycleGraph n).lovaszTheta_le_of_posSemidef_smul_one_sub (A := A)
    (fun i j h ↦ by simp [A, h]) ?_
  have key : (n * c / (1 + c)) • (1 : Matrix (Fin n) (Fin n) ℝ) - A =
      (1 + c)⁻¹ • ∑ k ∈ Ico 1 n, M k := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, hM, A, of_apply,
      smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · simp only [Matrix.one_apply_eq, SimpleGraph.irrefl, ite_true, ite_false]
      field_simp
      ring
    · simp only [Matrix.one_apply_ne hij, hij, ite_false]
      split_ifs <;>
      · field_simp
        ring
  rw [key, hM_def]
  refine (posSemidef_sum _ fun k _ ↦ (PosSemidef.add (posSemidef_vecMulVec_self _)
    (posSemidef_vecMulVec_self _)).smul ?_).smul (inv_nonneg.2 hc.le)
  have := neg_cos_pi_div_le_cos_two_pi_mul_div hn k
  push_cast at this
  linarith

/-- For `n = 2m + 1` and adjacent vertices `u`, `v` of `Cₙ`, `cos (2π (u - v) m / n) =
-cos (π / n)`: the difference `u - v` is `±1` or `±2m`, and `2π m / n = π - π / n`. -/
private theorem cos_two_pi_mul_sub_mul_div_of_cycleGraph_adj {m : ℕ} (hm : n = 2 * m + 1)
    {u v : Fin n} (huv : (cycleGraph n).Adj u v) :
    cos (2 * π * (((u : ℤ) - v : ℤ) : ℝ) * m / n) = -cos (π / n) := by
  have hnm : (n : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hcm : cos (2 * π * m / n) = -cos (π / n) := by
    rw [show 2 * π * (m : ℝ) / n = π - π / n by rw [hnm]; field_simp; ring, cos_pi_sub]
  have := u.isLt
  have := v.isLt
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact cycleGraph_one_adj huv
  rw [TauCeti.cycleGraph_adj_iff_val hn1] at huv
  have hd : ((u : ℤ) - v = 1 ∨ (u : ℤ) - v = -1) ∨
      ((u : ℤ) - v = 2 * m ∨ (u : ℤ) - v = -(2 * m)) := by omega
  rcases hd with (h | h) | (h | h) <;> rw [h] <;> push_cast
  · rw [mul_one, hcm]
  · rw [show 2 * π * -1 * (m : ℝ) / n = -(2 * π * m / n) by ring, cos_neg, hcm]
  · rw [show 2 * π * (2 * m) * (m : ℝ) / n = m * (2 * π) - 2 * π * m / n by
      rw [hnm]; field_simp; ring, cos_nat_mul_two_pi_sub, hcm]
  · rw [show 2 * π * -(2 * m) * (m : ℝ) / n = -(m * (2 * π) - 2 * π * m / n) by
      rw [hnm]; field_simp; ring, cos_neg, cos_nat_mul_two_pi_sub, hcm]

/-- **The lower bound for odd cycles.** For odd `n ≥ 3`,
`n cos (π / n) / (1 + cos (π / n)) ≤ ϑ(Cₙ)`, certified by the normalized Gram matrix of the
vectors `(√(cos (π / n)), cos (2π m v / n), sin (2π m v / n))` with `n = 2m + 1`. -/
private theorem le_lovaszTheta_cycleGraph (hn : Odd n) (h₃ : 3 ≤ n) :
    n * cos (π / n) / (1 + cos (π / n)) ≤ (cycleGraph n).lovaszTheta := by
  obtain ⟨m, hm⟩ := hn
  set c := cos (π / n)
  have hc0 : 0 ≤ c := (TauCeti.cos_pi_div_pos (x := n) (by exact_mod_cast h₃)).le
  set C : Fin n → ℝ := fun v ↦ cos (2 * π * v * m / n) with hC
  set S : Fin n → ℝ := fun v ↦ sin (2 * π * v * m / n) with hS
  set B : Matrix (Fin n) (Fin n) ℝ :=
    (n * (1 + c))⁻¹ • (c • vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) + vecMulVec C C + vecMulVec S S)
    with hB
  have hBpsd : B.PosSemidef :=
    (((posSemidef_vecMulVec_self _).smul hc0).add (posSemidef_vecMulVec_self _) |>.add
      (posSemidef_vecMulVec_self _)).smul (by positivity)
  have hBapply (u v : Fin n) :
      B u v = (n * (1 + c))⁻¹ * (c + cos (2 * π * (((u : ℤ) - v : ℤ) : ℝ) * m / n)) := by
    simp only [hB, hC, hS, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul,
      mul_one]
    rw [show 2 * π * (((u : ℤ) - v : ℤ) : ℝ) * m / n = 2 * π * u * m / n - 2 * π * v * m / n by
      push_cast; ring, cos_sub]
    ring
  have hG (u v : Fin n) (huv : (cycleGraph n).Adj u v) : B u v = 0 := by
    rw [hBapply, cos_two_pi_mul_sub_mul_div_of_cycleGraph_adj hm huv, add_neg_cancel, mul_zero]
  -- The vectors `Cₘ` and `Sₘ` sum to zero, since `n` does not divide `m`.
  have hm0 : ¬(n : ℤ) ∣ (m : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h ↦ absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hCsum : ∑ v, C v = 0 := by
    have h := sum_range_cos_two_pi_mul_mul_div n m
    simp only [hm0, ↓reduceIte] at h
    simpa [hC, Fin.sum_univ_eq_sum_range (fun k ↦ cos (2 * π * k * m / n))] using h
  have hSsum : ∑ v, S v = 0 := by
    have h := sum_range_sin_two_pi_mul_mul_div n m
    simpa [hS, Fin.sum_univ_eq_sum_range (fun k ↦ sin (2 * π * k * m / n))] using h
  have htr : B.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, hB, hC, hS, Matrix.smul_apply, Matrix.add_apply,
      vecMulVec_apply, smul_eq_mul, ← sq, cos_sq_add_sin_sq, add_assoc, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hsum : ∑ u, ∑ v, B u v = n * c / (1 + c) := by
    have hBuv (u v : Fin n) : B u v = (n * (1 + c))⁻¹ * c + (n * (1 + c))⁻¹ * (C u * C v) +
        (n * (1 + c))⁻¹ * (S u * S v) := by
      simp only [hB, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
      ring
    simp only [hBuv, sum_add_distrib, ← mul_sum, hCsum, hSsum, mul_zero, add_zero, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [← hsum]
  exact sum_le_lovaszTheta hBpsd htr hG

/-- **The Lovász theta function of an odd cycle.** For odd `n ≥ 3`, the Lovász theta function
of the cycle `Cₙ` is `ϑ(Cₙ) = n cos (π / n) / (1 + cos (π / n))`. -/
theorem lovaszTheta_cycleGraph (hn : Odd n) (h₃ : 3 ≤ n) :
    (cycleGraph n).lovaszTheta = n * cos (π / n) / (1 + cos (π / n)) :=
  (lovaszTheta_cycleGraph_le hn h₃).antisymm (le_lovaszTheta_cycleGraph hn h₃)

/-- **The Lovász theta function of the pentagon.** `ϑ(C₅) = √5`. -/
theorem lovaszTheta_cycleGraph_five : (cycleGraph 5).lovaszTheta = √5 := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [lovaszTheta_cycleGraph (by decide) (by norm_num), Nat.cast_ofNat, cos_pi_div_five]
  field_simp
  linear_combination -h5

/-- **The Lovász theta function of the complement of an odd cycle.** For odd `n ≥ 3`,
`ϑ(Cₙᶜ) = (1 + cos (π / n)) / cos (π / n)`. -/
theorem lovaszTheta_compl_cycleGraph (hn : Odd n) (h₃ : 3 ≤ n) :
    (cycleGraph n)ᶜ.lovaszTheta = (1 + cos (π / n)) / cos (π / n) := by
  have hc : 0 < cos (π / n) := TauCeti.cos_pi_div_pos (x := n) (by exact_mod_cast h₃)
  have h := (TauCeti.isVertexTransitive_cycleGraph n).lovaszTheta_mul_compl
  rw [lovaszTheta_cycleGraph hn h₃, Fintype.card_fin] at h
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp at h ⊢
  linarith

/-- **Cycles attain the ratio bound.** For `n ≥ 3`, odd or even, the cycle `Cₙ` with smallest
adjacency eigenvalue `λₙ` satisfies `ϑ(Cₙ) (2 - λₙ) = n (-λₙ)`, so the ratio bound
`SimpleGraph.lovaszTheta_mul_le` is an equality for `Cₙ`, with the degree `d = 2`. -/
theorem lovaszTheta_cycleGraph_mul_two_sub_smallestEigenvalue [NeZero n] (h₃ : 3 ≤ n) :
    (cycleGraph n).lovaszTheta * (2 - (cycleGraph n).smallestEigenvalue) =
      n * -(cycleGraph n).smallestEigenvalue := by
  rcases n.even_or_odd with ⟨m, hm⟩ | hn
  · -- Here `α(Cₙ) = n / 2`, so `α(Cₙ) (2 - λₙ) ≥ n (-λₙ)` because `λₙ ≥ -2`.
    have hreg := isRegularOfDegree_cycleGraph h₃
    refine le_antisymm (by simpa using lovaszTheta_mul_le hreg) ?_
    have hα : (m : ℝ) ≤ (cycleGraph n).lovaszTheta := by
      have h := (cycleGraph n).indepNum_le_lovaszTheta
      rwa [indepNum_cycleGraph (by omega), show n / 2 = m by omega] at h
    have hev : -2 ≤ (cycleGraph n).smallestEigenvalue := by
      obtain ⟨j, -, hj⟩ := Multiset.mem_map.1
        (adjSpectrum_cycleGraph h₃ ▸ (cycleGraph n).smallestEigenvalue_mem_adjSpectrum)
      linarith [neg_one_le_cos (2 * π * j / n)]
    have hev₀ := (cycleGraph n).smallestEigenvalue_nonpos
    have hnm : (n : ℝ) = m + m := by exact_mod_cast hm
    rw [hnm]
    nlinarith [mul_le_mul_of_nonneg_right hα
      (by linarith : 0 ≤ 2 - (cycleGraph n).smallestEigenvalue),
      mul_nonneg m.cast_nonneg (by linarith : 0 ≤ 2 + (cycleGraph n).smallestEigenvalue)]
  · have hc : 0 < cos (π / n) := TauCeti.cos_pi_div_pos (x := n) (by exact_mod_cast h₃)
    rw [lovaszTheta_cycleGraph hn h₃, smallestEigenvalue_cycleGraph_of_odd hn h₃]
    field_simp
    ring

end SimpleGraph
