/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import TauCeti.Examples.Combinatorics.Tiling.Lozenge.Torus.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

/-!
# Checks: twisted Kasteleyn matrices and the torus partition function

For type weights `(w₁, w₂, w₃)`, giving every edge of direction `k` the weight `w_k`:

* `n₁ = n₂ = 1`: `K_{ab}` is the `1 × 1` matrix `w₃ + (−1)^b w₁ + (−1)^a w₂`, its single entry
  adding the three edge contributions, every lozenge of type 1 crossing the horizontal seam and
  every lozenge of type 2 the vertical one; at type weights `(1, 1, 2)`, `K₁₁ = 2 − 1 − 1 = 0`
  although its three summands are nonzero.
* `n₁ = n₂ = 1`: the torus partition function is `w₁ + w₂ + w₃`, one term for each of the three
  torus tilings, and at unit weights it counts them.
* `n₁ = n₂ = 2`: `det K_{ab}` is
  `(w₃² + (−1)^b w₁² − (−1)^a w₂²)² − 4 (−1)^b w₁² w₃²`.
* `n₁ = n₂ = 2`, unit weights: `det K₀₀ = −3` and `det K₁₀ = det K₀₁ = det K₁₁ = 5`.
* `n₁ = 1`, `n₂ = 2`, unit weights: `det K₁₀ = −1` and `det K₀₁ = 5`, so exchanging the seams
  that carry `a` and `b` would exchange `K₁₀` and `K₀₁`; and `det K₀₀ = 3`, `det K₁₁ = 1`.
-/

public section

namespace TauCeti.Examples.TorusKasteleynChecks

open TauCeti TauCeti.Examples.LozengeTorusChecks Matrix

/-- The type weights `(w₁, w₂, w₃)`: every edge of direction `k` gets the weight `w_k`. -/
def typeWeight (w₁ w₂ w₃ : ℝ) (e : TriEdge) : ℝ :=
  ![w₁, w₂, w₃] e.k

theorem typeWeight_def (w₁ w₂ w₃ : ℝ) (e : TriEdge) :
    typeWeight w₁ w₂ w₃ e = ![w₁, w₂, w₃] e.k :=
  (rfl)

theorem typeWeight_vadd (w₁ w₂ w₃ : ℝ) (v : ℤ × ℤ) (e : TriEdge) :
    typeWeight w₁ w₂ w₃ (v +ᵥ e) = typeWeight w₁ w₂ w₃ e := by
  simp [typeWeight_def]

theorem typeWeight_nonneg {w₁ w₂ w₃ : ℝ} (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h₃ : 0 ≤ w₃) (e : TriEdge) :
    0 ≤ typeWeight w₁ w₂ w₃ e := by
  obtain ⟨v, k⟩ := e
  fin_cases k <;> simpa [typeWeight_def]

/-! ### The `1 × 1` torus -/

/-- On the `1 × 1` torus, `K_{ab}` is the `1 × 1` matrix `w₃ + (−1)^b w₁ + (−1)^a w₂`. -/
theorem twistedKasteleyn_one_one (w₁ w₂ w₃ : ℝ) (a b : Fin 2) (u u' : Fin 1 × Fin 1) :
    twistedKasteleyn 1 1 (typeWeight w₁ w₂ w₃) a b u u' =
      w₃ + (-1) ^ (b : ℕ) * w₁ + (-1) ^ (a : ℕ) * w₂ := by
  rw [Subsingleton.elim u 0, Subsingleton.elim u' 0, twistedKasteleyn_apply]
  simp +decide [typeWeight]

/-- At type weights `(1, 1, 2)` the entry `K₁₁ = 2 − 1 − 1` vanishes, although its three summands
do not. -/
example (u u' : Fin 1 × Fin 1) : twistedKasteleyn 1 1 (typeWeight 1 1 2) 1 1 u u' = 0 := by
  rw [twistedKasteleyn_one_one]
  norm_num

/-- On the `1 × 1` torus the torus partition function is `w₁ + w₂ + w₃`. -/
theorem torusPartitionFunction_one_one (w : TriEdge → ℝ) :
    torusPartitionFunction 1 1 w = w ⟨0, 0⟩ + w ⟨0, 1⟩ + w ⟨0, 2⟩ := by
  have hset : {M : Set TriEdge | IsTorusTiling 1 1 M} = Set.range edgesOfDir := by
    ext M
    simp [isTorusTiling_one_one_iff, eq_comm]
  have hinj : Function.Injective edgesOfDir := fun j j' h => by
    simpa using congrArg ((⟨0, j⟩ : TriEdge) ∈ ·) h
  have hdom : ∀ j : Fin 3, edgesOfDir j ∩ {e | e.v ∈ torusDomain 1 1} = {⟨0, j⟩} := fun j => by
    ext ⟨⟨x, y⟩, k⟩
    simp only [Set.mem_inter_iff, mem_edgesOfDir, Set.mem_ofPred_eq, mem_torusDomain,
      Set.mem_singleton_iff, TriEdge.mk.injEq, Prod.mk_eq_zero]
    omega
  rw [torusPartitionFunction_def, hset, finsum_mem_range hinj]
  simp only [hdom, finprod_mem_singleton]
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]

/-- At unit weights the `1 × 1` torus partition function counts its three torus tilings. -/
example : torusPartitionFunction 1 1 (fun _ => 1) = 3 := by
  rw [torusPartitionFunction_one_one]
  norm_num

/-! ### Determinants of the `2 × 2` torus for type weights -/

/-- The determinants of the four matrices of the `2 × 2` torus for type weights. -/
theorem det_twistedKasteleyn_two_two (w₁ w₂ w₃ : ℝ) (a b : Fin 2) :
    (twistedKasteleyn 2 2 (typeWeight w₁ w₂ w₃) a b).det =
      (w₃ ^ 2 + (-1) ^ (b : ℕ) * w₁ ^ 2 - (-1) ^ (a : ℕ) * w₂ ^ 2) ^ 2 -
        4 * (-1) ^ (b : ℕ) * w₁ ^ 2 * w₃ ^ 2 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  fin_cases a <;> fin_cases b <;>
    simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv,
      typeWeight_def] <;>
    ring

/-! ### Determinants at unit weights -/

/-- On the `2 × 2` torus at unit weights, `det K₀₀ = −3`. -/
theorem det_twistedKasteleyn_two_two_zero_zero :
    (twistedKasteleyn 2 2 (fun _ => 1) 0 0).det = -3 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv]
  norm_num

/-- On the `2 × 2` torus at unit weights, `det K₁₀ = 5`. -/
theorem det_twistedKasteleyn_two_two_one_zero :
    (twistedKasteleyn 2 2 (fun _ => 1) 1 0).det = 5 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv]
  norm_num

/-- On the `2 × 2` torus at unit weights, `det K₀₁ = 5`. -/
theorem det_twistedKasteleyn_two_two_zero_one :
    (twistedKasteleyn 2 2 (fun _ => 1) 0 1).det = 5 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv]
  norm_num

/-- On the `2 × 2` torus at unit weights, `det K₁₁ = 5`. -/
theorem det_twistedKasteleyn_two_two_one_one :
    (twistedKasteleyn 2 2 (fun _ => 1) 1 1).det = 5 := by
  rw [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 2 * 2 = 4)))]
  simp +decide [det_succ_row_zero, Fin.sum_univ_succ, twistedKasteleyn_apply, finProdFinEquiv]
  norm_num

/-- On the `1 × 2` torus at unit weights, `det K₁₀ = −1` while `det K₀₁ = 5`: the seam carrying
`a` is the vertical one, crossed by the type-2 lozenges. Also `det K₀₀ = 3` and `det K₁₁ = 1`. -/
example : (twistedKasteleyn 1 2 (fun _ => 1) 1 0).det = -1 ∧
    (twistedKasteleyn 1 2 (fun _ => 1) 0 1).det = 5 ∧
    (twistedKasteleyn 1 2 (fun _ => 1) 0 0).det = 3 ∧
    (twistedKasteleyn 1 2 (fun _ => 1) 1 1).det = 1 := by
  simp only [← det_reindex_self (finProdFinEquiv.trans (finCongr (by norm_num : 1 * 2 = 2))),
    det_fin_two]
  simp +decide [twistedKasteleyn_apply, finProdFinEquiv]
  norm_num

end TauCeti.Examples.TorusKasteleynChecks
