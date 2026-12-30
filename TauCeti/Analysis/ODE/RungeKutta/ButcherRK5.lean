/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.ODE.RungeKutta.Order.Barrier

/-!
# Butcher's six-stage tableau for the tree conditions of order five

`TauCeti.ButcherTableau.butcherRK5` is the explicit six-stage tableau with nodes
`(0, 1/4, 1/4, 1/2, 3/4, 1)` and weights `(7, 0, 32, 12, 32, 7) / 90`; for a field that depends on
time only it is Boole's rule. It satisfies the tree conditions through order five. By the first
Butcher barrier no explicit tableau with five stages does, and no explicit tableau with six stages
satisfies those through order six. So six is the least number of stages of an explicit tableau
with the tree conditions through five.

## Main declarations

* `TauCeti.ButcherTableau.butcherRK5`: the tableau.

## Main results

* `TauCeti.ButcherTableau.butcherRK5_treeConditions_iff`: it satisfies the tree conditions through
  `p` exactly for `p ≤ 5`.
* `TauCeti.ButcherTableau.isLeast_stages_treeConditions_five`: the least number of stages of an
  explicit tableau that satisfies the tree conditions through five is six.

## References

* J. C. Butcher, *On Runge–Kutta processes of high order*, J. Austral. Math. Soc. **4** (1964),
  179–194.
* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Subsection 325, pp. 204–207.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

/-- **Butcher's six-stage tableau** for the tree conditions through order five, with nodes
`(0, 1/4, 1/4, 1/2, 3/4, 1)` and the weights `(7, 0, 32, 12, 32, 7) / 90` of Boole's rule. -/
noncomputable def butcherRK5 : ButcherTableau 6 :=
  { A := !![0, 0, 0, 0, 0, 0;
            1 / 4, 0, 0, 0, 0, 0;
            1 / 8, 1 / 8, 0, 0, 0, 0;
            0, -1 / 2, 1, 0, 0, 0;
            3 / 16, 0, 0, 9 / 16, 0, 0;
            -3 / 7, 2 / 7, 12 / 7, -12 / 7, 8 / 7, 0],
    b := ![7 / 90, 0, 32 / 90, 12 / 90, 32 / 90, 7 / 90],
    c := ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1] }

/-- The stage matrix of the `butcherRK5` tableau. -/
@[simp]
theorem butcherRK5_A : butcherRK5.A =
    !![0, 0, 0, 0, 0, 0;
       1 / 4, 0, 0, 0, 0, 0;
       1 / 8, 1 / 8, 0, 0, 0, 0;
       0, -1 / 2, 1, 0, 0, 0;
       3 / 16, 0, 0, 9 / 16, 0, 0;
       -3 / 7, 2 / 7, 12 / 7, -12 / 7, 8 / 7, 0] := (rfl)

/-- The weights of the `butcherRK5` tableau. -/
@[simp]
theorem butcherRK5_b : butcherRK5.b = ![7 / 90, 0, 32 / 90, 12 / 90, 32 / 90, 7 / 90] := (rfl)

/-- The stage nodes of the `butcherRK5` tableau. -/
@[simp]
theorem butcherRK5_c : butcherRK5.c = ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1] := (rfl)

/-- The `butcherRK5` tableau is explicit. -/
theorem butcherRK5_isExplicit : butcherRK5.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_succ])

/-- The nodes of the `butcherRK5` tableau are the row sums of its matrix. -/
theorem butcherRK5_c_eq_sum (i : Fin 6) : butcherRK5.c i = ∑ j, butcherRK5.A i j := by
  fin_cases i <;> norm_num [Fin.sum_univ_six]

/-- The image of a vector under the matrix of the `butcherRK5` tableau. -/
private theorem butcherRK5_A_mulVec (v : Fin 6 → ℝ) :
    butcherRK5.A *ᵥ v = ![0, v 0 / 4, (v 0 + v 1) / 8, v 2 - v 1 / 2, (3 * v 0 + 9 * v 3) / 16,
      (-3 * v 0 + 2 * v 1 + 12 * v 2 - 12 * v 3 + 8 * v 4) / 7] := by
  funext i
  fin_cases i <;> simp [mulVec_apply_eq_sum, Fin.sum_univ_six] <;> ring

/-- For `n ≤ 4`, a condition satisfied by the normalised stage weights `γ(t) Φ(t) / |t|` of the
trees with `n + 1` vertices. Up to the second stage, which has weight zero, those of the trees with
three vertices are `c ^ 2`, and those of the trees with four vertices are `c ^ 3` or `3 A v` with
`v` from a tree with three vertices. For the trees with five vertices only the order condition
`bᵀ v = 1 / 5` is recorded; the values `n > 4` are not used. -/
private def RK5Weights : ℕ → (Fin 6 → ℝ) → Prop
  | 0, v => v = 1
  | 1, v => v = ![0, 1 / 4, 1 / 4, 1 / 2, 3 / 4, 1]
  | 2, v => ∃ x, v = ![0, x, 1 / 16, 1 / 4, 9 / 16, 1]
  | 3, v => (∃ x, v = ![0, x, 1 / 64, 1 / 8, 27 / 64, 1]) ∨
      ∃ x, v = ![0, 0, 3 * x / 8, 3 / 16 - 3 * x / 2, 27 / 64, 27 / 28 + 6 * x / 7]
  | _, v => butcherRK5.b ⬝ᵥ v = 1 / 5

/-- Grafting a tree onto the root of another preserves the conditions `RK5Weights`, for a result
with at most five vertices. -/
private theorem RK5Weights.graft {m n : ℕ} {v w : Fin 6 → ℝ} (h : m + n + 1 < 5)
    (hv : RK5Weights m v) (hw : RK5Weights n w) :
    RK5Weights (m + n + 1) ((m + 1 : ℝ) • butcherRK5.A *ᵥ v * w) := by
  rw [butcherRK5_A_mulVec]
  -- The pairs `(m, n)`, by the number `m + n + 2` of vertices of the resulting tree.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) ∨
      (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) ∨ (m = 0 ∧ n = 3) ∨ (m = 1 ∧ n = 2) ∨
      (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 0) := by omega
  all_goals simp only [RK5Weights] at hv hw ⊢
  · subst hv hw
    ext i; fin_cases i <;> norm_num
  · subst hv hw
    exact ⟨1 / 16, by ext i; fin_cases i <;> norm_num⟩
  · subst hv hw
    exact ⟨0, by ext i; fin_cases i <;> norm_num⟩
  · obtain ⟨x, rfl⟩ := hw
    subst hv
    exact .inl ⟨x / 4, by ext i; fin_cases i <;> norm_num; ring⟩
  · subst hv hw
    exact .inl ⟨0, by ext i; fin_cases i <;> norm_num⟩
  · obtain ⟨x, rfl⟩ := hv
    subst hw
    exact .inr ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hw <;> subst hv <;>
      simp [dotProduct, Fin.sum_univ_six] <;> ring
  · obtain ⟨x, rfl⟩ := hw
    subst hv
    simp [dotProduct, Fin.sum_univ_six]; ring
  · obtain ⟨x, rfl⟩ := hv
    subst hw
    simp [dotProduct, Fin.sum_univ_six]; ring
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> subst hw <;>
      simp [dotProduct, Fin.sum_univ_six] <;> ring

/-- The `butcherRK5` tableau satisfies the tree conditions through order five. -/
theorem butcherRK5_treeConditions : butcherRK5.TreeConditions 5 := by
  refine treeConditions_of_graft (P := RK5Weights) rfl (fun m n v w h ↦ RK5Weights.graft h)
    fun n hn v hv ↦ ?_
  interval_cases n <;> simp only [RK5Weights] at hv
  · subst hv
    norm_num [dotProduct, Fin.sum_univ_six]
  · subst hv
    norm_num [dotProduct, Fin.sum_univ_six]
  · obtain ⟨x, rfl⟩ := hv
    norm_num [dotProduct, Fin.sum_univ_six]
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> simp [dotProduct, Fin.sum_univ_six] <;> ring
  · rw [hv]
    norm_num

/-- The `butcherRK5` tableau satisfies the tree conditions through `p` exactly for `p ≤ 5`. -/
theorem butcherRK5_treeConditions_iff {p : ℕ} : butcherRK5.TreeConditions p ↔ p ≤ 5 := by
  refine ⟨fun h ↦ ?_, butcherRK5_treeConditions.mono⟩
  by_contra! hp
  have := add_one_le_of_treeConditions_of_isExplicit butcherRK5_isExplicit hp.le h
  omega

/-- **The first Butcher barrier is attained at order five.** The least number of stages of an
explicit tableau that satisfies the tree conditions through five is six. -/
theorem isLeast_stages_treeConditions_five :
    IsLeast {s | ∃ T : ButcherTableau s, T.IsExplicit ∧ T.TreeConditions 5} 6 :=
  ⟨⟨butcherRK5, butcherRK5_isExplicit, butcherRK5_treeConditions⟩, fun _ ⟨_, hT, hp⟩ ↦
    add_one_le_of_treeConditions_of_isExplicit hT le_rfl hp⟩

end ButcherTableau

end TauCeti
