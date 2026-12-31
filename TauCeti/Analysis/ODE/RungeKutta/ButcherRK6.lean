/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.TreeConditions
import TauCeti.Analysis.ODE.RungeKutta.Order.Barrier

/-!
# Butcher's seven-stage tableau for the tree conditions of order six

`TauCeti.ButcherTableau.butcherRK6` is an explicit seven-stage tableau with nodes
`(0, 1/3, 2/3, 1/3, 5/6, 1/6, 1)` and weights `(13, 0, 55, 55, 32, 32, 13) / 200`. It satisfies the
tree conditions through order six. By the first Butcher barrier no explicit tableau with six stages
does, and no explicit tableau with seven stages satisfies those through order seven. So seven is the
least number of stages of an explicit tableau with the tree conditions through six.

## Main declarations

* `TauCeti.ButcherTableau.butcherRK6`: the tableau.

## Main results

* `TauCeti.ButcherTableau.butcherRK6_treeConditions_iff`: it satisfies the tree conditions through
  `p` exactly for `p ≤ 6`.
* `TauCeti.ButcherTableau.isLeast_stages_treeConditions_six`: the least number of stages of an
  explicit tableau that satisfies the tree conditions through six is seven.

## References

* J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley, 2016,
  Subsection 326, p. 208.
-/

public section

open Matrix

namespace TauCeti

namespace ButcherTableau

/-- **Butcher's seven-stage tableau** for the tree conditions through order six, with nodes
`(0, 1/3, 2/3, 1/3, 5/6, 1/6, 1)` and weights `(13, 0, 55, 55, 32, 32, 13) / 200`. -/
noncomputable def butcherRK6 : ButcherTableau 7 :=
  { A := !![0, 0, 0, 0, 0, 0, 0;
            1 / 3, 0, 0, 0, 0, 0, 0;
            0, 2 / 3, 0, 0, 0, 0, 0;
            1 / 12, 1 / 3, -1 / 12, 0, 0, 0, 0;
            25 / 48, -55 / 24, 35 / 48, 15 / 8, 0, 0, 0;
            3 / 20, -11 / 24, -1 / 8, 1 / 2, 1 / 10, 0, 0;
            -261 / 260, 33 / 13, 43 / 156, -118 / 39, 32 / 195, 80 / 39, 0],
    b := ![13 / 200, 0, 11 / 40, 11 / 40, 4 / 25, 4 / 25, 13 / 200],
    c := ![0, 1 / 3, 2 / 3, 1 / 3, 5 / 6, 1 / 6, 1] }

/-- The stage matrix of the `butcherRK6` tableau. -/
@[simp]
theorem butcherRK6_A : butcherRK6.A =
    !![0, 0, 0, 0, 0, 0, 0;
       1 / 3, 0, 0, 0, 0, 0, 0;
       0, 2 / 3, 0, 0, 0, 0, 0;
       1 / 12, 1 / 3, -1 / 12, 0, 0, 0, 0;
       25 / 48, -55 / 24, 35 / 48, 15 / 8, 0, 0, 0;
       3 / 20, -11 / 24, -1 / 8, 1 / 2, 1 / 10, 0, 0;
       -261 / 260, 33 / 13, 43 / 156, -118 / 39, 32 / 195, 80 / 39, 0] := (rfl)

/-- The weights of the `butcherRK6` tableau. -/
@[simp]
theorem butcherRK6_b :
    butcherRK6.b = ![13 / 200, 0, 11 / 40, 11 / 40, 4 / 25, 4 / 25, 13 / 200] := (rfl)

/-- The stage nodes of the `butcherRK6` tableau. -/
@[simp]
theorem butcherRK6_c : butcherRK6.c = ![0, 1 / 3, 2 / 3, 1 / 3, 5 / 6, 1 / 6, 1] := (rfl)

/-- The `butcherRK6` tableau is explicit. -/
theorem butcherRK6_isExplicit : butcherRK6.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_succ])

/-- The nodes of the `butcherRK6` tableau are the row sums of its matrix. -/
theorem butcherRK6_c_eq_sum (i : Fin 7) : butcherRK6.c i = ∑ j, butcherRK6.A i j := by
  fin_cases i <;> norm_num [Fin.sum_univ_seven]

/-- The image of a vector under the matrix of the `butcherRK6` tableau. -/
private theorem butcherRK6_A_mulVec (v : Fin 7 → ℝ) :
    butcherRK6.A *ᵥ v = ![0, v 0 / 3, 2 * v 1 / 3, (v 0 + 4 * v 1 - v 2) / 12,
      (25 * v 0 - 110 * v 1 + 35 * v 2 + 90 * v 3) / 48,
      (18 * v 0 - 55 * v 1 - 15 * v 2 + 60 * v 3 + 12 * v 4) / 120,
      (-783 * v 0 + 1980 * v 1 + 215 * v 2 - 2360 * v 3 + 128 * v 4 + 1600 * v 5) / 780] := by
  funext i
  fin_cases i <;> simp [mulVec_apply_eq_sum, Fin.sum_univ_seven] <;> ring

/-- The product of a vector with the weights of the `butcherRK6` tableau. -/
private theorem butcherRK6_b_dotProduct (v : Fin 7 → ℝ) :
    butcherRK6.b ⬝ᵥ v =
      (13 * v 0 + 55 * v 2 + 55 * v 3 + 32 * v 4 + 32 * v 5 + 13 * v 6) / 200 := by
  simp [dotProduct, Fin.sum_univ_seven]
  ring

/-- For `n ≤ 5`, a condition satisfied by the normalised stage weights `γ(t) Φ(t) / |t|` of the
trees with `n + 1` vertices. Up to the second stage, which has weight zero, those of the trees with
three vertices are `c ^ 2`. Those of the trees with four vertices are `c ^ 3` or `3 A v` with `v`
from a tree with three vertices, and those of the trees with five vertices are `c ^ 4`, or `c w` or
`4 A w` with `w` from a tree with four vertices. For the trees with six vertices only the order
condition `bᵀ v = 1 / 6` is recorded; the values `n > 5` are not used. -/
private def RK6Weights : ℕ → (Fin 7 → ℝ) → Prop
  | 0, v => v = 1
  | 1, v => v = ![0, 1 / 3, 2 / 3, 1 / 3, 5 / 6, 1 / 6, 1]
  | 2, v => ∃ x, v = ![0, x, 4 / 9, 1 / 9, 25 / 36, 1 / 36, 1]
  | 3, v => (∃ x, v = ![0, x, 8 / 27, 1 / 27, 125 / 216, 1 / 216, 1]) ∨
      ∃ x, v = ![0, 0, 2 * x, -1 / 9 + x, 115 / 72 - 55 * x / 8, 5 / 24 - 11 * x / 8,
        -5 / 39 + 99 * x / 13]
  | 4, v => (∃ x, v = ![0, x, 16 / 81, 1 / 81, 625 / 1296, 1 / 1296, 1]) ∨
      (∃ x, v = ![0, 0, 4 * x / 3, -1 / 27 + x / 3, 575 / 432 - 275 * x / 48,
        5 / 144 - 11 * x / 48, -5 / 39 + 99 * x / 13]) ∨
      (∃ x, v = ![0, 0, 8 * x / 3, -8 / 81 + 4 * x / 3, 185 / 162 - 55 * x / 6,
        17 / 108 - 11 * x / 6, 8 / 27 + 132 * x / 13]) ∨
      ∃ x, v = ![0, 0, 0, -2 * x / 3, -5 / 6 + 40 * x / 3, 5 / 12 - 7 * x / 4,
        160 / 39 - 334 * x / 13]
  | _, v => butcherRK6.b ⬝ᵥ v = 1 / 6

/-- Grafting a tree onto the root of another preserves the conditions `RK6Weights`, for a result
with at most five vertices. -/
private theorem RK6Weights.graft_of_lt_five {m n : ℕ} {v w : Fin 7 → ℝ} (h : m + n + 1 < 5)
    (hv : RK6Weights m v) (hw : RK6Weights n w) :
    RK6Weights (m + n + 1) ((m + 1 : ℝ) • butcherRK6.A *ᵥ v * w) := by
  rw [butcherRK6_A_mulVec]
  -- The pairs `(m, n)`, by the number `m + n + 2` of vertices of the resulting tree.
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) ∨
      (m = 0 ∧ n = 2) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 0) ∨ (m = 0 ∧ n = 3) ∨ (m = 1 ∧ n = 2) ∨
      (m = 2 ∧ n = 1) ∨ (m = 3 ∧ n = 0) := by omega
  all_goals simp only [RK6Weights] at hv hw ⊢
  · subst hv hw
    ext i; fin_cases i <;> norm_num
  · subst hv hw
    exact ⟨1 / 9, by ext i; fin_cases i <;> norm_num⟩
  · subst hv hw
    exact ⟨0, by ext i; fin_cases i <;> norm_num⟩
  · obtain ⟨x, rfl⟩ := hw
    subst hv
    exact .inl ⟨x / 3, by ext i; fin_cases i <;> norm_num; ring⟩
  · subst hv hw
    exact .inl ⟨0, by ext i; fin_cases i <;> norm_num⟩
  · obtain ⟨x, rfl⟩ := hv
    subst hw
    exact .inr ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hw <;> subst hv
    · exact .inl ⟨x / 3, by ext i; fin_cases i <;> norm_num; ring⟩
    · exact .inr (.inl ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩)
  · obtain ⟨x, rfl⟩ := hw
    subst hv
    exact .inl ⟨0, by ext i; fin_cases i <;> norm_num⟩
  · obtain ⟨x, rfl⟩ := hv
    subst hw
    exact .inr (.inl ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩)
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> subst hw
    · exact .inr (.inr (.inl ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩))
    · exact .inr (.inr (.inr ⟨x, by ext i; fin_cases i <;> norm_num <;> ring⟩))

/-- Grafting a tree onto the root of another gives the order condition `bᵀ v = 1 / 6`, for a result
with six vertices. -/
private theorem RK6Weights.graft_of_eq_five {m n : ℕ} {v w : Fin 7 → ℝ} (h : m + n + 1 = 5)
    (hv : RK6Weights m v) (hw : RK6Weights n w) :
    butcherRK6.b ⬝ᵥ ((m + 1 : ℝ) • butcherRK6.A *ᵥ v * w) = 1 / 6 := by
  rw [butcherRK6_A_mulVec, butcherRK6_b_dotProduct]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ n = 4) ∨
      (m = 1 ∧ n = 3) ∨ (m = 2 ∧ n = 2) ∨ (m = 3 ∧ n = 1) ∨ (m = 4 ∧ n = 0) := by omega
  all_goals simp only [RK6Weights] at hv hw
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := hw <;> subst hv <;> simp <;> ring
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hw <;> subst hv <;> simp <;> ring
  · obtain ⟨x, rfl⟩ := hv
    obtain ⟨y, rfl⟩ := hw
    simp
    ring
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> subst hw <;> simp <;> ring
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> subst hw <;> simp <;> ring

/-- The `butcherRK6` tableau satisfies the tree conditions through order six. -/
theorem butcherRK6_treeConditions : butcherRK6.TreeConditions 6 := by
  refine treeConditions_of_graft (P := RK6Weights) rfl (fun m n v w h hv hw ↦ ?_)
    fun n hn v hv ↦ ?_
  · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact RK6Weights.graft_of_lt_five h hv hw
    · rw [h]
      exact RK6Weights.graft_of_eq_five h hv hw
  · interval_cases n <;> simp only [RK6Weights] at hv
    · subst hv
      rw [butcherRK6_b_dotProduct]
      norm_num
    · subst hv
      rw [butcherRK6_b_dotProduct]
      norm_num
    · obtain ⟨x, rfl⟩ := hv
      rw [butcherRK6_b_dotProduct]
      norm_num
    · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> rw [butcherRK6_b_dotProduct] <;> simp <;> ring
    · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ := hv <;> rw [butcherRK6_b_dotProduct] <;>
        simp <;> ring
    · rw [hv]
      norm_num

/-- The `butcherRK6` tableau satisfies the tree conditions through `p` exactly for `p ≤ 6`. -/
theorem butcherRK6_treeConditions_iff {p : ℕ} : butcherRK6.TreeConditions p ↔ p ≤ 6 := by
  refine ⟨fun h ↦ ?_, butcherRK6_treeConditions.mono⟩
  by_contra! hp
  have := add_one_le_of_treeConditions_of_isExplicit butcherRK6_isExplicit (by omega) h
  omega

/-- **The first Butcher barrier is attained at order six.** The least number of stages of an
explicit tableau that satisfies the tree conditions through six is seven. -/
theorem isLeast_stages_treeConditions_six :
    IsLeast {s | ∃ T : ButcherTableau s, T.IsExplicit ∧ T.TreeConditions 6} 7 :=
  ⟨⟨butcherRK6, butcherRK6_isExplicit, butcherRK6_treeConditions⟩, fun _ ⟨_, hT, hp⟩ ↦
    add_one_le_of_treeConditions_of_isExplicit hT (by omega) hp⟩

end ButcherTableau

end TauCeti
