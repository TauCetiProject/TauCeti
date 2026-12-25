/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Cooperative.Balanced
public import TauCeti.GameTheory.Cooperative.Core
import TauCeti.Geometry.Convex.LinearProgramming.Duality

/-!
# Linear programming duality for the core

The least total payoff that gives every coalition at least its worth equals the greatest
weighted sum of coalition worths over all balanced weights, and both optima are attained. The
only hypothesis is that the empty coalition has nonpositive worth. The common value is at least
the worth of the grand coalition, with equality exactly when the core is nonempty.

The balanced weights are the feasible points of a linear program in standard form whose matrix
is the incidence matrix of players and coalitions, and the payoff vectors meeting every
coalition's demand are, up to sign, the feasible points of its dual. The duality theorem is
therefore an instance of `Matrix.linearProgramming_duality`.

## Main results

* `TauCeti.exists_isLeast_isGreatest_isBalanced`: linear programming duality for the core.
* `IsLeast.le_and_eq_iff_core_nonempty`: the least total payoff is at least the worth of the
  grand coalition, with equality exactly when the core is nonempty.

## References

* K. Jain and M. Mahdian, *Cost sharing*, in *Algorithmic game theory* (2007), the linear
  programs (15.1) and (15.2) in the proof of Theorem 15.6 (with the cost convention reversed).
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Linear programming duality for the core.** If the empty coalition has nonpositive worth,
the least total payoff among the payoff vectors that give every coalition at least its worth
equals the greatest weighted sum of coalition worths over all balanced weights. Both the least
and the greatest value are attained. -/
theorem exists_isLeast_isGreatest_isBalanced [DecidableEq ι] {v : Finset ι → ℝ} (hv : v ∅ ≤ 0) :
    ∃ c : ℝ,
      IsLeast {t | ∃ x : ι → ℝ, (∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i) ∧ ∑ i, x i = t} c ∧
      IsGreatest {t | ∃ w, IsBalanced w ∧ ∑ S, w S * v S = t} c := by
  let A : Matrix ι (Finset ι) ℝ := Design.incMatrix ℝ (· ∈ ·)
  -- Balanced weights are the primal points; payoffs meeting all demands are the negated dual ones.
  have hprimal (w : Finset ι → ℝ) : 0 ≤ w ∧ A *ᵥ w = 1 ↔ IsBalanced w := by
    simp only [A, isBalanced_iff_sum_smul_eq_one, Matrix.mulVec_eq_sum, op_smul_eq_smul,
      ← Matrix.col_def]
  have hdual (x : ι → ℝ) : Aᵀ *ᵥ (-x) ≤ -v ↔ ∀ S, v S ≤ ∑ i ∈ S, x i := by
    simp [A, Pi.le_def, Matrix.mulVec, dotProduct]
  have hworth (w : Finset ι → ℝ) : ∑ S, w S * v S = -(-v ⬝ᵥ w) := by
    rw [neg_dotProduct, neg_neg, dotProduct_comm, dotProduct]
  have htotal (x : ι → ℝ) : ∑ i, x i = -(1 ⬝ᵥ -x) := by simp [dotProduct]
  -- Paying every player the sum of all `|v S|` meets every demand.
  have hx₀ (S : Finset ι) : v S ≤ ∑ _i ∈ S, ∑ T, |v T| := by
    obtain rfl | ⟨j, hj⟩ := S.eq_empty_or_nonempty
    · simpa using hv
    · calc
        v S ≤ |v S| := le_abs_self _
        _ ≤ ∑ T, |v T| := single_le_sum (fun T _ ↦ abs_nonneg (v T)) (mem_univ S)
        _ ≤ ∑ _i ∈ S, ∑ T, |v T| :=
          single_le_sum (f := fun _ ↦ ∑ T, |v T|)
            (fun _ _ ↦ sum_nonneg fun T _ ↦ abs_nonneg (v T)) hj
  have hone : IsBalanced (Pi.single univ 1 : Finset ι → ℝ) :=
    isBalanced_iff.mpr ⟨Pi.single_nonneg.mpr zero_le_one, fun i ↦ by simp [Pi.single_apply]⟩
  obtain ⟨⟨w, y, hw, hAw, hy, heq, hmin, hmax⟩, -⟩ := A.linearProgramming_duality 1 (-v)
    ⟨_, (hprimal _).mpr hone⟩
    ⟨_, fun z hz hAz ↦ A.dual_objective_le_primal_objective hz hAz ((hdual _).mpr hx₀)⟩
  refine ⟨∑ S, w S * v S, ⟨⟨-y, (hdual _).mp (by rwa [neg_neg]), ?_⟩, ?_⟩,
    ⟨w, (hprimal w).mp ⟨hw, hAw⟩, rfl⟩, ?_⟩
  · rw [htotal, hworth, heq, neg_neg]
  · rintro _ ⟨x, hx, rfl⟩
    rw [hworth, htotal, heq]
    exact neg_le_neg (isMaxOn_iff.mp hmax _ ((hdual x).mpr hx))
  · rintro _ ⟨z, hz, rfl⟩
    rw [hworth z, hworth w]
    exact neg_le_neg (isMinOn_iff.mp hmin _ ((hprimal z).mpr hz))

/-- If `c` is the least total payoff among the payoff vectors that give every coalition at least
its worth, then `c` is at least the worth of the grand coalition, with equality exactly when the
core is nonempty. -/
theorem _root_.IsLeast.le_and_eq_iff_core_nonempty {v : Finset ι → ℝ} {c : ℝ}
    (hc : IsLeast {t | ∃ x : ι → ℝ, (∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i) ∧ ∑ i, x i = t} c) :
    v univ ≤ c ∧ (c = v univ ↔ (core v).Nonempty) := by
  obtain ⟨⟨x, hx, rfl⟩, hmin⟩ := hc
  refine ⟨hx univ, fun h ↦ ⟨x, mem_core.mpr ⟨h, hx⟩⟩, ?_⟩
  rintro ⟨y, hy⟩
  exact ((hmin ⟨y, le_sum_of_mem_core hy, rfl⟩).trans_eq (sum_eq_of_mem_core hy)).antisymm (hx univ)

/-! In the majority game on three players the least total payoff is `3 / 2`, more than the worth
`1` of the grand coalition. If the empty coalition has positive worth, no payoff vector meets
every demand, so there is no least total payoff. -/

example : IsLeast {t | ∃ x : Fin 3 → ℝ,
    (∀ S : Finset (Fin 3), (if 2 ≤ S.card then (1 : ℝ) else 0) ≤ ∑ i ∈ S, x i) ∧
      ∑ i, x i = t} (3 / 2) := by
  refine ⟨⟨fun _ ↦ 1 / 2, fun S ↦ ?_, by norm_num⟩, ?_⟩
  · split_ifs with h
    · have h' : (2 : ℝ) ≤ S.card := by exact_mod_cast h
      rw [sum_const, nsmul_eq_mul]
      linarith
    · exact sum_nonneg fun _ _ ↦ by norm_num
  · rintro _ ⟨x, hx, rfl⟩
    have h₀ := hx {0, 1}
    have h₁ := hx {0, 2}
    have h₂ := hx {1, 2}
    simp +decide at h₀ h₁ h₂
    rw [Fin.sum_univ_three]
    linarith

example {v : Finset ι → ℝ} (hv : 0 < v ∅) :
    ¬ ∃ c, IsLeast {t | ∃ x : ι → ℝ,
      (∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i) ∧ ∑ i, x i = t} c := by
  rintro ⟨c, ⟨x, hx, -⟩, -⟩
  exact hv.not_ge (by simpa using hx ∅)

end TauCeti
