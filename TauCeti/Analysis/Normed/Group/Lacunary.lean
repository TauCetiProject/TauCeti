/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.Normed.Group.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums controlled by the reciprocals of a lacunary sequence

Let `a₀, …, a_{d-1}` be reals that are lacunary with ratio `K`, that is `K a_{i+1} ≤ aᵢ`, and
let `b > 0` be a virtual next term, `K b ≤ a_{d-1}`. If the vectors `tᵢ` of a seminormed group
satisfy `‖tᵢ‖ ≤ c / aᵢ` with `c ≥ 0`, then `(K - 1) ‖t₀ + ⋯ + t_{d-1}‖ ≤ c / b`: for `K > 1`
the `aᵢ` are positive, the bounds `c / aᵢ` grow geometrically and the last one dominates.

## Main results

* `TauCeti.lacunary_castSucc`: the first `d` terms of a lacunary family `a₀, …, a_d` are
  lacunary, and `a_d` is a virtual next term for them.
* `TauCeti.sub_one_mul_norm_sum_le_of_lacunary`: the bound
  `(K - 1) ‖∑ᵢ tᵢ‖ ≤ c / b`; for `1 < K` it gives `‖∑ᵢ tᵢ‖ ≤ c / ((K - 1) b)`.
-/

public section

open Finset

namespace TauCeti

/-- The first `d` terms of a family `a₀, …, a_d` that is lacunary with ratio `K`, that is
`K a_{i+1} ≤ aᵢ`, are lacunary with ratio `K`, and the last term is a virtual next term for them:
`K a_d ≤ a_{d-1}`. -/
theorem lacunary_castSucc {α : Type*} [Mul α] [LE α] {K : α} {d : ℕ} {a : Fin (d + 1) → α}
    (hlac : ∀ i j : Fin (d + 1), (j : ℕ) = i + 1 → K * a j ≤ a i) :
    (∀ i j : Fin d, (j : ℕ) = i + 1 → K * a j.castSucc ≤ a i.castSucc) ∧
      ∀ i : Fin d, (i : ℕ) + 1 = d → K * a (Fin.last d) ≤ a i.castSucc :=
  ⟨fun i j hij ↦ hlac _ _ (by rw [Fin.val_castSucc, Fin.val_castSucc, hij]),
    fun i hi ↦ hlac _ _ (by rw [Fin.val_last, Fin.val_castSucc, hi])⟩

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Sums controlled by the reciprocals of a lacunary sequence.** Let `a₀, …, a_{d-1}` satisfy
`K a_{i+1} ≤ aᵢ`, and let `b > 0` satisfy `K b ≤ a_{d-1}`. If `‖tᵢ‖ ≤ c / aᵢ` with `c ≥ 0`, then
`(K - 1) ‖∑ᵢ tᵢ‖ ≤ c / b`. For `K ≤ 1` this is trivial; for `K > 1` the hypotheses force every
`aᵢ` to be positive. -/
theorem sub_one_mul_norm_sum_le_of_lacunary {K c : ℝ} (hc : 0 ≤ c) {d : ℕ} (a : Fin d → ℝ)
    (b : ℝ) (t : Fin d → E) (hb : 0 < b) (hlac : ∀ i j : Fin d, (j : ℕ) = i + 1 → K * a j ≤ a i)
    (hlast : ∀ i : Fin d, (i : ℕ) + 1 = d → K * b ≤ a i) (ht : ∀ i, ‖t i‖ ≤ c / a i) :
    (K - 1) * ‖∑ i, t i‖ ≤ c / b := by
  rcases le_or_gt K 1 with hK | hK
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)).trans
      (div_nonneg hc hb.le)
  induction d generalizing b with
  | zero => simpa using div_nonneg hc hb.le
  | succ d ih =>
    have hb' : K * b ≤ a (Fin.last d) := hlast (Fin.last d) (by simp)
    have hal : 0 < a (Fin.last d) := (mul_pos (by linarith) hb).trans_le hb'
    have ih' := ih (fun i ↦ a i.castSucc) (a (Fin.last d)) (fun i ↦ t i.castSucc) hal
      (lacunary_castSucc hlac).1 (lacunary_castSucc hlac).2 fun i ↦ ht _
    rw [Fin.sum_univ_castSucc]
    calc (K - 1) * ‖∑ i : Fin d, t i.castSucc + t (Fin.last d)‖
        ≤ (K - 1) * ‖∑ i : Fin d, t i.castSucc‖ + (K - 1) * ‖t (Fin.last d)‖ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by linarith)
      _ ≤ c / a (Fin.last d) + (K - 1) * (c / a (Fin.last d)) :=
          add_le_add ih' (mul_le_mul_of_nonneg_left (ht _) (by linarith))
      _ = K * c / a (Fin.last d) := by ring
      _ ≤ c / b := by
          rw [div_le_div_iff₀ hal hb]
          nlinarith

end TauCeti
