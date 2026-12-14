/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum

/-!
# Half-space covers from the effective domain

* `TauCeti.exists_closedBall_compl_subset_iUnion_inner` uses directions in the effective domain
  near zero to cover the exterior of a ball by finitely many half-spaces.
-/

public section

namespace TauCeti

open Set
open scoped RealInnerProductSpace

/-- If `Λ t < ⊤` for all `t` near zero, then for every `L` the exterior of
some closed ball is covered by finitely many half-spaces `⟪wⱼ, x⟫ ≥ rⱼ + L` with `Λ wⱼ ≤ rⱼ`. -/
theorem exists_closedBall_compl_subset_iUnion_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Λ : E → EReal}
    (h0 : (0 : E) ∈ interior {t | Λ t < ⊤}) (L : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ℝ) (w : ι → E) (r : ι → ℝ),
      (∀ j, Λ (w j) ≤ r j) ∧
        (Metric.closedBall (0 : E) R)ᶜ ⊆ ⋃ j, {x | r j + L ≤ ⟪w j, x⟫} := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0)
  set b := stdOrthonormalBasis ℝ E
  set δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  -- The `2 d` test vectors `± δ bᵢ` lie in the ball, where `Λ` avoids `⊤`.
  set w : Fin (Module.finrank ℝ E) × Bool → E := fun j ↦ if j.2 then δ • b j.1 else -(δ • b j.1)
  have hw (j) : Λ (w j) ≠ ⊤ := by
    refine (hball (mem_ball_zero_iff.2 ?_)).ne
    have : ‖w j‖ = δ := by
      simp only [w]
      split_ifs <;> simp [norm_smul, b.orthonormal.1 j.1, abs_of_pos hδ]
    rw [this]
    exact half_lt_self hρ
  set r : Fin (Module.finrank ℝ E) × Bool → ℝ := fun j ↦ (Λ (w j)).toReal
  set R := (|L| + ∑ j, |r j|) / δ
  refine ⟨Fin (Module.finrank ℝ E) × Bool, inferInstance,
    Fintype.card (Fin (Module.finrank ℝ E)) * R, w, r,
    fun j ↦ EReal.le_coe_toReal (hw j), ?_⟩
  intro x hx
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
  have hbound (j) : ⟪w j, x⟫ < δ * R := by
    rw [show δ * R = |L| + ∑ j, |r j| from mul_div_cancel₀ _ hδ.ne']
    exact (hnot j).trans_le (by
      rw [add_comm]
      exact add_le_add (le_abs_self L) ((le_abs_self _).trans
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (r i)) (Finset.mem_univ j))))
  apply hx
  rw [mem_closedBall_zero_iff]
  have hi (i) : ‖⟪b i, x⟫‖ ≤ R := by
    have h1 := hbound (i, true)
    have h2 := hbound (i, false)
    simp only [w, ite_true, Bool.false_eq_true, ite_false, real_inner_smul_left,
      inner_neg_left] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  refine (b.norm_le_sum_norm_inner x).trans ((Finset.sum_le_sum fun i _ ↦ hi i).trans_eq ?_)
  simp

end TauCeti
