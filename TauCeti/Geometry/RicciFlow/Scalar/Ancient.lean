/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Scalar.Positivity

/-!
# Scalar curvature on compact ancient and eternal Ricci flows

The compact scalar lower bound implies nonnegative scalar curvature on every
slice of an ancient flow. Strong scalar positivity and the finite-slab lifetime
bound imply that a compact connected eternal flow is Ricci-flat at every time
and that its metric is independent of time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 4.1.
* P. Topping, *Lectures on the Ricci Flow*, Chapter 3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.IsRicciFlowOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]
  {r : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- Every compact ancient Ricci flow has nonnegative scalar curvature, including its terminal
slice. -/
theorem scalarCurvature_nonneg_of_Iic {T : ℝ} (hflow : IsRicciFlowOn r (Iic T))
    {t : ℝ} (ht : t ≤ T) (x : M) : 0 ≤ (r t).scalarCurvature x := by
  by_contra! hneg
  let n : ℝ := Module.finrank ℝ E
  let δ := n / (-(r t).scalarCurvature x) + 1
  have hδ : 0 < δ := add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (neg_pos.mpr hneg).le)
    zero_lt_one
  have ha : t - δ < t := sub_lt_self t hδ
  have hs : Icc (t - δ) t ⊆ Iic T := by
    intro s hs
    exact hs.2.trans ht
  have hslab := hflow.mono hs
  have hlower := hslab.neg_finrank_div_two_mul_time_le_scalarCurvature ha x
  rw [sub_sub_cancel] at hlower
  have hmul := (div_le_iff₀ (mul_pos (by norm_num) hδ)).mp hlower
  have hident : (r t).scalarCurvature x * δ = -n + (r t).scalarCurvature x := by
    dsimp only [δ]
    field_simp [hneg.ne]
  rw [mul_left_comm, hident] at hmul
  have hn : 0 ≤ n := by positivity
  linarith only [hmul, hn, hneg]

section Eternal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [CompactSpace N] [PreconnectedSpace N]
  {g : ℝ → ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (TangentSpace 𝓘(ℝ, F) : N → Type _)}

private theorem scalarCurvature_eq_zero_of_univ (hflow : IsRicciFlowOn g univ) (t : ℝ) (x : N) :
    (g t).scalarCurvature x = 0 := by
  have hnonneg (s : ℝ) (y : N) : 0 ≤ (g s).scalarCurvature y :=
    (hflow.mono (subset_univ (Iic s))).scalarCurvature_nonneg_of_Iic le_rfl y
  refine le_antisymm (le_of_not_gt ?_) (hnonneg t x)
  intro hp
  let a := t + 1
  have hta : t < a := by dsimp only [a]; linarith
  have hpositive := (hflow.mono (subset_univ (Icc t a))).scalarCurvature_positive_at_later_time
    hta (fun s _ ↦ hnonneg s) x hp
  obtain ⟨p, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
    (g a).continuous_scalarCurvature.continuousOn
  let ρ := (g a).scalarCurvature p
  let b := a + Module.finrank ℝ F / (2 * ρ)
  have : Nonempty N := ⟨x⟩
  have hslab := hflow.mono (subset_univ (Icc a b))
  have h := hslab.elapsed_lt_finrank_div_two_mul_of_scalarCurvature_ge
    (hpositive p) (fun y ↦ hmin (mem_univ y))
  exact (lt_irrefl (Module.finrank ℝ F / (2 * ρ) : ℝ))
    (by simpa only [b, add_sub_cancel_left] using h)

/-- A compact connected eternal Ricci flow is Ricci-flat at every time and stationary. -/
theorem ricciFlat_and_eq_of_univ (hflow : IsRicciFlowOn g univ) {a : ℝ} :
    (∀ s, g s = g a) ∧ ∀ t x, (g t).ricciTensor x = 0 := by
  by_cases hN : Nonempty N
  · let x : N := Classical.choice hN
    have hnonneg (t : ℝ) (y : N) : 0 ≤ (g t).scalarCurvature y :=
      (scalarCurvature_eq_zero_of_univ hflow t y).ge
    constructor
    · intro s
      have hslab := hflow.mono (subset_univ (Icc (min s a) (max s a)))
      have hconst := hslab.metric_eq_of_scalarCurvature_zero_at_later_time
        (fun t _ ↦ hnonneg t) (scalarCurvature_eq_zero_of_univ hflow (max s a) x)
      exact (hconst s ⟨min_le_left _ _, le_max_left _ _⟩).trans
        (hconst a ⟨min_le_right _ _, le_max_right _ _⟩).symm
    · intro t y
      have ht : t < t + 1 := lt_add_one t
      have hslab := hflow.mono (subset_univ (Icc t (t + 1)))
      exact hslab.ricciTensor_eq_zero_of_scalarCurvature_zero_at_later_time ht
        (fun s _ ↦ hnonneg s) (scalarCurvature_eq_zero_of_univ hflow (t + 1) x)
        (left_mem_Icc.mpr ht.le) y
  · have : IsEmpty N := not_nonempty_iff.mp hN
    exact ⟨fun _ ↦ by ext x; exact isEmptyElim x, fun _ x ↦ isEmptyElim x⟩

end Eternal

end TauCeti.IsRicciFlowOn
