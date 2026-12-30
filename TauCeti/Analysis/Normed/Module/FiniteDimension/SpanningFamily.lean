/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Continuous families of spanning vectors control operator norms

If finitely many vectors `e i` span a normed space, the values `A (e i)` of a continuous linear map
control its operator norm (`TauCeti.exists_sq_opNorm_le_mul_sum_sq`). Here the vectors depend
continuously on a parameter `x`, and the constant is uniform for `x` in a compact set
(`IsCompact.exists_sq_opNorm_le_mul_sum_sq`). A frame of the tangent bundle over a
compact subset of a chart is an example.

The bound at one parameter persists nearby, with a larger constant, because the values `A (e i x)`
change by at most `‖A‖ ‖e i x - e i x₀‖`, which is absorbed. Compactness gives a common constant.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- **A continuous spanning family controls operator norms**, uniformly on compact sets:
`‖A‖² ≤ C ∑ i, ‖A (e i x)‖²` for all `x ∈ K` and all continuous linear maps `A`. -/
theorem _root_.IsCompact.exists_sq_opNorm_le_mul_sum_sq {𝕜 X κ F G : Type*}
    [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [TopologicalSpace X] [Fintype κ] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {K : Set X} (hK : IsCompact K) {e : κ → X → F}
    (he : ∀ i, ContinuousOn (e i) K)
    (hspan : ∀ x ∈ K, Submodule.span 𝕜 (range fun i ↦ e i x) = ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ A : F →L[𝕜] G, ‖A‖ ^ 2 ≤ C * ∑ i, ‖A (e i x)‖ ^ 2 := by
  refine hK.induction_on (p := fun s ↦ ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ A : F →L[𝕜] G,
    ‖A‖ ^ 2 ≤ C * ∑ i, ‖A (e i x)‖ ^ 2) ⟨0, le_rfl, by simp⟩
    (fun s t hst ⟨C, hC, h⟩ ↦ ⟨C, hC, fun x hx ↦ h x (hst hx)⟩) ?_ fun x₀ hx₀ ↦ ?_
  · rintro s t ⟨C, hC, hs⟩ ⟨D, -, ht⟩
    refine ⟨max C D, hC.trans (le_max_left _ _), fun x hx A ↦ ?_⟩
    rcases hx with hx | hx
    · exact (hs x hx A).trans (by gcongr; exact le_max_left _ _)
    · exact (ht x hx A).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨C, hC, h⟩ := TauCeti.exists_sq_opNorm_le_mul_sum_sq (𝕜 := 𝕜) (G := G) fun i ↦ e i x₀
  -- Near `x₀` the vectors move so little that the change of the values of `A` can be absorbed.
  have hlim : Tendsto (fun x ↦ ∑ i, ‖e i x - e i x₀‖ ^ 2) (𝓝[K] x₀) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      (((he i x₀ hx₀).tendsto.sub_const (e i x₀)).norm.pow 2)
  refine ⟨_, hlim.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (4 * C)), 4 * C,
    by positivity, fun x hx A ↦ ?_⟩
  have h1 : ‖A‖ ^ 2 ≤ C * ∑ i, ‖A (e i x₀)‖ ^ 2 :=
    h Finset.univ (by simpa using hspan x₀ hx₀) A
  have h2 : ∑ i, ‖A (e i x₀)‖ ^ 2 ≤
      2 * ∑ i, ‖A (e i x)‖ ^ 2 + 2 * ‖A‖ ^ 2 * ∑ i, ‖e i x - e i x₀‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h3 : ‖A (e i x₀)‖ ≤ ‖A (e i x)‖ + ‖A‖ * ‖e i x - e i x₀‖ := by
      have h4 := norm_sub_le (A (e i x)) (A (e i x - e i x₀))
      rw [← map_sub, sub_sub_cancel] at h4
      exact h4.trans (add_le_add_right (A.le_opNorm _) _)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
      sq_nonneg (‖A (e i x)‖ - ‖A‖ * ‖e i x - e i x₀‖)]
  have h5 : 4 * C * ∑ i, ‖e i x - e i x₀‖ ^ 2 ≤ 1 := by
    have h6 := (lt_div_iff₀ (by positivity)).1
      (show ∑ i, ‖e i x - e i x₀‖ ^ 2 < 1 / (4 * C) from hx)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hC.le, mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖A‖)]

end TauCeti
