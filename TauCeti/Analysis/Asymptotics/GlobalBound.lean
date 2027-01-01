/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# From local to global bounds by powers of the distance to a point

A function which is `O(‖x - x₀‖ ^ n)` at `x₀` and bounded by a multiple of a lower power
`‖x - x₀‖ ^ m` on the whole space is bounded by a multiple of `‖x - x₀‖ ^ n` on the whole space:
away from `x₀` the higher power dominates the lower one. For instance, the remainder
`g x - g x₀ - g' x₀ (x - x₀)` of a function with bounded difference quotients at `x₀` is bounded by
a multiple of `(x - x₀) ^ 2` everywhere as soon as it is near `x₀`.

## Main results

* `Asymptotics.IsBigO.top_norm_sub_pow_of_nhds`: the statement above, with bounds on the whole space
  expressed as `O` along the filter `⊤`.
* `Asymptotics.IsBigO.top_sub_sub_of_nhds`: the quadratic remainder bound above.
-/

public section

open Filter
open scoped Topology

namespace Asymptotics

/-- **A local bound by a higher power of the distance and a global bound by a lower one give a
global bound by the higher power.** If `f = O(‖x - x₀‖ ^ n)` at `x₀` and
`‖f x‖ ≤ K ‖x - x₀‖ ^ m` for all `x`, where `m ≤ n`, then `‖f x‖ ≤ C ‖x - x₀‖ ^ n` for all `x` and
some constant `C`. The bounds for all `x` are expressed as `O` along the filter `⊤`. -/
theorem IsBigO.top_norm_sub_pow_of_nhds {E F : Type*} [SeminormedAddCommGroup E]
    [Norm F] {f : E → F} {x₀ : E} {m n : ℕ} (hmn : m ≤ n)
    (h : f =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ n) (h' : f =O[⊤] fun x ↦ ‖x - x₀‖ ^ m) :
    f =O[⊤] fun x ↦ ‖x - x₀‖ ^ n := by
  have hnorm (x : E) (k : ℕ) : ‖‖x - x₀‖ ^ k‖ = ‖x - x₀‖ ^ k :=
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k)
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  obtain ⟨K, hK0, hK⟩ := h'.exists_nonneg
  refine isBigO_top.2 ⟨max C (K / r ^ (n - m)), fun x ↦ ?_⟩
  rw [hnorm]
  rcases lt_or_ge ‖x - x₀‖ r with hx | hx
  · have := hball x (mem_ball_iff_norm.2 hx)
    rw [hnorm] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  · calc ‖f x‖ ≤ K * ‖x - x₀‖ ^ m := by simpa only [hnorm] using isBigOWith_top.1 hK x
      _ = K / r ^ (n - m) * (r ^ (n - m) * ‖x - x₀‖ ^ m) := by field_simp
      _ ≤ K / r ^ (n - m) * (‖x - x₀‖ ^ (n - m) * ‖x - x₀‖ ^ m) := by gcongr
      _ = K / r ^ (n - m) * ‖x - x₀‖ ^ n := by rw [← pow_add, Nat.sub_add_cancel hmn]
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- A locally quadratic remainder after subtracting a continuous linear map is globally
quadratic if the difference quotients at the base point are bounded. -/
theorem IsBigO.top_sub_sub_of_nhds {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {g : E → F} {x₀ : E} {φ : E →L[𝕜] F} {L : ℝ}
    (h : (fun x ↦ g x - g x₀ - φ (x - x₀)) =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2)
    (hg : ∀ x, ‖g x - g x₀‖ ≤ L * ‖x - x₀‖) :
    (fun x ↦ g x - g x₀ - φ (x - x₀)) =O[⊤] fun x ↦ ‖x - x₀‖ ^ 2 := by
  refine IsBigO.top_norm_sub_pow_of_nhds one_le_two h (isBigO_top.2 ⟨L + ‖φ‖, fun x ↦ ?_⟩)
  rw [pow_one, _root_.norm_norm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hg x) (φ.le_opNorm _))

end Asymptotics
