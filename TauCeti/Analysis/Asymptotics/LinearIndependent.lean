/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

-- Proof-only: an injective linear map out of `𝕜 × 𝕜` is antilipschitz.
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isolated coincidences of branches with independent leading vectors

If `u₁ z = z ^ k₁ a + O(z ^ (k₁ + 1))` and `u₂ w = w ^ k₂ b + O(w ^ (k₂ + 1))` with `a`, `b`
linearly independent, then `u₁ z = u₂ w` near the origin only for `z = w = 0`
(`LinearIndependent.eventually_apply_eq_apply_imp_eq_zero`). The proof is the lower bound
`‖λ a + μ b‖ ≥ c max ‖λ‖ ‖μ‖` for independent `a`, `b`, against which the remainders are of higher
order.

This is the isolation of two transverse branches of a pseudoholomorphic curve through a point;
branches with a common tangent line are treated in `TauCeti.Analysis.Analytic.PowBranch`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E (local behaviour of branches and positivity of
  intersections).
-/

public section

open Filter Asymptotics
open scoped Topology

namespace LinearIndependent

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Two branches `u₁ z = z ^ k₁ a + O(z ^ (k₁ + 1))` and `u₂ w = w ^ k₂ b + O(w ^ (k₂ + 1))` with
linearly independent leading vectors `a` and `b` meet near the origin only at `(0, 0)`. -/
theorem eventually_apply_eq_apply_imp_eq_zero {a b : E} (hab : LinearIndependent 𝕜 ![a, b])
    {u₁ u₂ : 𝕜 → E} {k₁ k₂ : ℕ}
    (hu₁ : (fun z => u₁ z - z ^ k₁ • a) =O[𝓝 0] fun z => z ^ (k₁ + 1))
    (hu₂ : (fun w => u₂ w - w ^ k₂ • b) =O[𝓝 0] fun w => w ^ (k₂ + 1)) :
    ∀ᶠ p in 𝓝 (0 : 𝕜 × 𝕜), u₁ p.1 = u₂ p.2 → p = 0 := by
  -- The lower bound `max ‖s‖ ‖t‖ ≤ K ‖s a + t b‖`: `(s, t) ↦ s a + t b` is injective.
  obtain ⟨K, -, hK⟩ := ((LinearMap.toSpanSingleton 𝕜 E a).coprod
      (LinearMap.toSpanSingleton 𝕜 E b)).exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2
    fun x hx => Prod.ext_iff.2 (LinearIndependent.pair_iff.1 hab x.1 x.2 (by simpa using hx))
  have hlow (s t : 𝕜) : max ‖s‖ ‖t‖ ≤ K * ‖s • a + t • b‖ := by
    simpa [Prod.norm_def] using ZeroHomClass.bound_of_antilipschitz _ hK (s, t)
  obtain ⟨C₁, hC₁⟩ := hu₁.bound
  obtain ⟨C₂, hC₂⟩ := hu₂.bound
  obtain ⟨ρ, hρ, hKρ⟩ := exists_pos_mul_lt one_pos (K * (|C₁| + |C₂|))
  -- Against a bound `X` on `‖x‖ ^ k`, a remainder of order `k + 1` is smaller by the factor `ρ`.
  have hrem {x : 𝕜} {k : ℕ} {C X : ℝ} {r : E} (hx : ‖x‖ < ρ) (hX : ‖x‖ ^ k ≤ X)
      (hr : ‖r‖ ≤ C * ‖x ^ (k + 1)‖) : ‖r‖ ≤ |C| * ρ * X := by
    have := mul_le_mul hX hx.le (norm_nonneg x) ((by positivity : 0 ≤ ‖x‖ ^ k).trans hX)
    calc _ ≤ C * (‖x‖ ^ k * ‖x‖) := by rwa [norm_pow, pow_succ] at hr
      _ ≤ |C| * (X * ρ) := mul_le_mul (le_abs_self _) this (by positivity) (abs_nonneg _)
      _ = |C| * ρ * X := by ring
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜 × 𝕜) hρ,
    (continuous_fst.tendsto (0 : 𝕜 × 𝕜)).eventually hC₁,
    (continuous_snd.tendsto (0 : 𝕜 × 𝕜)).eventually hC₂] with ⟨z, w⟩ hp hp₁ hp₂ heq
  simp only [mem_ball_zero_iff] at hp hp₁ hp₂ heq
  set X := max (‖z‖ ^ k₁) (‖w‖ ^ k₂)
  have h₁ : ‖u₁ z - z ^ k₁ • a‖ ≤ |C₁| * ρ * X :=
    hrem ((norm_fst_le (z, w)).trans_lt hp) (le_max_left _ _) hp₁
  have h₂ : ‖u₂ w - w ^ k₂ • b‖ ≤ |C₂| * ρ * X :=
    hrem ((norm_snd_le (z, w)).trans_lt hp) (le_max_right _ _) hp₂
  have hX : X ≤ K * (|C₁| + |C₂|) * ρ * X := by
    calc X ≤ K * ‖z ^ k₁ • a + (-w ^ k₂) • b‖ := by simpa [X] using hlow (z ^ k₁) (-w ^ k₂)
      _ = K * ‖(u₂ w - w ^ k₂ • b) - (u₁ z - z ^ k₁ • a)‖ := by rw [heq]; congr 2; module
      _ ≤ K * (|C₂| * ρ * X + |C₁| * ρ * X) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)
      _ = K * (|C₁| + |C₂|) * ρ * X := by ring
  have hX0 : X ≤ 0 := by nlinarith [show 0 ≤ X by positivity]
  have hz0 : ‖z‖ ^ k₁ = 0 := le_antisymm ((le_max_left _ _).trans hX0) (by positivity)
  have hw0 : ‖w‖ ^ k₂ = 0 := le_antisymm ((le_max_right _ _).trans hX0) (by positivity)
  exact Prod.ext (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hz0))
    (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hw0))

end LinearIndependent
