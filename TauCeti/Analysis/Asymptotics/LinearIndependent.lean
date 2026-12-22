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

If `u₁ z = z ^ k₁ a + o(z ^ k₁)` and `u₂ w = w ^ k₂ b + o(w ^ k₂)` with `a`, `b` linearly
independent, then `u₁ z = u₂ w` near the origin only for `z = w = 0`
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

/-- Two branches `u₁ z = z ^ k₁ a + o(z ^ k₁)` and `u₂ w = w ^ k₂ b + o(w ^ k₂)` with linearly
independent leading vectors `a` and `b` meet near the origin only at `(0, 0)`. -/
theorem eventually_apply_eq_apply_imp_eq_zero {a b : E} (hab : LinearIndependent 𝕜 ![a, b])
    {u₁ u₂ : 𝕜 → E} {k₁ k₂ : ℕ}
    (hu₁ : (fun z => u₁ z - z ^ k₁ • a) =o[𝓝 0] fun z => z ^ k₁)
    (hu₂ : (fun w => u₂ w - w ^ k₂ • b) =o[𝓝 0] fun w => w ^ k₂) :
    ∀ᶠ p in 𝓝 (0 : 𝕜 × 𝕜), u₁ p.1 = u₂ p.2 → p = 0 := by
  -- The lower bound `max ‖s‖ ‖t‖ ≤ K ‖s a + t b‖`: `(s, t) ↦ s a + t b` is injective.
  obtain ⟨K, -, hK⟩ := ((LinearMap.toSpanSingleton 𝕜 E a).coprod
      (LinearMap.toSpanSingleton 𝕜 E b)).exists_antilipschitzWith <| LinearMap.ker_eq_bot'.2
    fun x hx => Prod.ext_iff.2 (LinearIndependent.pair_iff.1 hab x.1 x.2 (by simpa using hx))
  have hlow (s t : 𝕜) : max ‖s‖ ‖t‖ ≤ K * ‖s • a + t • b‖ := by
    simpa [Prod.norm_def] using ZeroHomClass.bound_of_antilipschitz _ hK (s, t)
  -- Both remainders are at most `ε` times their leading terms, with `2 K ε < 1`.
  obtain ⟨ε, hε, hKε⟩ := exists_pos_mul_lt one_pos (2 * (K : ℝ))
  filter_upwards [(continuous_fst.tendsto (0 : 𝕜 × 𝕜)).eventually (hu₁.def hε),
    (continuous_snd.tendsto (0 : 𝕜 × 𝕜)).eventually (hu₂.def hε)] with ⟨z, w⟩ hp₁ hp₂ heq
  simp only [norm_pow] at hp₁ hp₂ heq
  set X := max (‖z‖ ^ k₁) (‖w‖ ^ k₂)
  have h₁ : ‖u₁ z - z ^ k₁ • a‖ ≤ ε * X := hp₁.trans (by gcongr; exact le_max_left _ _)
  have h₂ : ‖u₂ w - w ^ k₂ • b‖ ≤ ε * X := hp₂.trans (by gcongr; exact le_max_right _ _)
  have hX : X ≤ 2 * K * ε * X := by
    calc X ≤ K * ‖z ^ k₁ • a + (-w ^ k₂) • b‖ := by simpa [X] using hlow (z ^ k₁) (-w ^ k₂)
      _ = K * ‖(u₂ w - w ^ k₂ • b) - (u₁ z - z ^ k₁ • a)‖ := by rw [heq]; congr 2; module
      _ ≤ K * (ε * X + ε * X) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)
      _ = 2 * K * ε * X := by ring
  have hX0 : X ≤ 0 := by nlinarith [show 0 ≤ X by positivity]
  have hz0 : ‖z‖ ^ k₁ = 0 := le_antisymm ((le_max_left _ _).trans hX0) (by positivity)
  have hw0 : ‖w‖ ^ k₂ = 0 := le_antisymm ((le_max_right _ _).trans hX0) (by positivity)
  exact Prod.ext (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hz0))
    (norm_eq_zero.1 (eq_zero_of_pow_eq_zero hw0))

end LinearIndependent
