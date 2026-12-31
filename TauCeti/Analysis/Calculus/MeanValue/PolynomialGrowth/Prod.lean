/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.MeanValue.PolynomialGrowth
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Polynomial growth in the second variable, uniformly in the first

If the derivative of a function `f (x, y)` on a product grows at most like `(1 + ‖y‖) ^ m`,
uniformly for `x` in a compact set, then `f` grows at most like `(1 + ‖y‖) ^ (m + 1)`, again
uniformly for `x` in that set. This is `Differentiable.norm_le_mul_one_add_norm_pow_succ` for the
slices `y ↦ f (x, y)`, whose values at `y = 0` are bounded by compactness.

## Main results

* `IsCompact.exists_norm_le_mul_one_add_norm_snd_pow_succ`: the bound on `f`.
-/

public section

/-- **Polynomial growth in the second variable from the derivative.** If `f` is differentiable at
every point over a compact set `K` and `‖Df(x, y)‖ ≤ C (1 + ‖y‖) ^ m` for `x ∈ K`, then there is a
constant `D` with `‖f (x, y)‖ ≤ D (1 + ‖y‖) ^ (m + 1)` for `x ∈ K`. -/
theorem IsCompact.exists_norm_le_mul_one_add_norm_snd_pow_succ {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {K : Set E}
    (hK : IsCompact K) {f : E × F → G} (hf : ∀ z, z.1 ∈ K → DifferentiableAt 𝕜 f z) {C : ℝ} {m : ℕ}
    (hC : ∀ z, z.1 ∈ K → ‖fderiv 𝕜 f z‖ ≤ C * (1 + ‖z.2‖) ^ m) :
    ∃ D : ℝ, ∀ z, z.1 ∈ K → ‖f z‖ ≤ D * (1 + ‖z.2‖) ^ (m + 1) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun x ↦ f (x, 0)) fun x hx ↦
    ((hf (x, 0) hx).continuousAt.comp (f := fun x ↦ (x, (0 : F)))
      (by fun_prop)).continuousWithinAt
  refine ⟨M + C, fun z hz ↦ ?_⟩
  refine (Differentiable.norm_le_mul_one_add_norm_pow_succ (𝕜 := 𝕜) (f := fun y ↦ f (z.1, y))
    (fun y ↦ (hf (z.1, y) hz).comp y (hasFDerivAt_prodMk_right z.1 y).differentiableAt) (C := C)
    (m := m) (fun y ↦ ?_) z.2).trans (by gcongr; exact hM _ hz)
  rw [TauCeti.fderiv_slice_right (hf (z.1, y) hz)]
  exact (ContinuousLinearMap.opNorm_comp_inr_le _).trans (hC (z.1, y) hz)
