/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Inner products of weakly and strongly convergent sequences

If `u n` converges weakly to `z` and `v n` converges in norm to `w` in an inner product space,
then `⟪u n, v n⟫ → ⟪z, w⟫` (`Filter.Tendsto.inner_of_toWeakSpace`). The weakly convergent sequence
is norm bounded, so its pairing with the null sequence `v n - w` vanishes, and its pairing with
the fixed vector `w` converges by weak convergence. Weak convergence of `u` to `z` is convergence
of `toWeakSpace 𝕜 E ∘ u` to `toWeakSpace 𝕜 E z` in Mathlib's weak topology `WeakSpace 𝕜 E`.

This identifies weak limits in the demiclosedness principle for nonexpansive maps and in the
weak–strong sequential closedness of maximal monotone sets.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Weak–strong sequential continuity of the inner product.** If `u n` converges weakly to `z`
and `v n` converges in norm to `w`, then `⟪u n, v n⟫ → ⟪z, w⟫`. -/
theorem Filter.Tendsto.inner_of_toWeakSpace {u v : ℕ → E} {z w : E}
    (hu : Tendsto (fun n ↦ toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E z)))
    (hv : Tendsto v atTop (𝓝 w)) : Tendsto (fun n ↦ ⟪u n, v n⟫_𝕜) atTop (𝓝 ⟪z, w⟫_𝕜) := by
  -- The pairing of the bounded sequence `u n` with the null sequence `v n - w` vanishes.
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hu.isBounded_range_of_toWeakSpace
  have h₁ : Tendsto (fun n ↦ ⟪u n, v n - w⟫_𝕜) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul C)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ (mem_range_self n)) (norm_nonneg _))
  -- The pairing with the fixed vector `w` converges by weak convergence.
  have h₂ : Tendsto (fun n ↦ ⟪u n, w⟫_𝕜) atTop (𝓝 ⟪z, w⟫_𝕜) := by
    simpa only [Function.comp_def, innerSL_apply_apply, inner_conj_symm] using
      (RCLike.continuous_conj.tendsto _).comp
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu (innerSL 𝕜 w))
  simpa only [zero_add, ← inner_add_right, sub_add_cancel] using h₁.add h₂
