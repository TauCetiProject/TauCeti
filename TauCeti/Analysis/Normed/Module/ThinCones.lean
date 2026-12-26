/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Thin cones around transverse subspaces

Let `T : E × W →L[𝕜] V` and `T' : E' × W' →L[𝕜] V` be continuous linear maps, with `E` and `E'` of
finite dimension, such that `T (x, 0) = T' (x', 0)` only for `x = 0` and `x' = 0`. If `T` and `T'`
are injective, this says that the subspaces `T (E × 0)` and `T' (E' × 0)` meet only in the origin.
Then the cones `{T (x, w) | ‖w‖ ≤ δ ‖x‖}` and `{T' (x', w') | ‖w'‖ ≤ δ ‖x'‖}` around these
subspaces meet only in the origin too, for `δ > 0` small
(`TauCeti.eventually_forall_eq_zero_of_apply_eq_apply`): the map `(x, x') ↦ T (x, 0) - T' (x', 0)`
is bounded below, and a point in both cones makes it small.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E E' W W' V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup W'] [NormedSpace 𝕜 W']
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Thin cones around two finite-dimensional subspaces which meet only in the origin meet only in
the origin. -/
theorem eventually_forall_eq_zero_of_apply_eq_apply {T : E × W →L[𝕜] V} {T' : E' × W' →L[𝕜] V}
    (h : ∀ x x', T (x, 0) = T' (x', 0) → x = 0 ∧ x' = 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x w x' w', ‖w‖ ≤ δ * ‖x‖ → ‖w'‖ ≤ δ * ‖x'‖ →
      T (x, w) = T' (x', w') → x = 0 ∧ x' = 0 := by
  let A : E × E' →ₗ[𝕜] V :=
    (T.toLinearMap ∘ₗ .inl 𝕜 E W).coprod (-(T'.toLinearMap ∘ₗ .inl 𝕜 E' W'))
  have hA (x : E) (x' : E') : A (x, x') = T (x, 0) - T' (x', 0) := by simp [A, sub_eq_add_neg]
  have hker : LinearMap.ker A = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun ⟨x, x'⟩ hx ↦ ?_
    rw [hA, sub_eq_zero] at hx
    exact Prod.mk_eq_zero.2 (h x x' hx)
  obtain ⟨C, -, hC⟩ := A.exists_antilipschitzWith hker
  set B : ℝ := ‖T‖ + ‖T'‖
  have hlim : Tendsto (fun δ : ℝ ↦ C * (B * δ)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ ↦ C * (B * δ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin]
    with δ hδ (hδ0 : 0 < δ) x w x' w' hw hw' hT
  have hle : ‖A (x, x')‖ ≤ B * δ * ‖(x, x')‖ := by
    have hAT : A (x, x') = T' (0, w') - T (0, w) := by
      rw [hA, sub_eq_sub_iff_add_eq_add, ← map_add, ← map_add]
      simpa [add_comm] using hT
    have h1 : ‖T (0, w)‖ ≤ ‖T‖ * (δ * ‖(x, x')‖) := by
      refine (T.le_opNorm (0, w)).trans ?_
      gcongr
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg w)]
      exact hw.trans (by gcongr; exact norm_fst_le (x, x'))
    have h2 : ‖T' (0, w')‖ ≤ ‖T'‖ * (δ * ‖(x, x')‖) := by
      refine (T'.le_opNorm (0, w')).trans ?_
      gcongr
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg w')]
      exact hw'.trans (by gcongr; exact norm_snd_le (x, x'))
    calc _ ≤ ‖T' (0, w')‖ + ‖T (0, w)‖ := hAT ▸ norm_sub_le _ _
      _ ≤ _ := by linarith
  have hC' : ‖(x, x')‖ ≤ C * ‖A (x, x')‖ := by
    simpa using hC.le_mul_dist (x, x') 0
  have h0 : ‖(x, x')‖ ≤ C * (B * δ) * ‖(x, x')‖ :=
    hC'.trans ((mul_le_mul_of_nonneg_left hle C.coe_nonneg).trans_eq (by ring))
  have hn : ‖(x, x')‖ = 0 := by nlinarith [norm_nonneg (x, x')]
  exact Prod.mk_eq_zero.1 (norm_eq_zero.1 hn)

end TauCeti
