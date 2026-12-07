/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Approximation numbers and common kernels of functionals

On an inner product space `E`, complete or not, the approximation number `aₙ(T)` of a bounded
linear map `T : E →L[𝕜] F` is at most the norm of `T` restricted to the common kernel of any `n`
continuous linear functionals (`ContinuousLinearMap.singularValue_le_nnnorm_comp_iInf_ker`).

When the functionals are `⟪vᵢ, ·⟫` the common kernel is `Vᗮ` for `V` spanned by the `vᵢ`, and this
is `ContinuousLinearMap.singularValue_le_nnnorm_comp_orthogonal`. A general functional need not
have this form when `E` is incomplete, but it is a limit of such functionals
(`InnerProductSpace.denseRange_innerSL`). If each `Lᵢ` is within `η` of `⟪vᵢ, ·⟫`, a vector `x` of
`Vᗮ` has `|Lᵢ x| ≤ η ‖x‖`, so a vector `u` with the same information and `‖u‖ = O(η ‖x‖)` (from a
bounded right inverse of the information map on its finite-dimensional range) moves `x` into the
common kernel; letting `η → 0` gives the bound.

## Main results

* `ContinuousLinearMap.singularValue_le_nnnorm_comp_iInf_ker`: `aₙ(T) ≤ ‖T|_K‖` for `K` the
  common kernel of `n` continuous linear functionals.
-/

public section

open scoped NNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Common-kernel bound for approximation numbers.** On an inner product space, complete or
not, `aₙ(T)` is at most the norm of `T` restricted to the common kernel of `n` continuous linear
functionals. -/
theorem singularValue_le_nnnorm_comp_iInf_ker (T : E →L[𝕜] F) {n : ℕ}
    (L : Fin n → StrongDual 𝕜 E) :
    T.singularValue n ≤ ‖T ∘L (⨅ i, LinearMap.ker (L i : E →ₗ[𝕜] 𝕜)).subtypeL‖₊ := by
  set K := ⨅ i, LinearMap.ker (L i : E →ₗ[𝕜] 𝕜)
  set c := ‖T ∘L K.subtypeL‖₊
  have hc (y : E) (hy : ∀ i, L i y = 0) : ‖T y‖ ≤ c * ‖y‖ :=
    (T ∘L K.subtypeL).le_opNorm ⟨y, Submodule.mem_iInf _ |>.2 fun i ↦ LinearMap.mem_ker.2 (hy i)⟩
  -- A bounded right inverse `g` of the information map `N` on its finite-dimensional range.
  set N : E →L[𝕜] (Fin n → 𝕜) := ContinuousLinearMap.pi L
  obtain ⟨g, hg⟩ := N.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  -- Approximate each `L i` by `⟪v i, ·⟫` within `η`, with `(c + ‖T‖) ‖g‖ η ≤ δ`.
  set M : ℝ := (c + ‖T‖) * ‖g‖
  set η : ℝ := δ / (M + 1)
  have hη : 0 < η := by positivity
  have hMη : M * η ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [NNReal.coe_nonneg δ]
  choose v hv using fun i ↦ Metric.denseRange_iff.1 InnerProductSpace.denseRange_innerSL (L i) η hη
  set V := Submodule.span 𝕜 (Set.range v)
  have hV : Module.rank 𝕜 V ≤ n :=
    (rank_span_le _).trans <| by simpa using Cardinal.mk_range_le_lift (f := v)
  refine (T.singularValue_le_nnnorm_comp_orthogonal hV).trans
    (opNNNorm_le_bound _ _ fun ⟨x, hx⟩ ↦ NNReal.coe_le_coe.1 ?_)
  suffices key : ‖T x‖ ≤ (c + δ) * ‖x‖ by simpa using key
  -- On `Vᗮ` each `L i x` is small, and so is the information `N x`.
  have hNx : ‖N x‖ ≤ η * ‖x‖ := pi_norm_le_iff_of_nonneg (by positivity) |>.2 fun i ↦ by
    have h0 : ⟪v i, x⟫_𝕜 = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx
    calc ‖N x i‖ = ‖(L i - innerSL 𝕜 (v i)) x‖ := by
          rw [sub_apply, innerSL_apply_apply, h0, sub_zero, pi_apply]
      _ ≤ ‖L i - innerSL 𝕜 (v i)‖ * ‖x‖ := le_opNorm _ _
      _ ≤ η * ‖x‖ := by gcongr; exact (dist_eq_norm (L i) _ ▸ hv i).le
  -- The vector `u` carries the information of `x`, so `x - u` lies in the common kernel.
  set u := g ⟨N x, LinearMap.mem_range_self _ x⟩
  have hu : N u = N x := by
    simpa only [u, comp_apply, coe_codRestrict_apply, id_apply] using
      congrArg Subtype.val (DFunLike.congr_fun hg ⟨N x, LinearMap.mem_range_self _ x⟩)
  have hu' : ‖u‖ ≤ ‖g‖ * (η * ‖x‖) := (g.le_opNorm _).trans (by gcongr; exact hNx)
  have hy (i : Fin n) : L i (x - u) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [N, pi_apply] using (congrFun hu i).symm
  calc ‖T x‖ = ‖T (x - u) + T u‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ c * ‖x - u‖ + ‖T‖ * ‖u‖ := norm_add_le_of_le (hc _ hy) (T.le_opNorm u)
    _ ≤ c * (‖x‖ + ‖u‖) + ‖T‖ * ‖u‖ := by gcongr; exact norm_sub_le _ _
    _ = c * ‖x‖ + (c + ‖T‖) * ‖u‖ := by ring
    _ ≤ c * ‖x‖ + (c + ‖T‖) * (‖g‖ * (η * ‖x‖)) := by gcongr
    _ = c * ‖x‖ + M * η * ‖x‖ := by ring
    _ ≤ (c + δ) * ‖x‖ := by nlinarith [norm_nonneg x]

end ContinuousLinearMap
