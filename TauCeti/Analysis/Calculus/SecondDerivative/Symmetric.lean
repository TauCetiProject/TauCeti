/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.FDeriv.Basic

/-!
# The second derivative is always symmetric

Mathlib's theorems on the symmetry of the second derivative of `f` at `x` assume that `f` is
differentiable at the points of a neighbourhood of `x`, or of a convex set with `x` in its closure.
For the second derivative `fderiv 𝕜 (fderiv 𝕜 f) x` over `ℝ` or `ℂ` no such assumption is needed:
since `fderiv 𝕜 f` is `0` at the points where `f` is not differentiable, the existence of a nonzero
second derivative forces `f` to be differentiable at enough points near `x`.

## Main results

* `TauCeti.isSymmSndFDerivAt`: over `ℝ` or `ℂ`, `fderiv 𝕜 (fderiv 𝕜 f) x` is symmetric for every
  map `f` and every point `x`.
* `TauCeti.second_derivative_symmetric_of_eventually_of_ne_zero`: over `ℝ`, a derivative at `x` of
  `f'` is symmetric if `f' y` is the derivative of `f` at every point `y` near `x` with `f' y ≠ 0`.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

section Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `c * ‖u‖ < ℓ u` for some `u`, then the part in a ball about `x` of the convex cone
`c * dist y x ≤ ℓ (y - x)` with apex `x` is convex, has nonempty interior, and does not contain `x`
in its interior. This is the domain on which the next theorem compares second differences. -/
private theorem convex_cone_inter_ball {ℓ : E →L[ℝ] ℝ} {c ε : ℝ} {u : E} (hc : 0 ≤ c)
    (hu : c * ‖u‖ < ℓ u) (hε : 0 < ε) (x : E) :
    Convex ℝ ({y | c * dist y x ≤ ℓ (y - x)} ∩ Metric.ball x ε) ∧
      (interior ({y | c * dist y x ≤ ℓ (y - x)} ∩ Metric.ball x ε)).Nonempty ∧
      x ∉ interior ({y | c * dist y x ≤ ℓ (y - x)} ∩ Metric.ball x ε) := by
  have hray (z : E) : Tendsto (fun t : ℝ ↦ x + t • z) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by
      simpa using (by fun_prop : Continuous fun t : ℝ ↦ x + t • z).tendsto 0
  refine ⟨.inter ?_ (convex_ball x ε), ?_, fun hx ↦ ?_⟩
  · have := ((convexOn_dist x convex_univ).smul hc).sub
      (ℓ.toLinearMap.concaveOn (convex_univ (𝕜 := ℝ)))
    simpa [sub_le_iff_le_add', le_sub_iff_add_le'] using this.convex_le (-ℓ x)
  · obtain ⟨t, ht, ht0 : 0 < t⟩ :=
      (((hray u).eventually (Metric.ball_mem_nhds x hε)).and self_mem_nhdsWithin).exists
    have ho : IsOpen {y | c * dist y x < ℓ (y - x)} := isOpen_lt (by fun_prop) (by fun_prop)
    refine ⟨x + t • u, mem_interior.2 ⟨_, Set.inter_subset_inter_left _ (Set.ofPred_subset_ofPred.2
      fun _ ↦ le_of_lt), ho.inter Metric.isOpen_ball, ?_, ht⟩⟩
    simpa [norm_smul, abs_of_pos ht0, mul_left_comm c] using mul_lt_mul_of_pos_left hu ht0
  · obtain ⟨t, ht, ht0 : 0 < t⟩ := (((hray (-u)).eventually
      (mem_interior_iff_mem_nhds.1 hx)).and self_mem_nhdsWithin).exists
    have h : c * (t * ‖u‖) ≤ -(t * ℓ u) := by
      simpa [norm_smul, abs_of_pos ht0] using ht.1
    linarith [mul_pos ht0 ((by positivity : 0 ≤ c * ‖u‖).trans_lt hu),
      (by positivity : 0 ≤ c * (t * ‖u‖))]

/-- **Symmetry of the second derivative.** Let `f'` have the derivative `f''` at `x`, and let
`f' y` be the derivative of `f` at every point `y` near `x` with `f' y ≠ 0`. Then `f''` is
symmetric. This is `second_derivative_symmetric_of_eventually_of_real` with nothing assumed about
`f` where `f'` vanishes. -/
theorem second_derivative_symmetric_of_eventually_of_ne_zero {f : E → F} {f' : E → E →L[ℝ] F}
    {f'' : E →L[ℝ] E →L[ℝ] F} {x : E} (hf : ∀ᶠ y in 𝓝 x, f' y ≠ 0 → HasFDerivAt f (f' y) y)
    (hx : HasFDerivAt f' f'' x) (v w : E) : f'' v w = f'' w v := by
  by_cases h0 : f' x = 0
  swap
  · exact second_derivative_symmetric_of_eventually_of_real
      ((hf.and (hx.continuousAt.eventually_ne h0)).mono fun y h ↦ h.1 h.2) hx v w
  by_cases hL : f'' = 0
  · simp [hL]
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hL
  obtain ⟨Λ, hΛ, hΛu⟩ := exists_dual_vector'' ℝ (f'' u)
  have hℓ (z : E) : Λ (f'' z) ≤ ‖f'' z‖ := by
    simpa using (le_abs_self _).trans (Λ.le_of_opNorm_le hΛ (f'' z))
  have hpos : 0 < Λ (f'' u) := by rw [hΛu]; exact norm_pos_iff.2 hu
  obtain ⟨c, hc, hcu⟩ := exists_pos_mul_lt hpos ‖u‖
  -- On the convex cone `c ‖z‖ ≤ Λ (f'' z)`, which has `0` on its boundary, `f'' z` is bounded
  -- below by `c ‖z‖`, so that `f' (x + z)` does not vanish for small `z ≠ 0`.
  have hne : ∀ᶠ y in 𝓝 x, c * dist y x ≤ Λ (f'' (y - x)) → y ≠ x → HasFDerivAt f (f' y) y := by
    filter_upwards [hf, hx.isLittleO.def (half_pos hc)] with y hy hyo hyc hyx
    refine hy fun hy0 ↦ ?_
    rw [hy0, h0, sub_zero, zero_sub, norm_neg] at hyo
    rw [dist_eq_norm] at hyc
    have := mul_pos hc (norm_pos_iff.2 (sub_ne_zero.2 hyx))
    linarith [hyc.trans (hℓ _)]
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hne
  obtain ⟨hconv, hint, hxs⟩ :=
    convex_cone_inter_ball (ℓ := Λ.comp f'') hc.le (by simpa [mul_comm] using hcu) hε x
  exact hconv.second_derivative_within_at_symmetric hint
    (fun y hy ↦ hball y (interior_subset hy).2 (interior_subset hy).1 fun h ↦ hxs (h ▸ hy))
    (by simp [hε]) hx.hasFDerivWithinAt v w

end Real

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over `ℝ` or `ℂ`, the second derivative `fderiv 𝕜 (fderiv 𝕜 f) x` of any map `f` is symmetric at
every point `x`. No differentiability is assumed: `fderiv` is `0` where the derivative does not
exist. -/
theorem isSymmSndFDerivAt [IsRCLikeNormedField 𝕜] (f : E → F) (x : E) :
    IsSymmSndFDerivAt 𝕜 f x := by
  intro v w
  by_cases hD : DifferentiableAt 𝕜 (fderiv 𝕜 f) x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hD]
  let _ := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  have key := second_derivative_symmetric_of_eventually_of_ne_zero
    (f := f) (f' := fun y ↦ (fderiv 𝕜 f y).restrictScalars ℝ)
    (.of_forall fun y hy ↦ (differentiableAt_of_fderiv_ne_zero fun h ↦ hy
      (by simp [h])).hasFDerivAt.restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL 𝕜 E F ℝ ℝ).hasFDerivAt.comp x
      (hD.hasFDerivAt.restrictScalars ℝ)) v w
  simpa using key

end TauCeti
