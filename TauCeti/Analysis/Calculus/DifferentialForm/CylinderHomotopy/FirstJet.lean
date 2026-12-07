/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.CylinderHomotopy

import TauCeti.Analysis.Calculus.MeanValue.Vertical
import TauCeti.Topology.Compactness.Normed

/-!
# First jets of the cylinder homotopy operator along a map stationary in time

Let `T : E × ℝ → E'` be a `C²` map on `s ×ˢ [0, 1]`, for a convex set `s`, which is stationary in
time over a point `x₀ ∈ s`: `T (x₀, t) = w₀` for every `t ∈ [0, 1]`. Let `ω` be a form on `E'`
which is continuous at `w₀` and vanishes there. Then the cylinder homotopy operator of the
pullback of `ω` along `T`,

`x ↦ ∫₀¹ ω (T (x, t)) (∂ₜ T (x, t), ∂ₓ T (x, t) ·, …) dt`,

has zero derivative within `s` at `x₀`
(`TauCeti.hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq`). Indeed, the first factor
`ω (T (x, t))` tends to zero as `x → x₀`, uniformly in `t`, by continuity of `ω` at `w₀` and
compactness of `[0, 1]` (`IsCompact.eventually_forall_norm_lt`); and the time derivative
`∂ₜ T (x, t)`, which vanishes at `x = x₀`, is `O(‖x - x₀‖)` uniformly in `t`, by the mean value
theorem applied to the derivative of `T`
(`TauCeti.exists_norm_fderivWithin_comp_inr_le_of_forall_eq`). Only one argument of the
pulled-back form sees the time direction (`TauCeti.norm_cylinderHomotopy_pullback_le`), so the
operator is `o(‖x - x₀‖)`.

On a manifold this says that the homotopy operator applied to the pullback `S^* η` of a form `η`
vanishing at a point `y₀` has zero first jet over every point at which `S` is stationary with value
`y₀` (`TauCeti.hasFDerivWithinAt_inChartAt_homotopyOperator_mpullback_of_forall_eq`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §§6–7 (homotopy primitives and Moser's relative theorem).
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology

namespace TauCeti

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **Zero first jet of the cylinder homotopy operator along a map stationary in time.** Let
`T : E × ℝ → E'` be `C²` on `s ×ˢ [0, 1]`, for a convex set `s` with `s ×ˢ [0, 1]` of unique
derivatives, and stationary in time over `x₀ ∈ s`: `T (x₀, t) = w₀` for `t ∈ [0, 1]`. Let `ω` be
a form on `E'`, continuous at `w₀` within a set `R` containing the image of `s ×ˢ [0, 1]`, with
`ω w₀ = 0`. Then the cylinder homotopy operator of the pullback `p ↦ ω (T p) ∘ D T p`, with the
derivative of `T` within `s ×ˢ [0, 1]`, has zero derivative within `s` at `x₀`. -/
theorem hasFDerivWithinAt_cylinderHomotopy_pullback_of_forall_eq {T : E × ℝ → E'} {s : Set E}
    {x₀ : E} {w₀ : E'} (hT : ContDiffOn ℝ 2 T (s ×ˢ Icc 0 1)) (hs : Convex ℝ s)
    (hsu : UniqueDiffOn ℝ (s ×ˢ Icc (0 : ℝ) 1)) (hx₀ : x₀ ∈ s)
    (hT₀ : ∀ t ∈ Icc (0 : ℝ) 1, T (x₀, t) = w₀) {ω : E' → E' [⋀^Fin (n + 1)]→L[ℝ] F}
    {R : Set E'} (hω : ContinuousWithinAt ω R w₀) (hR : MapsTo T (s ×ˢ Icc 0 1) R)
    (hω₀ : ω w₀ = 0) :
    HasFDerivWithinAt (cylinderHomotopy fun p ↦
        (ω (T p)).compContinuousLinearMap (fderivWithin ℝ T (s ×ˢ Icc 0 1) p))
      (0 : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) s x₀ := by
  have hT0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : T (x₀, t) = T (x₀, 0) :=
    (hT₀ t ht).trans (hT₀ 0 ⟨le_rfl, zero_le_one⟩).symm
  obtain ⟨C, r, hC, hr, hbound⟩ :=
    exists_norm_fderivWithin_comp_inr_le_of_forall_eq hT hs hsu hx₀ hT0
  have hvert {y : E} (hy : y ∈ s ∩ ball x₀ r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t) (0, 1)‖ ≤ C * ‖y - x₀‖ := by
    have h := ((fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t)).comp (.inr ℝ E ℝ)).le_opNorm 1
    rw [norm_one, mul_one, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at h
    exact h.trans (hbound y hy t ht).2
  -- The form along the track of `T` is small near `x₀`, uniformly in time.
  have hωT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousWithinAt (fun p ↦ ω (T p)) (s ×ˢ Icc 0 1) (x₀, t) :=
    ContinuousWithinAt.comp (by rw [hT₀ t ht]; exact hω) (hT.continuousOn _ ⟨hx₀, ht⟩) hR
  have hω0 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖ω (T (x₀, t))‖ ≤ 0 := by
    rw [hT₀ t ht, hω₀, norm_zero]
  -- Near `x₀` the operator is bounded by `B C ‖y - x₀‖ C ^ n` for any bound `B` of the form.
  have hf (y : E) (hy : y ∈ s ∩ ball x₀ r) {B : ℝ} (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖ω (T (y, t))‖ ≤ B) :
      ‖cylinderHomotopy (fun p ↦ (ω (T p)).compContinuousLinearMap
        (fderivWithin ℝ T (s ×ˢ Icc 0 1) p)) y‖ ≤ B * (C * ‖y - x₀‖) * C ^ n :=
    norm_cylinderHomotopy_pullback_le (Φ := T) (ω := ω) (D := fderivWithin ℝ T (s ×ˢ Icc 0 1))
      hB (fun t ht ↦ hvert hy ht) fun t ht ↦
        ((fderivWithin ℝ T (s ×ˢ Icc 0 1) (y, t)).opNorm_comp_le _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
            |>.trans (hbound y hy t ht).1)
  have hf₀ : cylinderHomotopy (fun p ↦ (ω (T p)).compContinuousLinearMap
      (fderivWithin ℝ T (s ×ˢ Icc 0 1) p)) x₀ = 0 := by
    have h := hf x₀ ⟨hx₀, mem_ball_self hr⟩ hω0
    rwa [sub_self, norm_zero, mul_zero, mul_zero, zero_mul, norm_le_zero_iff] at h
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hP : 0 ≤ C * C ^ n := mul_nonneg hC (pow_nonneg hC n)
  have hε' : 0 < ε / (C * C ^ n + 1) := div_pos hε (by linarith)
  filter_upwards [nhdsWithin_le_nhds (isCompact_Icc.eventually_forall_norm_lt hωT
      fun t ht ↦ (hω0 t ht).trans_lt hε'), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds x₀ hr)] with y hy hys hyr
  rw [hf₀, sub_zero, zero_apply, sub_zero]
  calc _ ≤ ε / (C * C ^ n + 1) * (C * ‖y - x₀‖) * C ^ n :=
        hf y ⟨hys, hyr⟩ fun t ht ↦ (hy t ht ⟨hys, ht⟩).le
    _ = ε / (C * C ^ n + 1) * (C * C ^ n) * ‖y - x₀‖ := by ring
    _ ≤ ε * ‖y - x₀‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith

end TauCeti
