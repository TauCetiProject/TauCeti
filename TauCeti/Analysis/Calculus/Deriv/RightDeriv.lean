/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions with a continuous right derivative

Let `f` be a continuous curve on `[a, b]` with right derivative `f' s` at every `s ∈ [a, b)`. At
every point `t ∈ [a, b]` where `f'` is continuous within `[a, b]`, endpoints included, `f` has
derivative `f' t` within `[a, b]`. Continuity of `f'` at `t` cannot be dropped: `t ↦ |t|` has a
right derivative everywhere and no derivative at `0`.
This turns solutions of an ordinary differential equation in the sense of right derivatives, the
form in which Mathlib states Grönwall's inequality, into solutions within a closed interval. The
values may lie in any real normed space; no completeness is needed.

## Main results

* `TauCeti.hasDerivWithinAt_Icc_of_hasDerivWithinAt_Ici`: the derivative within `[a, b]`.
-/

public section

open Set

namespace TauCeti

/-- If `f` is continuous on `[a, b]` and has right derivative `f' s` at every `s ∈ [a, b)`, and `f'`
is continuous within `[a, b]` at the point `t ∈ [a, b]`, then `f` has derivative `f' t` within
`[a, b]` at `t`. -/
theorem hasDerivWithinAt_Icc_of_hasDerivWithinAt_Ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f' : ℝ → E} {a b t : ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ContinuousWithinAt f' (Icc a b) t)
    (hderiv : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s) (ht : t ∈ Icc a b) :
    HasDerivWithinAt f (f' t) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 hf' η hη
  have hS : OrdConnected (Icc a b ∩ Metric.ball t δ) :=
    ordConnected_Icc.inter (convex_ball t δ).ordConnected
  have hline (r : ℝ) : HasDerivWithinAt (fun r : ℝ ↦ r • f' t) (f' t) (Ici r) r := by
    simpa using (hasDerivWithinAt_id r (Ici r)).smul_const (f' t)
  -- Near `t`, the curve `r ↦ f r - r • f' t` has right derivatives of norm at most `η`.
  have key {u v : ℝ} (hu : u ∈ Icc a b ∩ Metric.ball t δ) (hv : v ∈ Icc a b ∩ Metric.ball t δ)
      (huv : u ≤ v) : ‖f v - f u - (v - u) • f' t‖ ≤ η * (v - u) := by
    have hsub : Icc u v ⊆ Icc a b ∩ Metric.ball t δ := hS.out hu hv
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun r ↦ f r - r • f' t)
      (f' := fun r ↦ f' r - f' t) (C := η)
      ((hf.mono fun r hr ↦ (hsub hr).1).sub (continuousOn_id.smul continuousOn_const))
      (fun r hr ↦ (hderiv r ⟨hu.1.1.trans hr.1, hr.2.trans_le hv.1.2⟩).sub (hline r))
      (fun r hr ↦ by
        have hr' := hsub (Ico_subset_Icc_self hr)
        simpa only [dist_eq_norm] using (hclose hr'.1 hr'.2).le)
      v (right_mem_Icc.2 huv)
    rwa [sub_sub_sub_comm, ← sub_smul] at h
  have htS : t ∈ Icc a b ∩ Metric.ball t δ := ⟨ht, Metric.mem_ball_self hδ⟩
  filter_upwards [inter_mem_nhdsWithin (Icc a b) (Metric.ball_mem_nhds t hδ)] with s hs
  rcases le_total t s with hts | hst
  · rw [Real.norm_of_nonneg (sub_nonneg.2 hts)]
    exact key htS hs hts
  · rw [← norm_neg (s - t), neg_sub, Real.norm_of_nonneg (sub_nonneg.2 hst), ← norm_neg]
    convert key hs htS hst using 2
    module

end TauCeti
