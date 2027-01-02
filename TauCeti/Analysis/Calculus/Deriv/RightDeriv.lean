/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Real.MonotoneOfDini

/-!
# Functions with a right derivative

## Derivatives within an interval

Let `f` be a continuous curve on `[a, b]` with right derivative `f' s` at every `s ∈ [a, b)`. At
every point `t ∈ [a, b]` where `f'` is continuous within `[a, b]`, endpoints included, `f` has
derivative `f' t` within `[a, b]`. Continuity of `f'` at `t` cannot be dropped: `t ↦ |t|` has a
right derivative everywhere and no derivative at `0`.
This turns solutions of an ordinary differential equation in the sense of right derivatives, the
form in which Mathlib states Grönwall's inequality, into solutions within a closed interval. The
values may lie in any real normed space; no completeness is needed.

## Monotonicity

A continuous real function whose right derivative is nonpositive in the interior of an interval is
antitone. Mathlib's `antitoneOn_of_hasDerivWithinAt_nonpos` asks for a two-sided derivative there.
If an antitone function on `[t, b]` with `t < b` satisfies `f t ≤ f b`, then it is constant, so its
right derivative at `t` is `0`.

## Main results

* `TauCeti.hasDerivWithinAt_Icc_of_hasDerivWithinAt_Ici`: the derivative within `[a, b]`.
* `TauCeti.antitoneOn_of_hasDerivWithinAt_Ici_nonpos`: a continuous function with nonpositive right
  derivative is antitone.
* `AntitoneOn.eqOn_and_hasDerivWithinAt_Ici_zero_of_le`: an antitone function that ends no lower
  than it starts is constant, with right derivative `0` at the start.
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

/-- A real function that is continuous on an order-connected set `D` and has a nonpositive right
derivative at every interior point of `D` is antitone on `D`. -/
theorem antitoneOn_of_hasDerivWithinAt_Ici_nonpos {f f' : ℝ → ℝ} {D : Set ℝ}
    (hD : D.OrdConnected) (hf : ContinuousOn f D)
    (hderiv : ∀ t ∈ interior D, HasDerivWithinAt f (f' t) (Ici t) t)
    (hf' : ∀ t ∈ interior D, f' t ≤ 0) : AntitoneOn f D :=
  Real.antitoneOn_of_lowerRightDini_nonpos hD countable_empty hf fun t ht _ ↦ by
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp ((hderiv t ht).mono Ioi_subset_Ici_self)).2]
    exact_mod_cast hf' t ht

/-- An antitone function on `[t, b]`, where `t < b`, with `f t ≤ f b` is constant on `[t, b]`, and
its right derivative at `t` is `0`. -/
theorem _root_.AntitoneOn.eqOn_and_hasDerivWithinAt_Ici_zero_of_le {f : ℝ → ℝ} {t b : ℝ}
    (hf : AntitoneOn f (Icc t b)) (htb : t < b) (hle : f t ≤ f b) :
    EqOn f (fun _ ↦ f t) (Icc t b) ∧ HasDerivWithinAt f 0 (Ici t) t := by
  have heq : EqOn f (fun _ ↦ f t) (Icc t b) := fun u hu ↦
    (hf (left_mem_Icc.2 htb.le) hu hu.1).antisymm
      (hle.trans (hf hu (right_mem_Icc.2 htb.le) hu.2))
  exact ⟨heq, (hasDerivWithinAt_const t (Ici t) (f t)).congr_of_eventuallyEq
    (Filter.mem_of_superset (Icc_mem_nhdsGE htb) heq) rfl⟩

end TauCeti
