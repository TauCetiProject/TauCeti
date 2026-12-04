/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import TauCeti.Dynamics.TwistMap.TwistLift
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.ProjIcc

/-!
# Twist lifts of the closed strip restrict to the open strip

Let `F'` be a positive twist lift with period `ℓ > 0` of the closed strip `ℝ × [a, b]`, `a < b`
(`TauCeti.IsTwistLift`), and let `F` be a homeomorphism of the open strip `ℝ × (a, b)` (an open
partial homeomorphism of the plane with source and target `univ ×ˢ Ioo a b`) which agrees with `F'`
there. Then `F` is a positive twist lift of the open strip
(`TauCeti.IsTwistLift.isOpenStripTwistLift`, for `TauCeti.IsOpenStripTwistLift`). The only point
is that `F` preserves both ends of the strip uniformly in `x`: `F'` maps each boundary line into
itself, so by continuity and compactness of a period `[0, ℓ]` the points close to the lower line
are mapped below any given height `c > a` (`TauCeti.IsTwistLift.exists_forall_snd_lt`), and
symmetrically near the upper line (`TauCeti.IsTwistLift.exists_forall_lt_snd`); periodicity
gives every `x` (`TauCeti.IsTwistLift.eventually_forall_snd_apply_mem`).

This is how a twist map of the closed annulus, such as the billiard ball map extended to the
closed cylinder, is read as a twist map of the open annulus (Katok–Hasselblatt, *Introduction to
the Modern Theory of Dynamical Systems*, Section 9.2).
-/

public section

open Filter Set Topology

namespace TauCeti

namespace IsTwistLift

variable {ℓ a b : ℝ} {F' : ℝ × Icc a b ≃ₜ ℝ × Icc a b}

/-- **Tube lemma for a twist lift.** For a twist lift with a positive period, if the image of the
horizontal line at height `y₀` has all its heights in an open set `U`, then so does the image of
every horizontal line at a height close enough to `y₀`, uniformly in `x`. By periodicity
(`TauCeti.IsTwistLift.snd_apply_toIcoMod`) it suffices to treat `x` in the compact period
`[0, ℓ]`. -/
theorem eventually_forall_snd_apply_mem (hF' : IsTwistLift ℓ F') (hℓ : 0 < ℓ) {y₀ : Icc a b}
    {U : Set ℝ} (hU : IsOpen U) (h : ∀ x, ((F' (x, y₀)).2 : ℝ) ∈ U) :
    ∀ᶠ y in 𝓝 y₀, ∀ x, ((F' (x, y)).2 : ℝ) ∈ U := by
  have hgc : Continuous fun z : Icc a b × ℝ => ((F' (z.2, z.1)).2 : ℝ) :=
    continuous_subtypeVal.comp (continuous_snd.comp (F'.continuous.comp continuous_swap))
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ Icc 0 ℓ, ((F' (x, y)).2 : ℝ) ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (hgc.tendsto (y₀, x)).eventually_mem (hU.mem_nhds (h x))
  filter_upwards [hev] with y hy x
  rw [hF'.snd_apply_toIcoMod hℓ x y]
  exact hy _ (Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hℓ 0 x))

/-- **Uniform behaviour at the lower line.** For a twist lift of the closed strip `ℝ × [a, b]`
with a positive period and every height `c > a`, there is `d > a` such that every point of height
less than `d` is mapped below `c`. -/
theorem exists_forall_snd_lt (hF' : IsTwistLift ℓ F') (hℓ : 0 < ℓ) (hab : a ≤ b) {c : ℝ}
    (hc : a < c) : ∃ d, a < d ∧ ∀ p : ℝ × Icc a b, (p.2 : ℝ) < d → ((F' p).2 : ℝ) < c := by
  have hev := (continuous_projIcc.tendsto a).eventually
    (hF'.eventually_forall_snd_apply_mem hℓ isOpen_Iio fun x => by
      rw [mem_Iio, hF'.snd_apply_of_eq_left (x, projIcc a b hab a) (by simp)]
      exact hc)
  obtain ⟨d, hd, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨c, hc⟩
  refine ⟨d, hd, fun ⟨x, y⟩ hy => ?_⟩
  simpa using hsub ⟨y.property.1, hy⟩ x

/-- **Uniform behaviour at the upper line.** For a twist lift of the closed strip `ℝ × [a, b]`
with a positive period and every height `c < b`, there is `d < b` such that every point of height
greater than `d` is mapped above `c`. -/
theorem exists_forall_lt_snd (hF' : IsTwistLift ℓ F') (hℓ : 0 < ℓ) (hab : a ≤ b) {c : ℝ}
    (hc : c < b) : ∃ d, d < b ∧ ∀ p : ℝ × Icc a b, d < (p.2 : ℝ) → c < ((F' p).2 : ℝ) := by
  have hev := (continuous_projIcc.tendsto b).eventually
    (hF'.eventually_forall_snd_apply_mem hℓ isOpen_Ioi fun x => by
      rw [mem_Ioi, hF'.snd_apply_of_eq_right (x, projIcc a b hab b) (by simp)]
      exact hc)
  obtain ⟨d, hd, hsub⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨c, hc⟩
  refine ⟨d, hd, fun ⟨x, y⟩ hy => ?_⟩
  simpa using hsub ⟨hy, y.property.2⟩ x

/-- **A twist lift of the closed strip restricts to the open strip.** Let `F'` be a positive
twist lift with period `ℓ > 0` of the closed strip `ℝ × [a, b]`, `a < b`, and let `F` be an open
partial homeomorphism of the plane with source and target the open strip `ℝ × (a, b)`, agreeing
with `F'` there. Then `F` is a positive twist lift of the open strip: it preserves both ends
uniformly in `x` because `F'` maps each boundary line into itself. -/
theorem isOpenStripTwistLift (hF' : IsTwistLift ℓ F') (hℓ : 0 < ℓ) (hab : a < b)
    {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} (hs : F.source = univ ×ˢ Ioo a b)
    (ht : F.target = univ ×ˢ Ioo a b)
    (hF : ∀ (x : ℝ) (y : Icc a b), (y : ℝ) ∈ Ioo a b →
      ((F' (x, y)).1, ((F' (x, y)).2 : ℝ)) = F (x, y)) :
    IsOpenStripTwistLift ℓ (Ioo a b) F where
  period_pos := hℓ
  nonempty := nonempty_Ioo.2 hab
  isOpen := isOpen_Ioo
  ordConnected := ordConnected_Ioo
  source_eq := hs
  target_eq := ht
  apply_add_period x y hy := by
    have h := hF'.apply_add_period (x, ⟨y, Ioo_subset_Icc_self hy⟩)
    rw [← hF (x + ℓ) ⟨y, Ioo_subset_Icc_self hy⟩ hy, ← hF x ⟨y, Ioo_subset_Icc_self hy⟩ hy]
    simp only at h
    rw [h]
    simp
  strictMonoOn_fst x y₁ hy₁ y₂ hy₂ hlt := by
    simp only
    rw [← hF x ⟨y₁, Ioo_subset_Icc_self hy₁⟩ hy₁, ← hF x ⟨y₂, Ioo_subset_Icc_self hy₂⟩ hy₂]
    exact hF'.strictMono_fst_apply x (Subtype.mk_lt_mk.2 hlt)
  lower_end c hc := by
    obtain ⟨d, hd, h⟩ := hF'.exists_forall_snd_lt hℓ hab.le hc.1
    refine ⟨min d c, ⟨lt_min hd hc.1, (min_le_right _ _).trans_lt hc.2⟩, fun x y hy hyd => ?_⟩
    rw [← hF x ⟨y, Ioo_subset_Icc_self hy⟩ hy]
    exact h (x, ⟨y, Ioo_subset_Icc_self hy⟩) (hyd.trans_le (min_le_left _ _))
  upper_end c hc := by
    obtain ⟨d, hd, h⟩ := hF'.exists_forall_lt_snd hℓ hab.le hc.2
    refine ⟨max d c, ⟨hc.1.trans_le (le_max_right _ _), max_lt hd hc.2⟩, fun x y hy hyd => ?_⟩
    rw [← hF x ⟨y, Ioo_subset_Icc_self hy⟩ hy]
    exact h (x, ⟨y, Ioo_subset_Icc_self hy⟩) ((le_max_left _ _).trans_lt hyd)

end IsTwistLift

end TauCeti
