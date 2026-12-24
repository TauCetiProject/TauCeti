/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import TauCeti.Topology.MetricSpace.Lipschitz.GapInterpolation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Topology.Order.Interval.Gap

/-!
# Affine interpolation across gaps of a closed set

On a real interval with endpoints in a closed set, fill each gap by the chord between
its ends. This preserves a Lipschitz bound on the data. At points approached by data
from both sides it even preserves an existing derivative, with no regularity assumption
on the values inside the gaps.

This is the interpolation argument for slices in the Looman–Menchoff theorem, following
J. D. Gray and S. A. Morris, *When Is a Function That Satisfies the Cauchy–Riemann
Equations Analytic?*, Amer. Math. Monthly 85 (1978), Appendix, Lemma 1, pp. 252–254.
-/

public section

open Filter Topology

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set ℝ} {a b x y : ℝ} {f : ℝ → E}

/-- The derivative in an open gap is the secant slope across it. -/
theorem hasDerivAt_gapInterpolate_of_gap (ha : a ∈ s) (hb : b ∈ s)
    (hgap : ∀ z ∈ s, z ≤ a ∨ b ≤ z) (hx : x ∈ Ioo a b) :
    HasDerivAt (s.gapInterpolate f) (slope f a b) x := by
  have h := (((hasDerivAt_id' x).sub_const a).smul_const (slope f a b)).const_add (f a)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq ((eventually_mem_set.mpr (Icc_mem_nhds hx.1 hx.2)).mono
    fun _ hy ↦ gapInterpolate_eq_of_gap ha hb hgap hy)

-- A chord between two points on the same side of x preserves a bound on the
-- first-order remainder. Multiply by the chord length to avoid dividing by weights.
private theorem gapInterpolate_remainder_le {d : E} {c : ℝ} {l r : ℝ}
    (hl : l ∈ s) (hr : r ∈ s) (hx : x ∈ s) (hy : y ∈ Icc l r)
    (hgap : ∀ z ∈ s, z ≤ l ∨ r ≤ z)
    (h₁ : ‖f l - f x - (l - x) • d‖ ≤ c * ‖l - x‖)
    (h₂ : ‖f r - f x - (r - x) • d‖ ≤ c * ‖r - x‖) :
    ‖s.gapInterpolate f y - f x - (y - x) • d‖ ≤ c * ‖y - x‖ := by
  rcases (hy.1.trans hy.2).eq_or_lt with he | hlt
  · rw [le_antisymm (hy.2.trans_eq he.symm) hy.1, gapInterpolate_of_mem hl]
    exact h₁
  have hchord : (r - l) • (s.gapInterpolate f y - f x - (y - x) • d) =
      (r - y) • (f l - f x - (l - x) • d) + (y - l) • (f r - f x - (r - x) • d) := by
    have secant : (r - l) • ((y - l) • slope f l r) = (y - l) • (f r - f l) := by
      rw [smul_comm, sub_smul_slope, vsub_eq_sub]
    rw [gapInterpolate_eq_of_gap hl hr hgap hy, smul_sub, smul_sub, smul_add, secant]
    module
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  have hlen : ‖r - l‖ = r - l := by simp [abs_of_pos (sub_pos.mpr hlt)]
  rw [← hlen, ← norm_smul, hchord, hlen]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonneg (sub_nonneg.mpr hy.1)]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hy.2))
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hy.1))).trans_eq ?_
  simp only [Real.norm_eq_abs]
  rcases hgap x hx with h | h
  · simp only [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (h.trans hlt.le)),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hy.1))]
    ring
  · simp only [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr (hlt.le.trans h)),
      abs_of_nonpos (sub_nonpos.mpr (hy.2.trans h))]
    ring

/-- At a two-sided accumulation point of the data in the closed set, interpolation
preserves the derivative. Only differentiability relative to the data is required. -/
theorem _root_.HasDerivWithinAt.gapInterpolate {d : E} (hf : HasDerivWithinAt f d s x)
    (hs : IsClosed s) (hl : (𝓝[s ∩ Iio x] x).NeBot) (hr : (𝓝[s ∩ Ioi x] x).NeBot) :
    HasDerivAt (s.gapInterpolate f) d x := by
  have hx : x ∈ s := hs.closure_subset (closure_mono inter_subset_left
    (mem_closure_iff_nhdsWithin_neBot.mpr hl))
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hf
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff, gapInterpolate_of_mem hx]
  intro c hc
  obtain ⟨U, hU, hbound⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf hc)
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨u, hu, hus, hux⟩ := nhdsWithin_neBot.mp hl (Ioo_mem_nhds hab.1 hab.2)
  obtain ⟨v, hv, hvs, hxv⟩ := nhdsWithin_neBot.mp hr (Ioo_mem_nhds hab.1 hab.2)
  filter_upwards [Icc_mem_nhds hux hxv] with y hy
  obtain ⟨l, hls, r, hrs, hul, hrv, hyr, hgap⟩ := hs.exists_gap_of_mem_Icc hus hvs hy
  have hlr := hyr.1.trans hyr.2
  have hUV := Icc_subset_Ioo hu.1 hv.2
  exact gapInterpolate_remainder_le hls hrs hx hyr hgap
    (hbound ⟨hsub (hUV ⟨hul, hlr.trans hrv⟩), hls⟩)
    (hbound ⟨hsub (hUV ⟨hul.trans hlr, hrv⟩), hrs⟩)

/-- Off a countable set, the interpolant is differentiable throughout the interval
and has the specified derivative on the data. The exceptional set can be taken
to consist of sites isolated on at least one side. -/
theorem _root_.IsClosed.exists_countable_differentiableAt_gapInterpolate
    (hs : IsClosed s) (ha : a ∈ s) (hb : b ∈ s) {d : ℝ → E}
    (hd : ∀ x ∈ Ioo a b, x ∈ s → HasDerivWithinAt f (d x) s x) :
    ∃ t : Set ℝ, t.Countable ∧ ∀ x ∈ Ioo a b \ t,
      DifferentiableAt ℝ (s.gapInterpolate f) x ∧ (x ∈ s → deriv (s.gapInterpolate f) x = d x) := by
  refine ⟨_, (countable_setOfPred_isolated_left_within (s := s)).union
    (countable_setOfPred_isolated_right_within (s := s)), ?_⟩
  rintro x ⟨hx, hgood⟩
  by_cases h : x ∈ s
  · have H := (hd x hx h).gapInterpolate hs ⟨fun e ↦ hgood (.inl ⟨h, e⟩)⟩
      ⟨fun e ↦ hgood (.inr ⟨h, e⟩)⟩
    exact ⟨H.differentiableAt, fun _ ↦ H.deriv⟩
  obtain ⟨l, hl, r, hr, _, _, hxr, hgap⟩ := hs.exists_gap_of_mem_Icc ha hb (Ioo_subset_Icc_self hx)
  have hopen : x ∈ Ioo l r :=
    ⟨hxr.1.lt_of_ne (fun e ↦ h (e ▸ hl)), hxr.2.lt_of_ne (fun e ↦ h (e.symm ▸ hr))⟩
  exact ⟨(hasDerivAt_gapInterpolate_of_gap (f := f) hl hr hgap hopen).differentiableAt,
    fun hx ↦ (h hx).elim⟩

end Set
