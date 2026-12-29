/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.MeanValue

/-!
# Behaviour at an endpoint from the derivative

A curve in a complete normed space that has an integrable derivative on an interval `(a, c]`
has a limit from the right at `a`, namely `f c - ∫ t in a..c, f' t`. Neither the value nor
differentiability at the endpoint `a` is prescribed. This applies to finite-length radial
approaches to an isolated singularity.

A little-o bound `f' = o(g')` on the derivatives near `a` integrates to `f = o(g)` when `f → 0` at
`a` and `g' ≥ 0`. This is a little-o form of l'Hôpital's rule for vector-valued `f`, in which `g'`
may vanish and `g` need not tend to `0`. The counterpart at `+∞`, for `g → +∞`, is
`TauCeti.isLittleO_atTop_of_hasDerivAt`.

## Main results

* `TauCeti.tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioc`: the limit, with its value.
* `TauCeti.exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo`: existence of the limit
  for a curve with integrable derivative on an open interval.
* `TauCeti.isLittleO_nhdsGT_of_hasDerivAt`: integration of a little-o bound from the right at `a`.

The first two are the finite-endpoint analogues of Mathlib's
`MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`.
-/

public section

namespace TauCeti

open Asymptotics Filter MeasureTheory Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : ℝ → E} {a b c : ℝ}

/-- **L'Hôpital's rule for little-o from the right at `a`.** Let `f` take values in a real normed
space and let `g` be real, with derivatives `f'` and `g'` near `a` on the right. If `f → 0`,
`g' ≥ 0` near `a` and `f' = o(g')`, then `f = o(g)` as `x ↓ a`. -/
theorem isLittleO_nhdsGT_of_hasDerivAt {g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in 𝓝[>] a, HasDerivAt f (f' x) x) (hg : ∀ᶠ x in 𝓝[>] a, HasDerivAt g (g' x) x)
    (hg₀ : ∀ᶠ x in 𝓝[>] a, 0 ≤ g' x) (hf₀ : Tendsto f (𝓝[>] a) (𝓝 0))
    (hfg : f' =o[𝓝[>] a] g') : f =o[𝓝[>] a] g := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((hf.and hg).and (hg₀.and (hfg.bound hε)))
  rw [mem_Ioi] at hab
  have hIoo : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b := Ioo_mem_nhdsGT hab
  by_cases hneg : ∃ x₀ ∈ Ioo a b, g x₀ < 0
  · -- `g ≤ g x₀ < 0` on `(a, x₀)`, so `g` is bounded away from `0`, while `f → 0`
    obtain ⟨x₀, hx₀, hgx₀⟩ := hneg
    have hmono := monotoneOn_of_hasDerivAt_nonneg (convex_Ioo a b) (fun x hx ↦ (hb hx).1.2)
      fun x hx ↦ (hb (interior_subset hx)).2.1
    filter_upwards [Ioo_mem_nhdsGT hx₀.1,
      hf₀.norm.eventually_le_const (u := ε * -g x₀) (by simpa using mul_pos hε (neg_pos.2 hgx₀))]
      with x hx hfx
    have hle := hmono ⟨hx.1, hx.2.trans hx₀.2⟩ hx₀ hx.2.le
    refine hfx.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [Real.norm_of_nonpos (hle.trans hgx₀.le)]
    exact neg_le_neg hle
  · push Not at hneg
    filter_upwards [hIoo] with x hx
    rw [Real.norm_of_nonneg (hneg x hx)]
    have hlim : Tendsto (fun s ↦ ‖f x - f s‖) (𝓝[>] a) (𝓝 ‖f x‖) := by
      simpa using (hf₀.const_sub (f x)).norm
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx.1] with s hs
    -- the mean value inequality on `[s, x]`
    have hd (y : ℝ) (hy : y ∈ Icc s x) := hb ⟨hs.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun y ↦ f y - f s)
      (f' := f') (B := fun y ↦ ε * (g y - g s)) (B' := fun y ↦ ε * g' y)
      (fun y hy ↦ ((hd y hy).1.1.continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun y hy ↦ ((hd y (Ico_subset_Icc_self hy)).1.1.sub_const (f s)).hasDerivWithinAt)
      (by simp) (fun y hy ↦ (((hd y hy).1.2.continuousAt.sub
        continuousAt_const).const_mul _).continuousWithinAt)
      (fun y hy ↦ (((hd y (Ico_subset_Icc_self hy)).1.2.sub_const (g s)).const_mul
        ε).hasDerivWithinAt) (fun y hy ↦ by
          obtain ⟨h0, h⟩ := (hd y (Ico_subset_Icc_self hy)).2
          rwa [Real.norm_of_nonneg h0] at h) ⟨hs.2.le, le_rfl⟩
    exact hmv.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (hneg s ⟨hs.1, hs.2.trans hx.2⟩)) hε.le)

variable [CompleteSpace E]

/-- A curve with integrable derivative `f'` on `Ioc a c` tends to `f c - ∫ t in a..c, f' t`
from the right at `a`. The value of the curve at `a` is unrestricted. -/
theorem tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioc (hac : a < c)
    (hf : ∀ x ∈ Ioc a c, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioc a c)) :
    Tendsto f (𝓝[>] a) (𝓝 (f c - ∫ t in a..c, f' t)) := by
  have hp : ContinuousOn (fun x ↦ ∫ t in x..c, f' t) (Icc a c) := by
    rw [← uIcc_of_le hac.le]
    exact intervalIntegral.continuousOn_primitive_interval_left
      (by rwa [uIcc_of_le hac.le, integrableOn_Icc_iff_integrableOn_Ioc])
  have h := (hp a (left_mem_Icc.2 hac.le)).tendsto
  rw [nhdsWithin_Icc_eq_nhdsGE hac] at h
  refine (tendsto_const_nhds.sub (h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hac] with x hx
  have hsub : uIcc x c ⊆ Ioc a c := by
    rw [uIcc_of_le hx.2.le]
    exact Icc_subset_Ioc_iff hx.2.le |>.2 ⟨hx.1, le_rfl⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ hf y (hsub hy))
    (hint.mono_set hsub).intervalIntegrable, sub_sub_cancel]

/-- A curve with integrable derivative on an open interval has a limit from the right at the
left endpoint. The value of the curve at that endpoint is unrestricted. -/
theorem exists_tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioo (hab : a < b)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioo a b)) :
    ∃ q, Tendsto f (𝓝[>] a) (𝓝 q) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hsub : Ioc a c ⊆ Ioo a b := Ioc_subset_Ioo_right hcb
  exact ⟨_, tendsto_nhdsGT_of_hasDerivAt_of_integrableOn_Ioc hac (fun x hx ↦ hf x (hsub hx))
    (hint.mono_set hsub)⟩

end TauCeti
