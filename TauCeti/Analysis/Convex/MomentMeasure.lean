/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Convex.EffectiveDomain.Basic
public import TauCeti.MeasureTheory.Measure.LogConcave
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Subdifferential.Nonempty
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.MeasureTheory.Function.Coarea.LineSection
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Moment measures

Let `ψ : E → EReal` be a convex function on a finite-dimensional real inner product space, given in
the extended-real form used throughout Tau Ceti: its real epigraph `{(x, t) | ψ x ≤ t}` is convex
and `ψ` never takes the value `⊥`. Its *moment measure* is the pushforward of the measure
`e ^ (-ψ x) dx` by the gradient `∇ψ`. This file defines moment measures and proves the basic
properties of Cordero-Erausquin and Klartag: which `ψ` give a finite nonzero measure, and that for
essentially continuous `ψ` the moment measure has barycenter `0` and is not carried by a
hyperplane.

## Main definitions

* `TauCeti.momentMeasure ψ`: the pushforward of `e ^ (-ψ x) dx` by the gradient of the real
  representative `x ↦ (ψ x).toReal` of `ψ`.
* `TauCeti.EssentiallyContinuous ψ`: `ψ` is lower semicontinuous and its discontinuity set is null
  for the `(n - 1)`-dimensional Hausdorff measure.

## Main statements

* `TauCeti.lintegral_exp_neg_pos_and_lt_top_iff`: `0 < ∫ e ^ (-ψ) < ∞` if and only if the
  effective domain `{ψ < ∞}` is not contained in a hyperplane and `ψ x → ∞` as `‖x‖ → ∞`.
* `TauCeti.momentMeasure_univ`: the total mass of the moment measure is `∫ e ^ (-ψ)`.
* `ConvexOn.integral_rightDeriv_mul_exp_neg_eq_zero`: for `g` convex on an open set `I ⊆ ℝ` with
  compact sublevel sets, `∫_I g'₊ e ^ (-g) = 0`. This is the one-dimensional case of the
  barycenter identity.
* `Continuous.essentiallyContinuous`, `ConvexOn.essentiallyContinuous_coe`: continuous functions,
  and in particular real-valued convex functions, are essentially continuous.
* `TauCeti.integrable_momentMeasure`, `TauCeti.integral_momentMeasure`: the moment measure of an
  essentially continuous convex `ψ` with `∫ e ^ (-ψ) < ∞` has a first moment, and its barycenter
  is `0`. Only the Hausdorff-null condition on the discontinuity set is needed, and the theorems
  assume just that.
* `TauCeti.not_ae_inner_eq_momentMeasure`: if moreover `∫ e ^ (-ψ) > 0`, then the moment measure
  is not carried by any affine hyperplane.

## Implementation notes

The barycenter identity `∫ ⟪∇ψ, θ⟫ e ^ (-ψ) = 0` is proved along the lines parallel to a unit
vector `θ`, using Fubini's theorem. On almost every such line, `ψ` is continuous (a
Hausdorff-measure argument using the essential continuity of `ψ`), and its real representative is
differentiable at almost every point of the effective domain (Rademacher's theorem). So the
restriction `g` of `ψ` to the line is a convex function on an open interval with compact sublevel
sets, and `⟪∇ψ, θ⟫ = g'₊` almost everywhere on the line. The one-dimensional identity then follows
from the fundamental theorem of calculus for `e ^ (-g)` on the compact sublevel intervals of `g`.
The decay bound `e ^ (-ψ x) ≤ A e ^ (-b ‖x‖)` for log-concave densities controls the `L¹` norms of
the line integrals.

## References

* D. Cordero-Erausquin, B. Klartag, *Moment measures*, J. Funct. Anal. 268 (2015), cited below
  as [CEK]: Proposition 1 and Lemmas 4–6.
* B. Klartag, *Logarithmically-concave moment measures I* (GAFA Seminar Notes, 2014).
-/

public section

open MeasureTheory Set Filter Topology Module
open scoped ENNReal

namespace TauCeti

section OneDim

variable {g : ℝ → ℝ} {I : Set ℝ}

/-- The fundamental theorem of calculus for `e ^ (-g)`, with the right derivative of a convex `g`,
on a compact interval inside the open domain of convexity. -/
private theorem intervalIntegral_rightDeriv_mul_exp_neg (hg : ConvexOn ℝ I g) (hI : IsOpen I)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    IntervalIntegrable (fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)) volume a b ∧
      ∫ t in a..b, derivWithin g (Ioi t) t * Real.exp (-g t) =
        Real.exp (-g a) - Real.exp (-g b) := by
  have hint : interior I = I := hI.interior_eq
  have hcont : ContinuousOn g (Icc a b) := hg.continuousOn_interior.mono (by rw [hint]; exact hsub)
  have hexp : ContinuousOn (fun t ↦ Real.exp (-g t)) (uIcc a b) := by
    rw [uIcc_of_le hab]; exact hcont.neg.rexp
  have hmono : IntervalIntegrable (fun t ↦ derivWithin g (Ioi t) t) volume a b :=
    (hg.monotoneOn_rightDeriv.mono (by rw [uIcc_of_le hab, hint]; exact hsub)).intervalIntegrable
  have hii := hmono.mul_continuousOn hexp
  refine ⟨hii, ?_⟩
  have hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt (fun t ↦ Real.exp (-g t))
      (Real.exp (-g t) * -derivWithin g (Ioi t) t) (Ioi t) t := fun t ht ↦
    (hg.hasDerivWithinAt_rightDeriv_of_mem_interior
      (hint.symm ▸ hsub (Ioo_subset_Icc_self ht))).neg.exp
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont.neg.rexp hderiv
    (hmono.neg.continuousOn_mul hexp)
  have hneg : (fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)) =
      fun t ↦ -(Real.exp (-g t) * -derivWithin g (Ioi t) t) := by ext t; ring
  rw [hneg, intervalIntegral.integral_neg, h]
  simp only [Pi.neg_apply]
  ring

/-- A nonempty compact sublevel set of a convex function on an open set of `ℝ` is a compact
interval at whose endpoints the function takes the level value. -/
private theorem exists_setOf_le_eq_Icc (hg : ConvexOn ℝ I g) (hI : IsOpen I) {c : ℝ}
    (hc : IsCompact {t | t ∈ I ∧ g t ≤ c}) (hne : {t | t ∈ I ∧ g t ≤ c}.Nonempty) :
    ∃ u v, u ≤ v ∧ {t | t ∈ I ∧ g t ≤ c} = Icc u v ∧ g u = c ∧ g v = c := by
  set S := {t | t ∈ I ∧ g t ≤ c}
  have hu : sInf S ∈ S := hc.sInf_mem hne
  have hv : sSup S ∈ S := hc.sSup_mem hne
  have hSI : S = Icc (sInf S) (sSup S) := by
    refine Subset.antisymm (fun t ht ↦ ⟨csInf_le hc.bddBelow ht, le_csSup hc.bddAbove ht⟩) ?_
    exact (hg.convex_le c).ordConnected.out hu hv
  have hcont : ∀ t ∈ I, ContinuousAt g t := fun t ht ↦
    hg.continuousOn_interior.continuousAt (hI.interior_eq.symm ▸ hI.mem_nhds ht)
  -- Near an endpoint where `g < c`, the sublevel set would extend beyond that endpoint.
  have hnear : ∀ t ∈ S, g t < c → ∀ᶠ s in 𝓝 t, s ∈ S := fun t ht hlt ↦
    (Filter.Eventually.and (hI.mem_nhds ht.1) ((hcont t ht.1).eventually (gt_mem_nhds hlt))).mono
      fun s hs ↦ ⟨hs.1, hs.2.le⟩
  refine ⟨sInf S, sSup S, nonempty_Icc.1 (hSI ▸ hne), hSI, ?_, ?_⟩
  · refine le_antisymm hu.2 (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨s, hs, hsu⟩ := ((hnear _ hu hlt).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Iio (sInf S) ∈ 𝓝[<] sInf S)).exists
    exact (csInf_le hc.bddBelow hs).not_gt hsu
  · refine le_antisymm hv.2 (not_lt.1 fun hlt ↦ ?_)
    obtain ⟨s, hs, hsv⟩ := ((hnear _ hv hlt).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (sSup S) ∈ 𝓝[>] sSup S)).exists
    exact (le_csSup hc.bddAbove hs).not_gt hsv

/-- A convex function on a nonempty open set of `ℝ` with compact sublevel sets attains its
minimum. -/
private theorem exists_forall_le_of_isCompact_setOf_le (hg : ConvexOn ℝ I g) (hI : IsOpen I)
    (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) (hne : I.Nonempty) :
    ∃ m ∈ I, ∀ s ∈ I, g m ≤ g s := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨m, hm, hmin⟩ := (hcpt (g t₀)).exists_isMinOn ⟨t₀, ht₀, le_rfl⟩
    (hg.continuousOn_interior.mono fun t ht ↦ hI.interior_eq.symm ▸ ht.1)
  refine ⟨m, hm.1, fun s hs ↦ ?_⟩
  rcases le_or_gt (g s) (g t₀) with h | h
  · exact hmin ⟨hs, h⟩
  · exact (hm.2.trans h.le)

/-- Left of a minimum point, the right derivative of a convex function is nonpositive. -/
private theorem rightDeriv_nonpos_of_lt (hg : ConvexOn ℝ I g) (hI : IsOpen I) {m t : ℝ}
    (hm : m ∈ I) (hmin : ∀ s ∈ I, g m ≤ g s) (ht : t ∈ I) (htm : t < m) :
    derivWithin g (Ioi t) t ≤ 0 := by
  refine (hg.rightDeriv_le_slope_of_mem_interior (hI.interior_eq.symm ▸ ht) hm htm).trans ?_
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmin t ht)) (sub_nonneg.2 htm.le)

/-- Right of a minimum point, the right derivative of a convex function is nonnegative. -/
private theorem rightDeriv_nonneg_of_le (hg : ConvexOn ℝ I g) (hI : IsOpen I) {m t : ℝ}
    (hm : m ∈ I) (hmin : ∀ s ∈ I, g m ≤ g s) (ht : t ∈ I) (hmt : m ≤ t) :
    0 ≤ derivWithin g (Ioi t) t := by
  rw [hg.rightDeriv_eq_sInf_slope_of_mem_interior (hI.interior_eq.symm ▸ ht)]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨s, ⟨hs, hts⟩, rfl⟩
  have hle : g t ≤ g s := by
    rcases hmt.eq_or_lt with rfl | hmt
    · exact hmin s hs
    · exact hg.le_right_of_left_le'' hm hs hmt hts.le (hmin t ht)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 hts.le)

/-- On each sublevel set, `g' e ^ (-g)` is integrable with integral `0`, and its absolute value
has integral at most twice any bound for `e ^ (-g)`. -/
private theorem integral_setOf_le_rightDeriv_mul_exp_neg (hg : ConvexOn ℝ I g) (hI : IsOpen I)
    (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) (c : ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ t ∈ I, Real.exp (-g t) ≤ M) :
    IntegrableOn (fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)) {t | t ∈ I ∧ g t ≤ c} ∧
      ∫ t in {t | t ∈ I ∧ g t ≤ c}, derivWithin g (Ioi t) t * Real.exp (-g t) = 0 ∧
      ∫ t in {t | t ∈ I ∧ g t ≤ c}, |derivWithin g (Ioi t) t * Real.exp (-g t)| ≤ 2 * M := by
  set F := fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)
  rcases eq_empty_or_nonempty {t | t ∈ I ∧ g t ≤ c} with h | hne
  · simp [h, hM0]
  obtain ⟨u, v, huv, hS, hgu, hgv⟩ := exists_setOf_le_eq_Icc hg hI (hcpt c) hne
  have hsub : Icc u v ⊆ I := hS ▸ fun t ht ↦ ht.1
  obtain ⟨m, hm, hmin⟩ := exists_forall_le_of_isCompact_setOf_le hg hI hcpt ⟨u, hsub ⟨le_rfl, huv⟩⟩
  have hmS : m ∈ Icc u v := hS ▸ ⟨hm, (hmin u (hsub ⟨le_rfl, huv⟩)).trans hgu.le⟩
  obtain ⟨hint, heq⟩ := intervalIntegral_rightDeriv_mul_exp_neg hg hI huv hsub
  obtain ⟨hint₁, heq₁⟩ := intervalIntegral_rightDeriv_mul_exp_neg hg hI hmS.1
    ((Icc_subset_Icc_right hmS.2).trans hsub)
  obtain ⟨hint₂, heq₂⟩ := intervalIntegral_rightDeriv_mul_exp_neg hg hI hmS.2
    ((Icc_subset_Icc_left hmS.1).trans hsub)
  rw [hS]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le huv).1 hint, ?_, ?_⟩
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, heq, hgu, hgv,
      sub_self]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
      ← intervalIntegral.integral_add_adjacent_intervals hint₁.abs hint₂.abs]
    have h₁ : ∫ t in u..m, |F t| = -∫ t in u..m, F t := by
      rw [intervalIntegral.integral_of_le hmS.1, intervalIntegral.integral_of_le hmS.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ abs_of_nonpos ?_
      exact mul_nonpos_of_nonpos_of_nonneg
        (rightDeriv_nonpos_of_lt hg hI hm hmin (hsub (Ioo_subset_Icc_self
          ⟨ht.1, ht.2.trans_le hmS.2⟩)) ht.2) (Real.exp_pos _).le
    have h₂ : ∫ t in m..v, |F t| = ∫ t in m..v, F t := by
      refine intervalIntegral.integral_congr fun t ht ↦ abs_of_nonneg ?_
      rw [uIcc_of_le hmS.2] at ht
      exact mul_nonneg (rightDeriv_nonneg_of_le hg hI hm hmin
        (hsub ⟨hmS.1.trans ht.1, ht.2⟩) ht.1) (Real.exp_pos _).le
    rw [h₁, h₂, heq₁, heq₂]
    have := Real.exp_pos (-g u)
    have := Real.exp_pos (-g v)
    linarith [hM m hm]

/-- The sublevel sets `{g ≤ k}`, `k : ℕ`, exhaust the domain of `g`. -/
private theorem aecover_setOf_le (hI : IsOpen I)
    (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) :
    AECover (volume.restrict I) atTop fun k : ℕ ↦ {t | t ∈ I ∧ g t ≤ k} where
  ae_eventually_mem := (ae_restrict_mem hI.measurableSet).mono fun t ht ↦
    (eventually_ge_atTop ⌈g t⌉₊).mono fun _ hk ↦
      ⟨ht, (Nat.le_ceil _).trans (by exact_mod_cast hk)⟩
  measurableSet k := (hcpt k).isClosed.measurableSet

private theorem restrict_setOf_le_restrict (c : ℝ) :
    (volume.restrict I).restrict {t | t ∈ I ∧ g t ≤ c} = volume.restrict {t | t ∈ I ∧ g t ≤ c} :=
  Measure.restrict_restrict_of_subset fun _ ht ↦ ht.1

/-- A convex function on a nonempty open set of `ℝ` with compact sublevel sets has a bound
`e ^ (-g) ≤ M` with `0 ≤ M`. -/
private theorem exists_exp_neg_le (hg : ConvexOn ℝ I g) (hI : IsOpen I)
    (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ I, Real.exp (-g t) ≤ M := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨m, -, hmin⟩ := exists_forall_le_of_isCompact_setOf_le hg hI hcpt hne
  exact ⟨Real.exp (-g m), (Real.exp_pos _).le, fun t ht ↦
    Real.exp_le_exp.2 (neg_le_neg (hmin t ht))⟩

/-- Let `g` be convex on an open set `I ⊆ ℝ`, with compact sublevel sets `{t ∈ I | g t ≤ c}`, so
that `g` tends to `∞` at the ends of `I`. Then `g' e ^ (-g)` is integrable on `I`, where `g'` is
the right derivative of `g`. -/
theorem _root_.ConvexOn.integrableOn_rightDeriv_mul_exp_neg (hg : ConvexOn ℝ I g)
    (hI : IsOpen I) (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) :
    IntegrableOn (fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)) I := by
  obtain ⟨M, hM0, hM⟩ := exists_exp_neg_le hg hI hcpt
  refine (aecover_setOf_le hI hcpt).integrable_of_integral_norm_bounded (2 * M) (fun k ↦ ?_)
    (.of_forall fun k ↦ ?_)
  · rw [IntegrableOn, restrict_setOf_le_restrict]
    exact (integral_setOf_le_rightDeriv_mul_exp_neg hg hI hcpt k hM0 hM).1
  · rw [restrict_setOf_le_restrict]
    exact (integral_setOf_le_rightDeriv_mul_exp_neg hg hI hcpt k hM0 hM).2.2

/-- **The one-dimensional moment measure has barycenter `0`.** Let `g` be convex on an open set
`I ⊆ ℝ`, with compact sublevel sets `{t ∈ I | g t ≤ c}`, so that `g` tends to `∞` at the ends of
`I`. Then `∫_I g' e ^ (-g) = 0`, where `g'` is the right derivative of `g`: the boundary terms
`e ^ (-g)` vanish at both ends of `I`. -/
theorem _root_.ConvexOn.integral_rightDeriv_mul_exp_neg_eq_zero (hg : ConvexOn ℝ I g)
    (hI : IsOpen I) (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) :
    ∫ t in I, derivWithin g (Ioi t) t * Real.exp (-g t) = 0 := by
  obtain ⟨M, hM0, hM⟩ := exists_exp_neg_le hg hI hcpt
  refine (aecover_setOf_le hI hcpt).integral_eq_of_tendsto 0
    (hg.integrableOn_rightDeriv_mul_exp_neg hI hcpt) (tendsto_const_nhds.congr fun k ↦ ?_)
  rw [restrict_setOf_le_restrict]
  exact (integral_setOf_le_rightDeriv_mul_exp_neg hg hI hcpt k hM0 hM).2.1.symm

/-- Let `g` be convex on an open set `I ⊆ ℝ`, with compact sublevel sets. If `e ^ (-g) ≤ M` on
`I` and `0 ≤ M`, then `∫_I |g' e ^ (-g)| ≤ 2 M`, where `g'` is the right derivative of `g`. -/
theorem _root_.ConvexOn.integral_abs_rightDeriv_mul_exp_neg_le (hg : ConvexOn ℝ I g)
    (hI : IsOpen I) (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c}) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ I, Real.exp (-g t) ≤ M) :
    ∫ t in I, |derivWithin g (Ioi t) t * Real.exp (-g t)| ≤ 2 * M := by
  refine le_of_tendsto' ((aecover_setOf_le hI hcpt).integral_tendsto_of_countably_generated
    (hg.integrableOn_rightDeriv_mul_exp_neg hI hcpt).abs) fun k ↦ ?_
  rw [restrict_setOf_le_restrict]
  exact (integral_setOf_le_rightDeriv_mul_exp_neg hg hI hcpt k hM0 hM).2.2

/-- A convex function on an open set `I ⊆ ℝ` with compact sublevel sets whose right derivative
vanishes almost everywhere on `I` has empty domain: such a function would be constant near the
right endpoint of one of its sublevel sets. -/
theorem _root_.ConvexOn.eq_empty_of_ae_rightDeriv_eq_zero (hg : ConvexOn ℝ I g) (hI : IsOpen I)
    (hcpt : ∀ c : ℝ, IsCompact {t | t ∈ I ∧ g t ≤ c})
    (h0 : ∀ᵐ t, t ∈ I → derivWithin g (Ioi t) t = 0) : I = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun t₀ ht₀ ↦ ?_
  obtain ⟨u, v, huv, hS, -, hv⟩ :=
    exists_setOf_le_eq_Icc hg hI (hcpt (g t₀)) ⟨t₀, ht₀, le_rfl⟩
  have hvI : v ∈ I := by
    have : v ∈ {t | t ∈ I ∧ g t ≤ g t₀} := by rw [hS]; exact right_mem_Icc.2 huv
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI v hvI
  have hsub : Icc v (v + ε / 2) ⊆ I := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  have h := (intervalIntegral_rightDeriv_mul_exp_neg hg hI (by linarith) hsub).2
  have h' : ∫ t in v..v + ε / 2, derivWithin g (Ioi t) t * Real.exp (-g t) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_,
      intervalIntegral.integral_zero]
    filter_upwards [h0] with t ht htm
    rw [uIoc_of_le (by linarith)] at htm
    rw [ht (hsub (Ioc_subset_Icc_self htm)), zero_mul]
  rw [h', eq_comm, sub_eq_zero, Real.exp_eq_exp, neg_inj] at h
  have hmem : v + ε / 2 ∈ {t | t ∈ I ∧ g t ≤ g t₀} :=
    ⟨hsub (right_mem_Icc.2 (by linarith)), by rw [← h, hv]⟩
  rw [hS] at hmem
  linarith [hmem.2]

end OneDim

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → EReal} {x : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At a finite value, `e ^ (-a)` is the real exponential of `-a`. -/
private theorem exp_neg_eq_ofReal {a : EReal} (hbot : a ≠ ⊥) (htop : a ≠ ⊤) :
    EReal.exp (-a) = ENNReal.ofReal (Real.exp (-a.toReal)) := by
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_neg, EReal.exp_coe, EReal.toReal_coe]

/-- For `ψ : E → EReal` with convex real epigraph and no value `⊥`, the function `e ^ (-ψ)` is
log-concave. -/
theorem logConcave_exp_neg (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥) :
    LogConcave fun x ↦ EReal.exp (-ψ x) := by
  refine logConcave_def.2 fun x y a b ha hb hab ↦ ?_
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  by_cases hx : ψ x = ⊤
  · simp [hx, ENNReal.zero_rpow_of_pos ha']
  by_cases hy : ψ y = ⊤
  · simp [hy, ENNReal.zero_rpow_of_pos hb']
  rw [exp_neg_eq_ofReal (hbot x) hx, exp_neg_eq_ofReal (hbot y) hy,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ha,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← ENNReal.ofReal_mul (by positivity),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← EReal.exp_coe]
  refine EReal.exp_monotone ?_
  have h := le_coe_of_convex_epigraph hψ hx hy ha hb hab
  rw [← EReal.neg_le_neg_iff] at h
  refine le_trans (le_of_eq ?_) h
  rw [← EReal.coe_neg]
  congr 1
  ring

/-- The real representative of a convex `ψ` is convex along every line, on the effective domain. -/
private theorem convexOn_line (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥)
    (y θ : E) :
    ConvexOn ℝ {t : ℝ | ψ (y + t • θ) ≠ ⊤} fun t ↦ (ψ (y + t • θ)).toReal := by
  have h := (convexOn_toReal hψ hbot).comp_affineMap (AffineMap.lineMap y (y + θ))
  have hℓ : ∀ t : ℝ, AffineMap.lineMap y (y + θ) t = y + t • θ := fun t ↦ by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, add_sub_cancel_left, vadd_eq_add, add_comm]
  simpa only [Function.comp_def, hℓ, preimage_ofPred_eq] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- For `ψ : E → EReal` with convex real epigraph and no value `⊥`, the integral of `e ^ (-ψ)`
against an additive Haar measure is positive exactly when the effective domain `{ψ < ∞}` is not
contained in a hyperplane. -/
theorem lintegral_exp_neg_pos_iff (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) :
    0 < ∫⁻ x, EReal.exp (-ψ x) ∂μ ↔ affineSpan ℝ {x | ψ x ≠ ⊤} = ⊤ := by
  rw [← (convex_setOf_ne_top hψ).addHaar_pos_iff_affineSpan_eq_top (μ := μ), pos_iff_ne_zero,
    pos_iff_ne_zero, Ne, Ne, lintegral_eq_zero_iff' ((logConcave_exp_neg hψ hbot).aemeasurable),
    Filter.EventuallyEq, ae_iff]
  simp

/-- For `ψ : E → EReal` with convex real epigraph and no value `⊥`, if `e ^ (-ψ)` has finite and
nonzero integral against an additive Haar measure, then `ψ x → ∞` as `‖x‖ → ∞`. -/
theorem tendsto_cocompact_of_lintegral_exp_neg (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (h0 : ∫⁻ x, EReal.exp (-ψ x) ∂μ ≠ 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ∂μ ≠ ∞) : Tendsto ψ (cocompact E) (𝓝 ⊤) := by
  obtain ⟨A, b, hA, hb, hf⟩ := (logConcave_exp_neg hψ hbot).exists_le_mul_exp_neg_mul_norm h0 htop
  refine EReal.tendsto_nhds_top_iff_real.2 fun c ↦ ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually
    (eventually_gt_atTop ((Real.log A + c) / b))] with x hx
  by_contra! hle
  have h1 : ENNReal.ofReal (Real.exp (-c)) ≤ EReal.exp (-ψ x) := by
    rw [← EReal.exp_coe]
    exact EReal.exp_monotone (by rw [EReal.coe_neg]; exact EReal.neg_le_neg_iff.2 hle)
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans (hf x))
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rw [Real.log_exp, Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [div_lt_iff₀ hb] at hx
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- A convex function with bounded sublevel sets, finite near an interior point `x₀` of its
effective domain, grows at least linearly: `ψ x ≥ c + ‖x - x₀‖ / R` for some `c` and `R > 0`. -/
private theorem exists_le_toReal_of_tendsto_cocompact
    (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥) {x₀ : E}
    (hx₀ : x₀ ∈ interior {x | ψ x ≠ ⊤}) (htend : Tendsto ψ (cocompact E) (𝓝 ⊤)) :
    ∃ c R : ℝ, 0 < R ∧ ∀ x, ψ x ≠ ⊤ → c + dist x x₀ / R ≤ (ψ x).toReal := by
  have hu := convexOn_toReal hψ hbot
  have hx₀D : ψ x₀ ≠ ⊤ := interior_subset hx₀
  obtain ⟨ℓ, hℓ⟩ := hu.exists_continuousLinearMap_add_le (mem_interior_iff_mem_nhds.1 hx₀)
    (hu.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx₀))
  set c := (ψ x₀).toReal
  -- The sublevel set `{ψ ≤ c + 1}` is bounded.
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, ψ x ≤ ((c + 1 : ℝ) : EReal) → dist x x₀ ≤ R := by
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (EReal.tendsto_nhds_top_iff_real.1 htend (c + 1))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall x₀
    exact ⟨R, fun x hx ↦ hR (by_contra fun hxK ↦ (hKs hxK).not_ge hx)⟩
  set R₁ := max R 0 + 1
  have hR₁ : 0 < R₁ := by positivity
  refine ⟨c - ‖ℓ‖ * R₁ - 1, R₁, hR₁, fun x hx ↦ ?_⟩
  set ρ := dist x x₀
  rcases lt_or_ge ρ R₁ with hρ | hρ
  · -- Near `x₀`, the affine minorant `c + ℓ (x - x₀)` bounds `ψ` below.
    have hℓx : -(‖ℓ‖ * R₁) ≤ ℓ (x - x₀) := by
      refine neg_le_of_abs_le ((ℓ.le_opNorm _).trans ?_)
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hρ.le (norm_nonneg ℓ)
    have h1 : ρ / R₁ ≤ 1 := (div_le_one hR₁).2 hρ.le
    linarith [hℓ x hx]
  · -- Far from `x₀`, compare with the point `z` at distance `R₁` on the segment to `x`.
    have hρ0 : 0 < ρ := hR₁.trans_le hρ
    set a := R₁ / ρ
    have ha : 0 < a := div_pos hR₁ hρ0
    have ha1 : a ≤ 1 := (div_le_one hρ0).2 hρ
    have hz : dist ((1 - a) • x₀ + a • x) x₀ = R₁ := by
      rw [dist_eq_norm, show (1 - a) • x₀ + a • x - x₀ = a • (x - x₀) by module, norm_smul,
        ← dist_eq_norm, Real.norm_of_nonneg ha.le, div_mul_cancel₀ _ hρ0.ne']
    have hzlt : ((c + 1 : ℝ) : EReal) < ψ ((1 - a) • x₀ + a • x) :=
      not_le.1 fun h ↦ by linarith [hR _ h, le_max_left R 0]
    have hconv := hzlt.trans_le (le_coe_of_convex_epigraph hψ hx₀D hx (sub_nonneg.2 ha1) ha.le
      (by ring))
    rw [EReal.coe_lt_coe_iff] at hconv
    have hkey : ρ / R₁ < (ψ x).toReal - c := by
      have : 1 < a * ((ψ x).toReal - c) := by linarith
      rwa [← div_lt_iff₀' ha, one_div_div] at this
    nlinarith [norm_nonneg ℓ]

/-- For `ψ : E → EReal` with convex real epigraph and no value `⊥`, if the effective domain
`{ψ < ∞}` is not contained in a hyperplane and `ψ x → ∞` as `‖x‖ → ∞`, then `e ^ (-ψ)` has finite
integral against every additive Haar measure. -/
theorem lintegral_exp_neg_lt_top (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (hspan : affineSpan ℝ {x | ψ x ≠ ⊤} = ⊤)
    (htend : Tendsto ψ (cocompact E) (𝓝 ⊤)) : ∫⁻ x, EReal.exp (-ψ x) ∂μ < ∞ := by
  obtain ⟨x₀, hx₀⟩ := (convex_setOf_ne_top hψ).interior_nonempty_iff_affineSpan_eq_top.2 hspan
  obtain ⟨c, R, hR, hlow⟩ := exists_le_toReal_of_tendsto_cocompact hψ hbot hx₀ htend
  set C := Real.exp (-(c - ‖x₀‖ / R))
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
    (((integrable_exp_neg_mul_norm μ (inv_pos.2 hR)).const_mul C).lintegral_lt_top)
  by_cases hx : ψ x = ⊤
  · simp [hx]
  rw [exp_neg_eq_ofReal (hbot x) hx, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := hlow x hx
  have h2 : ‖x‖ - ‖x₀‖ ≤ dist x x₀ := by rw [dist_eq_norm]; exact norm_sub_norm_le x x₀
  have h3 : (‖x‖ - ‖x₀‖) / R ≤ dist x x₀ / R := div_le_div_of_nonneg_right h2 hR.le
  rw [sub_div] at h3
  rw [inv_mul_eq_div]
  linarith

/-- **Integrability of `e ^ (-ψ)`.** For `ψ : E → EReal` with convex real epigraph and no value
`⊥`, on a finite-dimensional real normed space with an additive Haar measure,
`0 < ∫ e ^ (-ψ) < ∞` holds exactly when the effective domain `{ψ < ∞}` is not contained in a
hyperplane and `ψ x → ∞` as `‖x‖ → ∞`. -/
theorem lintegral_exp_neg_pos_and_lt_top_iff (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) :
    (0 < ∫⁻ x, EReal.exp (-ψ x) ∂μ ∧ ∫⁻ x, EReal.exp (-ψ x) ∂μ < ∞) ↔
      affineSpan ℝ {x | ψ x ≠ ⊤} = ⊤ ∧ Tendsto ψ (cocompact E) (𝓝 ⊤) := by
  refine ⟨fun h ↦ ⟨(lintegral_exp_neg_pos_iff hψ hbot).1 h.1,
    tendsto_cocompact_of_lintegral_exp_neg hψ hbot h.1.ne' h.2.ne⟩, fun h ↦
    ⟨(lintegral_exp_neg_pos_iff hψ hbot).2 h.1, lintegral_exp_neg_lt_top hψ hbot h.1 h.2⟩⟩

end Normed

section InnerProduct

open scoped Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ : E → EReal}

/-- Along a line on which `ψ` is continuous, the effective domain of `ψ` is open. -/
private theorem isOpen_setOf_line_ne_top {y θ : E} (hcont : ∀ t : ℝ, ContinuousAt ψ (y + t • θ)) :
    IsOpen {t : ℝ | ψ (y + t • θ) ≠ ⊤} :=
  isOpen_compl_singleton.preimage <| continuous_iff_continuousAt.2 fun t ↦
    ContinuousAt.comp (g := ψ) (hcont t) (by fun_prop : ContinuousAt (fun s : ℝ ↦ y + s • θ) t)

/-- If `ψ → ∞` at infinity and `ψ` is continuous along a line, then the sublevel sets of the real
representative of `ψ` along that line are compact. -/
private theorem isCompact_setOf_line_le (hbot : ∀ x, ψ x ≠ ⊥)
    (htend : Tendsto ψ (cocompact E) (𝓝 ⊤)) {y θ : E} (hθ : θ ≠ 0)
    (hcont : ∀ t : ℝ, ContinuousAt ψ (y + t • θ)) (c : ℝ) :
    IsCompact {t | t ∈ {t : ℝ | ψ (y + t • θ) ≠ ⊤} ∧ (ψ (y + t • θ)).toReal ≤ c} := by
  have hline : Continuous fun t : ℝ ↦ ψ (y + t • θ) :=
    continuous_iff_continuousAt.2 fun t ↦ ContinuousAt.comp (g := ψ) (hcont t)
      (by fun_prop : ContinuousAt (fun s : ℝ ↦ y + s • θ) t)
  have hset : {t | t ∈ {t : ℝ | ψ (y + t • θ) ≠ ⊤} ∧ (ψ (y + t • θ)).toReal ≤ c} =
      {t | ψ (y + t • θ) ≤ (c : EReal)} := by
    ext t
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨htop, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
    · rw [← EReal.coe_toReal htop (hbot _)]
      exact EReal.coe_le_coe_iff.2 hle
    · have htop : ψ (y + t • θ) ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top c) hle
      rw [← EReal.coe_toReal htop (hbot _)] at hle
      exact ⟨htop, EReal.coe_le_coe_iff.1 hle⟩
  rw [hset]
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 (EReal.tendsto_nhds_top_iff_real.1 htend c)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hline continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (R + ‖y‖) / ‖θ‖)).subset
    fun t ht ↦ ?_
  have hx : y + t • θ ∈ K := by_contra fun h ↦
    (show (c : EReal) < ψ (y + t • θ) from hKs h).not_ge ht
  have hxR : ‖y + t • θ‖ ≤ R := by simpa using hR hx
  have htri : ‖t • θ‖ ≤ ‖y + t • θ‖ + ‖y‖ := by
    simpa using norm_sub_le (y + t • θ) y
  rw [norm_smul, Real.norm_eq_abs] at htri
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, le_div_iff₀ (norm_pos_iff.2 hθ)]
  linarith

/-- Where the real representative `u` of `ψ` is differentiable on a line `t ↦ y + t • θ`, the right
derivative of `u` along the line is `⟪∇u, θ⟫`. -/
private theorem ae_rightDeriv_line_eq [CompleteSpace E] {y θ : E}
    (hdiff : ∀ᵐ t : ℝ, ψ (y + t • θ) ≠ ⊤ →
      DifferentiableAt ℝ (fun x ↦ (ψ x).toReal) (y + t • θ)) :
    ∀ᵐ t : ℝ, ψ (y + t • θ) ≠ ⊤ →
      derivWithin (fun s ↦ (ψ (y + s • θ)).toReal) (Ioi t) t =
        ⟪∇ (fun x ↦ (ψ x).toReal) (y + t • θ), θ⟫ := by
  filter_upwards [hdiff] with t ht htI
  have h1 : HasDerivAt (fun s : ℝ ↦ y + s • θ) θ t := by
    simpa using ((hasDerivAt_id t).smul_const θ).const_add y
  have h2 : HasDerivAt (fun s ↦ (ψ (y + s • θ)).toReal)
      (fderiv ℝ (fun x ↦ (ψ x).toReal) (y + t • θ) θ) t :=
    (ht htI).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ y + s • θ) t h1
  rw [h2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t), gradient,
    InnerProductSpace.toDual_symm_apply]

/-- **The moment measure of `ψ` has barycenter `0` along a line.** Let `ψ : E → EReal` be convex,
never `⊥`, with `ψ x → ∞` as `‖x‖ → ∞`, and let `x ↦ y + t • θ`, `θ ≠ 0`, be a line on which `ψ`
is continuous and its real representative is differentiable at almost every point of the effective
domain. If `e ^ (-ψ) ≤ M` on the line, then `t ↦ ⟪∇ψ, θ⟫ e ^ (-ψ)` is integrable on the line, with
integral `0` and `L¹` norm at most `2 M`. -/
private theorem line_integral_inner_gradient_mul_exp_neg [FiniteDimensional ℝ E]
    (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥)
    (htend : Tendsto ψ (cocompact E) (𝓝 ⊤)) {y θ : E} (hθ : θ ≠ 0)
    (hcont : ∀ t : ℝ, ContinuousAt ψ (y + t • θ))
    (hdiff : ∀ᵐ t : ℝ, ψ (y + t • θ) ≠ ⊤ →
      DifferentiableAt ℝ (fun x ↦ (ψ x).toReal) (y + t • θ))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t : ℝ, (EReal.exp (-ψ (y + t • θ))).toReal ≤ M) :
    Integrable (fun t : ℝ ↦ ⟪∇ (fun x ↦ (ψ x).toReal) (y + t • θ), θ⟫ *
        (EReal.exp (-ψ (y + t • θ))).toReal) ∧
      ∫ t : ℝ, ⟪∇ (fun x ↦ (ψ x).toReal) (y + t • θ), θ⟫ *
        (EReal.exp (-ψ (y + t • θ))).toReal = 0 ∧
      ∫⁻ t : ℝ, ‖⟪∇ (fun x ↦ (ψ x).toReal) (y + t • θ), θ⟫ *
        (EReal.exp (-ψ (y + t • θ))).toReal‖ₑ ≤ ENNReal.ofReal (2 * M) := by
  set I := {t : ℝ | ψ (y + t • θ) ≠ ⊤}
  set g : ℝ → ℝ := fun t ↦ (ψ (y + t • θ)).toReal
  set F : ℝ → ℝ := fun t ↦ derivWithin g (Ioi t) t * Real.exp (-g t)
  have hI : IsOpen I := isOpen_setOf_line_ne_top hcont
  have hg : ConvexOn ℝ I g := convexOn_line hψ hbot y θ
  have hcpt := isCompact_setOf_line_le hbot htend hθ hcont
  -- On the line, the integrand is `g'₊ e ^ (-g)` on the domain `I` of `g`, and `0` off it.
  have hF : ∀ᵐ t : ℝ, ⟪∇ (fun x ↦ (ψ x).toReal) (y + t • θ), θ⟫ *
      (EReal.exp (-ψ (y + t • θ))).toReal = I.indicator F t := by
    filter_upwards [ae_rightDeriv_line_eq hdiff] with t ht
    by_cases htI : t ∈ I
    · rw [indicator_of_mem htI, exp_neg_eq_ofReal (hbot _) htI,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ← ht htI]
    · simp [indicator_of_notMem htI, show ψ (y + t • θ) = ⊤ from not_not.1 htI]
  have h1D := hg.integrableOn_rightDeriv_mul_exp_neg hI hcpt
  refine ⟨(h1D.integrable_indicator hI.measurableSet).congr (hF.mono fun t h ↦ h.symm), ?_, ?_⟩
  · rw [integral_congr_ae hF, integral_indicator hI.measurableSet,
      hg.integral_rightDeriv_mul_exp_neg_eq_zero hI hcpt]
  · rw [lintegral_congr_ae (hF.mono fun t h ↦ by rw [h]),
      lintegral_congr fun t ↦ eNorm_indicator_eq_indicator_eNorm F t,
      lintegral_indicator hI.measurableSet, ← ofReal_integral_norm_eq_lintegral_eNorm h1D]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Real.norm_eq_abs]
    refine hg.integral_abs_rightDeriv_mul_exp_neg_le hI hcpt hM0 fun t ht ↦ ?_
    have := hM t
    rwa [exp_neg_eq_ofReal (hbot _) ht, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

variable [MeasurableSpace E] [BorelSpace E]

/-- `ψ : E → EReal` is **essentially continuous** when it is lower semicontinuous and the set of
points where it is not continuous is null for the `(n - 1)`-dimensional Hausdorff measure, where
`n` is the dimension of `E`. For a convex function, discontinuities occur only on the boundary of
the effective domain, and essential continuity says that `ψ` tends to `∞` at almost every boundary
point. -/
def EssentiallyContinuous (ψ : E → EReal) : Prop :=
  LowerSemicontinuous ψ ∧ μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0

/-- Unfolding lemma for `EssentiallyContinuous`. -/
theorem essentiallyContinuous_iff :
    EssentiallyContinuous ψ ↔
      LowerSemicontinuous ψ ∧ μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0 :=
  Iff.rfl

/-- A continuous function is essentially continuous. -/
theorem _root_.Continuous.essentiallyContinuous (hψ : Continuous ψ) : EssentiallyContinuous ψ :=
  ⟨hψ.lowerSemicontinuous, by simp [hψ.continuousAt]⟩

variable [FiniteDimensional ℝ E]

/-- A real-valued convex function on a finite-dimensional space is essentially continuous. -/
theorem _root_.ConvexOn.essentiallyContinuous_coe {u : E → ℝ} (hu : ConvexOn ℝ univ u) :
    EssentiallyContinuous fun x ↦ (u x : EReal) :=
  (continuous_coe_real_ereal.comp
    (continuousOn_univ.1 (hu.continuousOn isOpen_univ))).essentiallyContinuous

/-- The **moment measure** of `ψ : E → EReal`: the pushforward of `e ^ (-ψ x) dx` by the gradient
of `ψ`. For convex `ψ` the gradient is defined at almost every point where `ψ` is finite, and
`e ^ (-ψ)` vanishes where `ψ = ∞`; Mathlib's `gradient` is `0` at the remaining points, a null
set. -/
noncomputable def momentMeasure (ψ : E → EReal) : Measure E :=
  (volume.withDensity fun x ↦ EReal.exp (-ψ x)).map (∇ fun x ↦ (ψ x).toReal)

/-- Unfolding lemma for `momentMeasure`. -/
theorem momentMeasure_def (ψ : E → EReal) :
    momentMeasure ψ =
      (volume.withDensity fun x ↦ EReal.exp (-ψ x)).map (∇ fun x ↦ (ψ x).toReal) :=
  (rfl)

/-- The total mass of the moment measure of `ψ` is `∫ e ^ (-ψ)`. -/
theorem momentMeasure_univ (ψ : E → EReal) :
    momentMeasure ψ univ = ∫⁻ x, EReal.exp (-ψ x) := by
  rw [momentMeasure, Measure.map_apply (measurable_gradient _) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

/-- The moment measure of `ψ` is finite when `∫ e ^ (-ψ) < ∞`. -/
theorem isFiniteMeasure_momentMeasure (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) :
    IsFiniteMeasure (momentMeasure ψ) :=
  ⟨by rw [momentMeasure_univ]; exact htop.lt_top⟩

/-- The moment measure of `ψ` vanishes exactly when `∫ e ^ (-ψ) = 0`. -/
theorem momentMeasure_eq_zero_iff : momentMeasure ψ = 0 ↔ ∫⁻ x, EReal.exp (-ψ x) = 0 := by
  rw [← Measure.measure_univ_eq_zero, momentMeasure_univ]

/-- If the discontinuity set of `ψ` is `μHE[n - 1]`-null, then `ψ` is continuous along almost every
line parallel to a nonzero vector `θ`. -/
private theorem ae_forall_continuousAt_add_smul
    (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0) {θ : E} (hθ : θ ≠ 0) :
    ∀ᵐ y : (ℝ ∙ θ)ᗮ, ∀ t : ℝ, ContinuousAt ψ ((y : E) + t • θ) := by
  have h := ((ℝ ∙ θ)ᗮ.lipschitzWith_orthogonalProjectionOnto.lipschitzOnWith
    (s := {x | ¬ContinuousAt ψ x})).ae_euclideanHausdorffMeasure_inter_preimage_eq_zero volume
      (k := 0)
      (by rwa [add_zero, Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hθ])
  filter_upwards [h] with y hy t
  by_contra hc
  rw [inter_preimage_orthogonalProjectionOnto_singleton_eq_image,
    Measure.euclideanHausdorffMeasure_zero] at hy
  have h1 := measure_mono_null (singleton_subset_iff.2
    (mem_image_of_mem (fun t : ℝ ↦ (y : E) + t • θ)
      (show t ∈ {t : ℝ | (y : E) + t • θ ∈ {x | ¬ContinuousAt ψ x}} from hc))) hy
  rw [Measure.hausdorffMeasure_zero_singleton] at h1
  exact one_ne_zero h1

/-- Transfer of an almost-everywhere property of `E` to almost every point of almost every line
parallel to a unit vector `θ`. -/
private theorem ae_ae_line {θ : E} (hθ : ‖θ‖ = 1) {p : E → Prop} (h : ∀ᵐ x, p x) :
    ∀ᵐ y : (ℝ ∙ θ)ᗮ, ∀ᵐ t : ℝ, p ((y : E) + t • θ) := by
  filter_upwards [Measure.ae_ae_of_ae_prod ((measurePreserving_orthogonalLineEquiv θ hθ)
    |>.quasiMeasurePreserving.ae h)] with y hy
  simpa only [orthogonalLineEquiv_apply] using hy

/-- The real representative of a convex `ψ` is differentiable at almost every point of the
effective domain on almost every line parallel to a unit vector `θ`. -/
private theorem ae_ae_differentiableAt_line (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) {θ : E} (hθ : ‖θ‖ = 1) :
    ∀ᵐ y : (ℝ ∙ θ)ᗮ, ∀ᵐ t : ℝ, ψ ((y : E) + t • θ) ≠ ⊤ →
      DifferentiableAt ℝ (fun x ↦ (ψ x).toReal) ((y : E) + t • θ) := by
  filter_upwards [ae_ae_line hθ
    (ae_eventually_ne_top_and_differentiableAt_toReal (μ := volume) hψ hbot)] with y hy
  filter_upwards [hy] with t ht h
  exact (ht h).2

/-- The key identity behind the barycenter of a moment measure: for a unit vector `θ`,
`∫ ⟪∇ψ, θ⟫ e ^ (-ψ) = 0`, with an integrable integrand. It is proved line by line, along the lines
parallel to `θ`, from the one-dimensional case. -/
private theorem integral_inner_gradient_mul_exp_neg_eq_zero
    (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥)
    (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0)
    (h0 : ∫⁻ x, EReal.exp (-ψ x) ≠ 0) (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) {θ : E}
    (hθ : ‖θ‖ = 1) :
    Integrable (fun x ↦ ⟪∇ (fun x ↦ (ψ x).toReal) x, θ⟫ * (EReal.exp (-ψ x)).toReal) ∧
      ∫ x, ⟪∇ (fun x ↦ (ψ x).toReal) x, θ⟫ * (EReal.exp (-ψ x)).toReal = 0 := by
  set Φ : E → ℝ := fun x ↦ ⟪∇ (fun x ↦ (ψ x).toReal) x, θ⟫ * (EReal.exp (-ψ x)).toReal
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have htend := tendsto_cocompact_of_lintegral_exp_neg (μ := volume) hψ hbot h0 htop
  obtain ⟨A, b, hA, hb, hfb⟩ :=
    (logConcave_exp_neg hψ hbot).exists_le_mul_exp_neg_mul_norm (μ := volume) h0 htop
  have hL := measurePreserving_orthogonalLineEquiv θ hθ
  -- Almost every line parallel to `θ` is good: `ψ` is continuous on it, and differentiable at
  -- almost every point of it in the effective domain.
  have hgood :=
    (ae_forall_continuousAt_add_smul hZ hθ0).and (ae_ae_differentiableAt_line hψ hbot hθ)
  -- On the line through `y ⊥ θ`, the density is at most `A e ^ (-b ‖y‖)`.
  have hM : ∀ (y : (ℝ ∙ θ)ᗮ) (t : ℝ),
      (EReal.exp (-ψ ((y : E) + t • θ))).toReal ≤ A * Real.exp (-(b * ‖y‖)) := by
    intro y t
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfb _)).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hinner : ⟪(y : E), t • θ⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm,
        (Submodule.mem_orthogonal_singleton_iff_inner_right).1 y.prop, mul_zero]
    have hsq : ‖(y : E)‖ ^ 2 ≤ ‖(y : E) + t • θ‖ ^ 2 := by
      rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
      nlinarith [mul_self_nonneg ‖t • θ‖]
    have hle := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
    rw [← Submodule.norm_coe y]
    gcongr
  have hline : ∀ y : (ℝ ∙ θ)ᗮ, ((∀ t : ℝ, ContinuousAt ψ ((y : E) + t • θ)) ∧
      ∀ᵐ t : ℝ, ψ ((y : E) + t • θ) ≠ ⊤ →
        DifferentiableAt ℝ (fun x ↦ (ψ x).toReal) ((y : E) + t • θ)) → _ := fun y hy ↦
    line_integral_inner_gradient_mul_exp_neg hψ hbot htend hθ0 hy.1 hy.2 (by positivity) (hM y)
  have hmeas : AEStronglyMeasurable Φ volume :=
    ((Measurable.inner (measurable_gradient _) measurable_const).aestronglyMeasurable).mul
      ((logConcave_exp_neg hψ hbot).aemeasurable.ennreal_toReal).aestronglyMeasurable
  have hint : Integrable Φ := by
    refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral, lintegral_eq_lintegral_lintegral_line θ hθ hmeas.eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae (hgood.mono fun y hy ↦ (hline y hy).2.2)) ?_
    simpa only [mul_assoc] using
      ((integrable_exp_neg_mul_norm volume hb).const_mul (2 * A)).lintegral_lt_top
  refine ⟨hint, ?_⟩
  rw [← hL.integral_comp (orthogonalLineEquiv θ hθ).toHomeomorph.measurableEmbedding]
  change ∫ z, Φ (orthogonalLineEquiv θ hθ z) ∂(volume.prod volume) = 0
  rw [integral_prod (fun z ↦ Φ (orthogonalLineEquiv θ hθ z))
    (hL.integrable_comp_of_integrable hint)]
  refine integral_eq_zero_of_ae (hgood.mono fun y hy ↦ ?_)
  simpa only [Φ, orthogonalLineEquiv_apply, Pi.zero_apply] using (hline y hy).2.1

/-- The vector field `e ^ (-ψ) ∇ψ` is integrable, being integrable along an orthonormal basis. -/
private theorem integrable_smul_gradient (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0)
    (h0 : ∫⁻ x, EReal.exp (-ψ x) ≠ 0) (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) :
    Integrable fun x ↦ (EReal.exp (-ψ x)).toReal • ∇ (fun x ↦ (ψ x).toReal) x := by
  set b := stdOrthonormalBasis ℝ E
  have hi := fun i ↦
    (integral_inner_gradient_mul_exp_neg_eq_zero hψ hbot hZ h0 htop (b.orthonormal.1 i)).1
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun i _ ↦ (hi i).norm)
    (((logConcave_exp_neg hψ hbot).aemeasurable.ennreal_toReal).aestronglyMeasurable.smul
      (measurable_gradient _).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  set v := (EReal.exp (-ψ x)).toReal • ∇ (fun x ↦ (ψ x).toReal) x
  calc ‖v‖ = ‖∑ i, ⟪b i, v⟫ • b i‖ := by rw [b.sum_repr']
    _ ≤ ∑ i, ‖⟪b i, v⟫ • b i‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      rw [norm_smul, b.orthonormal.1 i, mul_one, inner_smul_right, real_inner_comm, mul_comm]

/-- The density `e ^ (-ψ)` is finite everywhere. -/
private theorem ae_exp_neg_lt_top (hbot : ∀ x, ψ x ≠ ⊥) :
    ∀ᵐ x, EReal.exp (-ψ x) < ∞ :=
  ae_of_all _ fun x ↦ EReal.exp_lt_top_iff.2 (lt_top_iff_ne_top.2 (by
    rw [Ne, EReal.neg_eq_top_iff]; exact hbot x))

/-- The moment measure of a convex function `ψ` with `∫ e ^ (-ψ) < ∞`, whose discontinuity set is
`μHE[n - 1]`-null (for instance an essentially continuous `ψ`), has a first moment. -/
theorem integrable_momentMeasure (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) :
    Integrable (fun y ↦ y) (momentMeasure ψ) := by
  by_cases h0 : ∫⁻ x, EReal.exp (-ψ x) = 0
  · rw [momentMeasure_eq_zero_iff.2 h0]
    exact integrable_zero_measure
  rw [momentMeasure, integrable_map_measure (g := fun y : E ↦ y) aestronglyMeasurable_id
    (measurable_gradient _).aemeasurable, integrable_withDensity_iff_integrable_smul₀'
      (logConcave_exp_neg hψ hbot).aemeasurable (ae_exp_neg_lt_top hbot)]
  exact integrable_smul_gradient hψ hbot hZ h0 htop

/-- **The barycenter of a moment measure is the origin** [CEK, Proposition 1]: for a convex
function `ψ` with `∫ e ^ (-ψ) < ∞` whose discontinuity set is `μHE[n - 1]`-null (for instance an
essentially continuous `ψ`), `∫ y d(μ_ψ)(y) = 0`. -/
theorem integral_momentMeasure (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) :
    ∫ y, y ∂(momentMeasure ψ) = 0 := by
  by_cases h0 : ∫⁻ x, EReal.exp (-ψ x) = 0
  · rw [momentMeasure_eq_zero_iff.2 h0, integral_zero_measure]
  rw [momentMeasure, integral_map (f := fun y : E ↦ y) (measurable_gradient _).aemeasurable
    aestronglyMeasurable_id,
    integral_withDensity_eq_integral_toReal_smul₀ (logConcave_exp_neg hψ hbot).aemeasurable
      (ae_exp_neg_lt_top hbot)]
  set b := stdOrthonormalBasis ℝ E
  rw [← b.sum_repr' (∫ x, _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← integral_inner (integrable_smul_gradient hψ hbot hZ h0 htop)]
  have h (x : E) : ⟪b i, (EReal.exp (-ψ x)).toReal • ∇ (fun x ↦ (ψ x).toReal) x⟫ =
      ⟪∇ (fun x ↦ (ψ x).toReal) x, b i⟫ * (EReal.exp (-ψ x)).toReal := by
    rw [inner_smul_right, real_inner_comm, mul_comm]
  simp_rw [h, (integral_inner_gradient_mul_exp_neg_eq_zero hψ hbot hZ h0 htop
    (b.orthonormal.1 i)).2, zero_smul]

/-- If the moment measure of `ψ` is carried by the hyperplane `{⟪y, θ⟫ = c}`, then
`⟪∇ψ, θ⟫ = c` almost everywhere on the effective domain of `ψ`. -/
private theorem ae_inner_gradient_eq_of_ae_momentMeasure
    (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥) {θ : E} {c : ℝ}
    (h : ∀ᵐ y ∂(momentMeasure ψ), ⟪y, θ⟫ = c) :
    ∀ᵐ x, ψ x ≠ ⊤ → ⟪∇ (fun x ↦ (ψ x).toReal) x, θ⟫ = c := by
  have hS : MeasurableSet {y : E | ¬⟪y, θ⟫ = c} :=
    (measurableSet_singleton c).compl.preimage (Measurable.inner measurable_id measurable_const)
  rw [ae_iff, momentMeasure, Measure.map_apply (measurable_gradient _) hS,
    withDensity_apply_eq_zero' (logConcave_exp_neg hψ hbot).aemeasurable] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx hxtop
  by_contra hne
  refine hx ⟨?_, hne⟩
  simpa only [mem_ofPred_eq, ne_eq, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff] using hxtop

/-- The unit-vector case of `not_ae_inner_eq_momentMeasure`. -/
private theorem not_ae_inner_eq_momentMeasure_of_norm_eq_one
    (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥)
    (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0) (h0 : ∫⁻ x, EReal.exp (-ψ x) ≠ 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) {θ : E} (hθ : ‖θ‖ = 1) (c : ℝ) :
    ¬∀ᵐ y ∂(momentMeasure ψ), ⟪y, θ⟫ = c := by
  intro h
  have hθ0 : θ ≠ 0 := by rintro rfl; simp at hθ
  have hae := ae_inner_gradient_eq_of_ae_momentMeasure hψ hbot h
  -- By the barycenter identity, the constant value `c` of `⟪∇ψ, θ⟫` is `0`.
  have hc : c = 0 := by
    have hint := (integral_inner_gradient_mul_exp_neg_eq_zero hψ hbot hZ h0 htop hθ).2
    rw [integral_congr_ae (g := fun x ↦ c * (EReal.exp (-ψ x)).toReal) (hae.mono fun x hx ↦ ?_),
      integral_const_mul, integral_toReal (logConcave_exp_neg hψ hbot).aemeasurable
        (ae_exp_neg_lt_top hbot)] at hint
    · exact (mul_eq_zero.1 hint).resolve_right (ENNReal.toReal_pos h0 htop).ne'
    · by_cases hx' : ψ x = ⊤
      · simp [hx']
      · rw [hx hx']
  subst hc
  -- Hence almost every line parallel to `θ` misses the effective domain of `ψ`.
  have htend := tendsto_cocompact_of_lintegral_exp_neg (μ := volume) hψ hbot h0 htop
  have hempty : ∀ᵐ y : (ℝ ∙ θ)ᗮ, ∀ t : ℝ, ψ ((y : E) + t • θ) = ⊤ := by
    filter_upwards [ae_forall_continuousAt_add_smul hZ hθ0,
      ae_ae_differentiableAt_line hψ hbot hθ, ae_ae_line hθ hae] with y hcont hdiff hy
    have hI := (convexOn_line hψ hbot (y : E) θ).eq_empty_of_ae_rightDeriv_eq_zero
      (isOpen_setOf_line_ne_top hcont) (isCompact_setOf_line_le hbot htend hθ0 hcont) (by
        filter_upwards [ae_rightDeriv_line_eq hdiff, hy] with t h1 h2 htI
        rw [h1 htI, h2 htI])
    exact fun t ↦ by_contra fun ht ↦ (hI ▸ ht : t ∈ (∅ : Set ℝ))
  refine h0 ?_
  rw [lintegral_eq_lintegral_lintegral_line θ hθ (logConcave_exp_neg hψ hbot).aemeasurable]
  refine (lintegral_congr_ae (hempty.mono fun y hy ↦ ?_)).trans lintegral_zero
  simp only [hy, EReal.neg_top, EReal.exp_bot, lintegral_zero]

/-- **The moment measure is not carried by a hyperplane** [CEK, Proposition 1]: if `ψ` is a convex
function with `0 < ∫ e ^ (-ψ) < ∞` whose discontinuity set is `μHE[n - 1]`-null (for instance an
essentially continuous `ψ`), then its moment measure is not concentrated on any affine hyperplane
`{y | ⟪y, θ⟫ = c}`, `θ ≠ 0`. -/
theorem not_ae_inner_eq_momentMeasure (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hbot : ∀ x, ψ x ≠ ⊥) (hZ : μHE[finrank ℝ E - 1] {x | ¬ContinuousAt ψ x} = 0)
    (h0 : ∫⁻ x, EReal.exp (-ψ x) ≠ 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) {θ : E} (hθ : θ ≠ 0) (c : ℝ) :
    ¬∀ᵐ y ∂(momentMeasure ψ), ⟪y, θ⟫ = c := by
  refine fun h ↦ not_ae_inner_eq_momentMeasure_of_norm_eq_one hψ hbot hZ h0 htop
    (norm_smul_inv_norm (𝕜 := ℝ) hθ) (‖θ‖⁻¹ * c) (h.mono fun y hy ↦ ?_)
  rw [real_inner_smul_right, hy]
  rfl

/-! ### Examples -/

/-- The norm is essentially continuous. -/
example : EssentiallyContinuous fun x : E ↦ (‖x‖ : EReal) :=
  convexOn_univ_norm.essentiallyContinuous_coe

/-- In dimension at least `2`, the function equal to `0` at the origin and to `∞` elsewhere is
essentially continuous, although it is discontinuous at the origin: a point is null for the
`(n - 1)`-dimensional Hausdorff measure. -/
example (hE : 2 ≤ finrank ℝ E) :
    EssentiallyContinuous (({0}ᶜ : Set E).indicator fun _ ↦ (⊤ : EReal)) ∧
      ¬ContinuousAt (({0}ᶜ : Set E).indicator fun _ ↦ (⊤ : EReal)) 0 := by
  have := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by lia)
  set f : E → EReal := ({0}ᶜ : Set E).indicator fun _ ↦ ⊤
  have hzero : ¬ContinuousAt f 0 := fun h ↦ by
    have hne : ∀ᶠ x in 𝓝[≠] (0 : E), f x < ⊤ :=
      (h.eventually_lt_const (by simp [f])).filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx, hx0⟩ := (hne.and self_mem_nhdsWithin).exists
    exact hx.ne (indicator_of_mem hx0 _)
  refine ⟨⟨isClosed_singleton.isOpen_compl.lowerSemicontinuous_indicator le_top, ?_⟩, hzero⟩
  refine measure_mono_null (t := {0}) (fun x hx ↦ by_contra fun hx0 ↦ hx ?_) ?_
  · refine (continuousAt_const (y := (⊤ : EReal))).congr ?_
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hx0] with z hz
    exact (indicator_of_mem hz fun _ ↦ (⊤ : EReal)).symm
  · have : NullSingletonClass (μH[(finrank ℝ E - 1 : ℕ)] : Measure E) :=
      Measure.nullSingletonClass_hausdorff E (by exact_mod_cast (by lia : 0 < finrank ℝ E - 1))
    simp [Measure.euclideanHausdorffMeasure_def]

/-- The moment measure of an essentially continuous convex `ψ` with `0 < ∫ e ^ (-ψ) < ∞` has
barycenter `0` and is not carried by a hyperplane. -/
example (hψ : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hbot : ∀ x, ψ x ≠ ⊥)
    (hcont : EssentiallyContinuous ψ) (h0 : ∫⁻ x, EReal.exp (-ψ x) ≠ 0)
    (htop : ∫⁻ x, EReal.exp (-ψ x) ≠ ∞) :
    ∫ y, y ∂(momentMeasure ψ) = 0 ∧
      ∀ θ : E, θ ≠ 0 → ∀ c : ℝ, ¬∀ᵐ y ∂(momentMeasure ψ), ⟪y, θ⟫ = c :=
  ⟨integral_momentMeasure hψ hbot hcont.2 htop,
    fun _ hθ c ↦ not_ae_inner_eq_momentMeasure hψ hbot hcont.2 h0 htop hθ c⟩

end InnerProduct

end TauCeti
