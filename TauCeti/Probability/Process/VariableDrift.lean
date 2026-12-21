/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Monotone.Extension
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.Process.AdditiveDrift

/-!
# Variable drift

`MeasureTheory.Adapted.variableDrift_upper` bounds the expected time to fall below `xmin`
when the conditional expected decrease is at least a nondecreasing function `h` of the
current state. The estimate holds on each event known at time zero. Only values of `h`
between `xmin` and possible pre-hit states matter.

The change of scale integrates a weight `w` equal to `1 / h` on the part of the state
interval at or above `xmin` and constant below `xmin`. More generally,
`MeasureTheory.IsStoppingTime.weightedDrift_upper` works for any nonnegative antitone
weight giving integrable potentials. Its primitive is concave, with a supporting line
even at jumps of `w`. Conditional Jensen's inequality then reduces the estimate to
`MeasureTheory.IsStoppingTime.additiveDrift_upper`.

## Reference

T. Kötzing and M. S. Krejca, *First-hitting times under additive drift*, arXiv:1805.09415v1
(2018), Theorem 9 and Appendix A.3.
-/

public section

open scoped ENNReal
open Set

namespace MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}
  {X : ℕ → Ω → ℝ} {A : Set Ω}

/-- If `w (X t) * (X t - μ[X (t + 1) | ℱ t]) ≥ 1` before a stopping time for a nonnegative
antitone weight `w`, then the integral of the stopping time over any initial event is bounded
by the integral there of `∫ z in 0..X 0 ω, w z`. Both the original and the transformed process
must be integrable at each time, but nonnegativity is required only through the stop. -/
theorem IsStoppingTime.weightedDrift_upper [SigmaFiniteFiltration μ ℱ] {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) (hint : ∀ t, Integrable (X t) μ)
    {w : ℝ → ℝ} (hw : Antitone w) (hw₀ : ∀ x, 0 ≤ w x)
    (hG : ∀ t, Integrable (fun ω ↦ ∫ z in 0..X t ω, w z) μ)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) ≤ τ ω → 0 ≤ X t ω)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < τ ω →
      1 ≤ w (X t ω) * (X t ω - μ[X (t + 1) | ℱ t] ω))
    (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, ENat.toENNReal (τ ω) ∂μ ≤
      ENNReal.ofReal (∫ ω in A, (∫ z in 0..X 0 ω, w z) ∂μ) := by
  let G (x : ℝ) := ∫ z in 0..x, w z
  have hcont : Continuous G := intervalIntegral.continuous_primitive
    (fun _ _ ↦ hw.intervalIntegrable) 0
  have hsupp (x y : ℝ) : w x * (x - y) ≤ G x - G y := by
    dsimp only [G]
    rw [intervalIntegral.integral_interval_sub_left hw.intervalIntegrable
      hw.intervalIntegrable, intervalIntegral.integral_symm]
    simpa only [intervalIntegral.integral_neg, neg_mul, ← mul_neg, neg_sub] using
      (hw.neg.monotoneOn (uIcc x y)).mul_sub_le_intervalIntegral
  -- Take the weighted sum of the two supporting-line bounds at the barycentre.
  have hconc : ConcaveOn ℝ univ G := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set z := a * x + b * y with hz
    have hcancel : a * (w z * (z - x)) + b * (w z * (z - y)) = 0 := by
      linear_combination w z * z * hab - w z * hz
    linarith [mul_le_mul_of_nonneg_left (hsupp z x) ha,
      mul_le_mul_of_nonneg_left (hsupp z y) hb, congrArg (· * G z) hab]
  refine (hτ.additiveDrift_upper hG one_pos ?_ ?_ hA).trans_eq (by simp)
  · exact fun t ↦ (hnonneg t).mono fun ω h hle ↦
      intervalIntegral.integral_nonneg_of_forall (h hle) hw₀
  · intro t
    filter_upwards [hconc.condExp_map_le_univ (ℱ.le t) hcont.upperSemicontinuous
      (hint (t + 1)) (hG (t + 1)), hdrift t] with ω hj hd hlt
    exact hj.trans (le_sub_comm.mp ((hd hlt).trans (hsupp _ _)))

variable {xmin : ℝ} {D : Set ℝ} {h : ℝ → ℝ}

/-- Extend the reciprocal drift to a bounded weight on all of `ℝ`. Freezing it below
`xmin` makes the potential linear there, including on steps that cross the threshold. -/
private theorem exists_variableDrift_weight (hxmin : 0 ≤ xmin) (hD : D.OrdConnected)
    (hxD : xmin ∈ D) (hmono : MonotoneOn h D) (hpos : 0 < h xmin) :
    ∃ w : ℝ → ℝ, Antitone w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, w x ≤ (h xmin)⁻¹) ∧
      ∀ x ∈ D, xmin ≤ x → w x = (h x)⁻¹ ∧
        (∫ z in 0..x, w z) = xmin / h xmin + ∫ z in xmin..x, (h z)⁻¹ := by
  have hanti : AntitoneOn (fun z ↦ (h z)⁻¹) (D ∩ Ici xmin) := fun _ hx _ hy hxy ↦
    inv_anti₀ (hpos.trans_le (hmono hxD hx.1 hx.2)) (hmono hx.1 hy.1 hxy)
  have hnn : ∀ x ∈ D ∩ Ici xmin, 0 ≤ (h x)⁻¹ := fun x hx ↦
    inv_nonneg.mpr (hpos.le.trans (hmono hxD hx.1 hx.2))
  obtain ⟨v, hv, heq⟩ := hanti.exists_antitone_extension
    ⟨0, forall_mem_image.mpr hnn⟩
    ⟨(h xmin)⁻¹, forall_mem_image.mpr fun _ hx ↦ hanti ⟨hxD, le_rfl⟩ hx hx.2⟩
  let w (x : ℝ) := max 0 (v (max x xmin))
  have hw : Antitone w := fun _ _ hxy ↦ max_le_max le_rfl (hv (max_le_max hxy le_rfl))
  have hright (x : ℝ) (hx : x ∈ D ∩ Ici xmin) : w x = (h x)⁻¹ := by
    dsimp only [w]
    rw [max_eq_left hx.2, ← heq hx, max_eq_right (hnn x hx)]
  have hleft (x : ℝ) (hx : x ≤ xmin) : w x = (h xmin)⁻¹ := by
    dsimp only [w]
    rw [max_eq_right hx, ← heq ⟨hxD, le_rfl⟩, max_eq_right (inv_nonneg.mpr hpos.le)]
  refine ⟨w, hw, fun _ ↦ le_max_left _ _, fun x ↦ ?_,
    fun x hx hle ↦ ⟨hright x ⟨hx, hle⟩, ?_⟩⟩
  · rcases le_total x xmin with h | h
    · exact (hleft x h).le
    · exact (hw h).trans_eq (hleft xmin le_rfl)
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable (b := xmin)) hw.intervalIntegrable]
    congr 1
    · refine (intervalIntegral.integral_congr (g := fun _ ↦ (h xmin)⁻¹) ?_).trans ?_
      · rw [uIcc_of_le hxmin]
        exact fun _ hz ↦ hleft _ hz.2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_eq_mul_inv]
    · apply intervalIntegral.integral_congr
      rw [uIcc_of_le hle]
      exact fun z hz ↦ hright z ⟨hD.out hxD hx hz, hz.1⟩

/-- **Variable drift upper bound** (Kötzing–Krejca, Theorem 9). Let `T` be the first time
`X` falls below `xmin > 0`. Suppose `X` starts at or above `xmin`, is nonnegative through
`T`, and before `T` lies in an interval `D` where its conditional expected decrease is at
least `h (X t)`. If `h` is nondecreasing on `D` and positive at `xmin ∈ D`, then on each
event known at time zero the mean of `T` is bounded by the integral of
`xmin / h xmin + ∫ z in xmin..X 0 ω, (h z)⁻¹`. -/
theorem Adapted.variableDrift_upper (hX : Adapted ℱ X) (hint : ∀ t, Integrable (X t) μ)
    (hxmin : 0 < xmin) (hD : D.OrdConnected) (hxD : xmin ∈ D)
    (hmono : MonotoneOn h D) (hpos : 0 < h xmin) (hstart : ∀ᵐ ω ∂μ, xmin ≤ X 0 ω)
    (hnonneg : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      (t : ℕ∞) ≤ Function.hittingAfter (X · ω) (Iio xmin) 0 → 0 ≤ X t ω)
    (hmem : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      (t : ℕ∞) < Function.hittingAfter (X · ω) (Iio xmin) 0 → X t ω ∈ D)
    (hdrift : ∀ t : ℕ, ∀ᵐ ω ∂μ, (t : ℕ∞) < Function.hittingAfter (X · ω) (Iio xmin) 0 →
      h (X t ω) ≤ X t ω - μ[X (t + 1) | ℱ t] ω)
    (hA : MeasurableSet[ℱ 0] A) :
    ∫⁻ ω in A, ENat.toENNReal (Function.hittingAfter (X · ω) (Iio xmin) 0) ∂μ ≤
      ENNReal.ofReal (xmin / h xmin * μ.real A + ∫ ω in A, (∫ z in xmin..X 0 ω, (h z)⁻¹) ∂μ) := by
  -- The positive lower bound on the integrable starting value implies finiteness.
  have : IsFiniteMeasure μ :=
    ⟨(measure_mono_ae (s := univ) (hstart.mono fun _ h _ ↦ h)).trans_lt
      ((hint 0).measure_ge_lt_top hxmin)⟩
  obtain ⟨w, hw, hw₀, hb, heq⟩ := exists_variableDrift_weight hxmin.le hD hxD hmono hpos
  have hT := hX.isStoppingTime_hittingAfter (s := Iio xmin) (n := 0) measurableSet_Iio
  have hLip : LipschitzWith (h xmin)⁻¹.toNNReal (fun x ↦ ∫ z in 0..x, w z) := by
    refine TauCeti.intervalIntegral.lipschitzWith_primitive hw.locallyIntegrable
      (ae_of_all _ fun x ↦ ?_) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ x)]
    exact (hb x).trans (Real.le_coe_toNNReal _)
  have hG (t : ℕ) : Integrable (fun ω ↦ ∫ z in 0..X t ω, w z) μ :=
    memLp_one_iff_integrable.mp
      (hLip.comp_memLp (by simp) (memLp_one_iff_integrable.mpr (hint t)))
  refine (hT.weightedDrift_upper hint hw hw₀ hG hnonneg ?_ hA).trans_eq ?_
  · intro t
    filter_upwards [hmem t, hdrift t] with ω hm hd hlt
    have hx : xmin ≤ X t ω := not_lt.mp (Function.notMem_of_lt_hittingAfter t.zero_le hlt)
    rw [(heq _ (hm hlt) hx).1, le_inv_mul_iff₀ (hpos.trans_le (hmono hxD (hm hlt) hx)), mul_one]
    exact hd hlt
  · have hinit : ∀ᵐ ω ∂μ, (∫ z in 0..X 0 ω, w z) =
        xmin / h xmin + ∫ z in xmin..X 0 ω, (h z)⁻¹ := by
      filter_upwards [hstart, hmem 0] with ω hx hm
      refine (heq _ (hm ?_) hx).2
      refine lt_of_not_ge fun hle ↦ ?_
      obtain ⟨s, hs, hs'⟩ := Function.hittingAfter_le_iff.mp hle
      simp [Nat.eq_zero_of_le_zero hs.2, hx.not_gt] at hs'
    rw [setIntegral_congr_ae (ℱ.le 0 _ hA) (hinit.mono fun _ h _ ↦ h)]
    congr 1
    have hi : Integrable (fun ω ↦ ∫ z in xmin..X 0 ω, (h z)⁻¹) μ :=
      ((hG 0).sub (integrable_const (xmin / h xmin))).congr (hinit.mono fun ω he ↦ by
        simp only [Pi.sub_apply, he, add_sub_cancel_left])
    rw [integral_add (integrable_const _) hi.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]

end MeasureTheory
