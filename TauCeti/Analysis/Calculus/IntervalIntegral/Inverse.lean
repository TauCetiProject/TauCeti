/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.DomRestrict
import TauCeti.Analysis.ODE.Regularity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Inverting the integral of a positive continuous function

For a function continuous and positive on a compact real interval, its accumulated integral
has a strictly increasing `C¹` inverse on the interval from zero to the total integral.
The inverse extends to a `C¹` function on all of `ℝ` and has derivative the reciprocal of
the original function on the integral's range. This supplies the real-calculus construction
used in arc-length reparametrization.

On an open interval, a positive continuous weight also gives a strictly increasing primitive
with open interval image. Its inverse on that image has derivative given by the reciprocal
weight. For a `C^n` weight, the primitive and its inverse gain one derivative. On a closed
interval, the primitive of a `C^n` weight is `C^(n + 1)`, and for a positive weight its inverse
is `C^n`.

## Main results

* `TauCeti.exists_contDiff_inverse_intervalIntegral`: an inverse for the accumulated integral,
  with both inverse identities and its derivative.
* `TauCeti.intervalIntegral.contDiffOn_invFunOn_primitive`: smoothness of the inverse
  on the image of an open interval.
* `TauCeti.intervalIntegral.contDiffOn_primitive_Icc` and
  `TauCeti.exists_contDiffOn_inverse_intervalIntegral`: smoothness of the primitive and of its
  inverse on closed intervals.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TauCeti

namespace intervalIntegral

variable {w : ℝ → ℝ} {s : Set ℝ} {a t : ℝ}

/-- The primitive of a continuous weight on an open interval has derivative equal to the weight. -/
theorem hasDerivAt_primitive (hw : ContinuousOn w s) (hs : IsOpen s) (hc : s.OrdConnected)
    (ha : a ∈ s) (ht : t ∈ s) : HasDerivAt (fun b ↦ ∫ r in a..b, w r) (w t) t :=
  _root_.intervalIntegral.integral_hasDerivAt_right
    (hw.mono (hc.uIcc_subset ha ht)).intervalIntegrable
    (hw.stronglyMeasurableAtFilter hs t ht) (hw.continuousAt (hs.mem_nhds ht))

/-- The primitive of a continuous weight is continuous on the open interval. -/
theorem continuousOn_primitive_of_isOpen (hw : ContinuousOn w s) (hs : IsOpen s)
    (hc : s.OrdConnected)
    (ha : a ∈ s) : ContinuousOn (fun b ↦ ∫ r in a..b, w r) s :=
  fun _t ht ↦ (hasDerivAt_primitive hw hs hc ha ht).continuousAt.continuousWithinAt

/-- The primitive of a `C^n` weight on an open interval is `C^(n+1)`. -/
theorem contDiffOn_primitive {n : ℕ∞} (hw : ContDiffOn ℝ n w s) (hs : IsOpen s)
    (hc : s.OrdConnected) (ha : a ∈ s) : ContDiffOn ℝ (n + 1) (fun b ↦ ∫ r in a..b, w r) s := by
  have hd (b : ℝ) (hb : b ∈ s) := hasDerivAt_primitive hw.continuousOn hs hc ha hb
  exact (contDiffOn_succ_iff_deriv_of_isOpen hs).2
    ⟨fun b hb ↦ (hd b hb).differentiableAt.differentiableWithinAt, by simp,
      hw.congr fun b hb ↦ (hd b hb).deriv⟩

/-- A continuous positive weight has a strictly increasing primitive. -/
theorem strictMonoOn_primitive (hw : ContinuousOn w s) (hs : IsOpen s) (hc : s.OrdConnected)
    (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) : StrictMonoOn (fun b ↦ ∫ r in a..b, w r) s := by
  refine strictMonoOn_of_deriv_pos hc.convex (continuousOn_primitive_of_isOpen hw hs hc ha) ?_
  intro b hb
  rw [(hasDerivAt_primitive hw hs hc ha (interior_subset hb)).deriv]
  exact hpos b (interior_subset hb)

/-- The primitive of a continuous positive weight maps an open interval onto an open set. -/
theorem isOpen_image_primitive (hw : ContinuousOn w s) (hs : IsOpen s) (hc : s.OrdConnected)
    (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) : IsOpen ((fun b ↦ ∫ r in a..b, w r) '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (strictMonoOn_primitive hw hs hc ha hpos).image_mem_nhds
    (continuousOn_primitive_of_isOpen hw hs hc ha) (hs.mem_nhds hb)

/-- The image of an open interval under the primitive of a continuous weight is an interval. -/
theorem ordConnected_image_primitive (hw : ContinuousOn w s) (hs : IsOpen s) (hc : s.OrdConnected)
    (ha : a ∈ s) : ((fun b ↦ ∫ r in a..b, w r) '' s).OrdConnected :=
  (hc.isPreconnected.image _ (continuousOn_primitive_of_isOpen hw hs hc ha)).ordConnected

/-- The inverse of the primitive of a positive continuous weight is a left inverse on the interval.
The reverse identity on the image is given by `Function.invFunOn_eq`. -/
theorem leftInvOn_invFunOn_primitive (hw : ContinuousOn w s) (hs : IsOpen s)
    (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) :
    LeftInvOn (invFunOn (fun b ↦ ∫ r in a..b, w r) s) (fun b ↦ ∫ r in a..b, w r) s :=
  (strictMonoOn_primitive hw hs hc ha hpos).injOn.leftInvOn_invFunOn

/-- At the image of a point in the interval, the inverse primitive has derivative the reciprocal
of the positive weight. -/
theorem hasDerivAt_invFunOn_primitive (hw : ContinuousOn w s) (hs : IsOpen s)
    (hc : s.OrdConnected) (ha : a ∈ s) (ht : t ∈ s) (hpos : ∀ t ∈ s, 0 < w t) :
    HasDerivAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s) (w t)⁻¹ (∫ r in a..t, w r) :=
  (strictMonoOn_primitive hw hs hc ha hpos).hasDerivAt_invFunOn
    (continuousOn_primitive_of_isOpen hw hs hc ha) (hs.mem_nhds ht)
    (hasDerivAt_primitive hw hs hc ha ht) (hpos t ht).ne'

/-- The inverse primitive of a positive `C^n` weight is `C^(n+1)` on the image of the interval. -/
theorem contDiffOn_invFunOn_primitive {n : ℕ∞} (hw : ContDiffOn ℝ n w s) (hs : IsOpen s)
    (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) :
    ContDiffOn ℝ (n + 1) (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      ((fun b ↦ ∫ r in a..b, w r) '' s) := by
  refine (contDiffOn_primitive hw hs hc ha).contDiffOn_invFunOn (by simp) hs
    (strictMonoOn_primitive hw.continuousOn hs hc ha hpos).injOn ?_
  intro b hb
  have hd := (hasDerivAt_primitive hw.continuousOn hs hc ha hb).hasFDerivAt_equiv
    (hpos b hb).ne'
  exact ⟨_, hd.fderiv.symm⟩

/-- The primitive of a function continuous on `[a, b]` has it as its derivative within `[a, b]`. -/
theorem hasDerivWithinAt_primitive_Icc {b : ℝ} (hw : ContinuousOn w (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ r in a..u, w r) (w t) (Icc a b) t :=
  haveI := Fact.mk ht
  _root_.intervalIntegral.integral_hasDerivWithinAt_right
    ((hw.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    (hw.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hw t ht)

/-- On a closed interval, the primitive of a `C^n` function is `C^(n + 1)`. -/
theorem contDiffOn_primitive_Icc {n : ℕ∞} {b : ℝ} (hab : a < b) (hw : ContDiffOn ℝ n w (Icc a b)) :
    ContDiffOn ℝ (n + 1) (fun u ↦ ∫ r in a..u, w r) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) := hasDerivWithinAt_primitive_Icc hw.continuousOn ht
  exact (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).2
    ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp,
      hw.congr fun t ht ↦ (hd t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩

end intervalIntegral

/-- The accumulated integral of a continuous function bounded below by a positive constant `m` is
inverted by a `C¹`, `m⁻¹`-Lipschitz order isomorphism of `ℝ` whose derivative is the reciprocal of
the function at the inverse point. -/
theorem exists_orderIso_contDiff_inverse_intervalIntegral {w : ℝ → ℝ} (hw : Continuous w)
    {m : ℝ} (hm : 0 < m) (hwm : ∀ t, m ≤ w t) (a : ℝ) :
    ∃ ψ : ℝ ≃o ℝ, ContDiff ℝ 1 ψ ∧ LipschitzWith (Real.toNNReal m⁻¹) ψ ∧
      (∀ t, ψ (∫ r in a..t, w r) = t) ∧
      (∀ s, (∫ r in a..ψ s, w r) = s) ∧ ∀ s, HasDerivAt ψ (w (ψ s))⁻¹ s := by
  let φ : ℝ → ℝ := fun t ↦ ∫ r in a..t, w r
  have hwpos : ∀ t, 0 < w t := fun t ↦ hm.trans_le (hwm t)
  have hφ : ∀ t, HasDerivAt φ (w t) t := fun t ↦ (hw.integral_hasStrictDerivAt a t).hasDerivAt
  have hφcont : Continuous φ := continuous_iff_continuousAt.2 fun t ↦ (hφ t).continuousAt
  have hφmono : StrictMono φ := strictMono_of_hasDerivAt_pos hφ hwpos
  obtain ⟨htop, hbot⟩ :=
    tendsto_intervalIntegral_atTop_atBot (fun t ↦ hw.intervalIntegrable a t) hm (ae_of_all _ hwm)
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective φ hφmono (hφcont.surjective htop hbot)
  have hφψ : ∀ s, φ (e.symm s) = s := e.apply_symm_apply
  have hψd : ∀ s, HasDerivAt e.symm (w (e.symm s))⁻¹ s := fun s ↦
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hφ (e.symm s))
      (hwpos _).ne' (Eventually.of_forall hφψ)
  have hderiv : deriv e.symm = fun s ↦ (w (e.symm s))⁻¹ := funext fun s ↦ (hψd s).deriv
  refine ⟨e.symm, ?_, ?_, fun t ↦ e.symm_apply_apply t, hφψ, hψd⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun s ↦ (hψd s).differentiableAt, ?_⟩
    rw [hderiv]
    exact (hw.comp e.symm.continuous).inv₀ fun s ↦ (hwpos _).ne'
  · -- The derivative `(w (ψ s))⁻¹` lies in `(0, m⁻¹]`.
    refine lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hψd s).differentiableAt) fun s ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (inv_nonneg.2 hm.le), hderiv,
      Real.norm_of_nonneg (inv_nonneg.2 (hwpos _).le)]
    exact inv_anti₀ hm (hwm _)

/-- Accumulated speed `t ↦ ∫ r in a..t, v r`, for a speed `v` continuous and positive on `[a, b]`,
has an inverse `ψ` on `[0, ∫ r in a..b, v r]` which is the restriction of a strictly increasing
`C¹` function on `ℝ`, maps into `[a, b]`, and has derivative the reciprocal speed. -/
theorem exists_contDiff_inverse_intervalIntegral {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContinuousOn v (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < v t) :
    ∃ ψ : ℝ → ℝ, StrictMono ψ ∧ ContDiff ℝ 1 ψ ∧
      (∀ t ∈ Icc a b, ψ (∫ r in a..t, v r) = t) ∧
      ∀ s ∈ Icc (0 : ℝ) (∫ r in a..b, v r),
        ψ s ∈ Icc a b ∧ (∫ r in a..ψ s, v r) = s ∧ HasDerivAt ψ (v (ψ s))⁻¹ s := by
  -- Extend the speed by constants outside `[a, b]`. Its primitive is then inverted by a
  -- `C¹` order isomorphism of `ℝ`.
  let c : ℝ → ℝ := fun t ↦ max a (min b t)
  have hcmem : ∀ t, c t ∈ Icc a b := fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Icc a b, c t = t := fun t ht ↦ by simp [c, ht.1, ht.2]
  let w : ℝ → ℝ := fun t ↦ v (c t)
  have hw : Continuous w :=
    hv.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcmem
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hv
  obtain ⟨e, hψC1, -, hψφ, hφψ, hψd⟩ := exists_orderIso_contDiff_inverse_intervalIntegral hw
    (hpos x₀ hx₀) (fun t ↦ hmin (hcmem t)) a
  -- On `[a, b]` the extended primitive is the accumulated speed itself.
  have hφeq : ∀ t ∈ Icc a b, (∫ r in a..t, w r) = ∫ r in a..t, v r := fun t ht ↦
    intervalIntegral.integral_congr fun r hr ↦
      congrArg v (hcid r (uIcc_subset_Icc (left_mem_Icc.2 hab) ht hr))
  refine ⟨e, e.strictMono, hψC1, fun t ht ↦ by rw [← hφeq t ht, hψφ], fun s hs ↦ ?_⟩
  have hψs : e s ∈ Icc a b := by
    have h := e.monotone.mapsTo_Icc hs
    rwa [← intervalIntegral.integral_same (f := w) (a := a), ← hφeq b (right_mem_Icc.2 hab),
      hψφ, hψφ] at h
  refine ⟨hψs, by rw [← hφeq _ hψs, hφψ], ?_⟩
  simpa only [w, hcid _ hψs] using hψd s

/-- For a function `v` positive and `C^n` on `[a, b]`, the accumulated integral
`A(t) = ∫ r in a..t, v r` maps `[a, b]` into `[0, A(b)]`, and it has an inverse `ψ` on
`[0, A(b)]` which maps into `[a, b]` and is `C^n` there. -/
theorem exists_contDiffOn_inverse_intervalIntegral {n : ℕ∞} {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContDiffOn ℝ n v (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < v t) :
    ∃ ψ : ℝ → ℝ, MapsTo (fun t ↦ ∫ r in a..t, v r) (Icc a b) (Icc 0 (∫ r in a..b, v r)) ∧
      MapsTo ψ (Icc 0 (∫ r in a..b, v r)) (Icc a b) ∧
      InvOn ψ (fun t ↦ ∫ r in a..t, v r) (Icc a b) (Icc 0 (∫ r in a..b, v r)) ∧
      ContDiffOn ℝ n ψ (Icc 0 (∫ r in a..b, v r)) := by
  obtain ⟨ψ, hmono, -, hψ, hψ'⟩ :=
    exists_contDiff_inverse_intervalIntegral hab hv.continuousOn hpos
  have ha : ψ 0 = a := by simpa using hψ a (left_mem_Icc.2 hab)
  refine ⟨ψ, fun t ht ↦ ⟨?_, ?_⟩, fun s hs ↦ (hψ' s hs).1, ⟨hψ, fun s hs ↦ (hψ' s hs).2.1⟩, ?_⟩
  · rw [← hmono.le_iff_le, ha, hψ t ht]
    exact ht.1
  · rw [← hmono.le_iff_le, hψ t ht, hψ b (right_mem_Icc.2 hab)]
    exact ht.2
  · exact (contDiffOn_succ_of_hasDerivWithinAt_comp (v := fun t ↦ (v t)⁻¹)
      (hv.inv fun t ht ↦ (hpos t ht).ne') (fun s hs ↦ (hψ' s hs).1)
      fun s hs ↦ (hψ' s hs).2.2.hasDerivWithinAt).of_le le_self_add

end TauCeti
