/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.DifferentialEquation
import TauCeti.Analysis.Calculus.Deriv.Inverse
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

On any interval a positive continuous weight gives a strictly increasing primitive.
Its inverse has derivative given by the reciprocal weight at the images of interior points.
For a `C^n` weight, the primitive and its inverse gain one derivative up to the endpoints.
The regularity result for the primitive applies to normed-space-valued functions. In a
noncomplete space the interval integral is zero by convention.

## Main results

* `TauCeti.exists_contDiff_inverse_intervalIntegral`: an inverse for the accumulated integral,
  with both inverse identities and its derivative.
* `TauCeti.intervalIntegral.contDiffOn_invFunOn_primitive`: smoothness of the inverse
  on the image of an interval.
* `TauCeti.intervalIntegral.contDiffOn_primitive` and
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

variable {s : Set ℝ} {a t : ℝ}

/-- The primitive of a `C^n` function is `C^(n+1)` on the same interval, including any
endpoints. The base point may be anywhere in the interval. -/
theorem contDiffOn_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {n : ℕ∞} (hw : ContDiffOn ℝ n w s) (hc : s.OrdConnected) (ha : a ∈ s) :
    ContDiffOn ℝ (n + 1) (fun b ↦ ∫ r in a..b, w r) s := by
  by_cases hE : CompleteSpace E
  · -- The derivative of the primitive at the moving endpoint is the integrand there.
    apply contDiffOn_succ_of_hasFDerivWithinAt_comp
      (V := fun p : ℝ × E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (w p.1)) (S := s ×ˢ univ)
    · exact contDiffOn_const.smulRight (hw.comp contDiffOn_fst fun _ hp ↦ hp.1)
    · exact fun _ ht ↦ ⟨ht, mem_univ _⟩
    exact fun _ ht ↦ (hasDerivWithinAt_integral (hs := hc) hw.continuousOn ha ht).hasFDerivWithinAt
  simp only [_root_.intervalIntegral, integral_of_not_completeSpace hE, sub_zero]
  exact contDiffOn_const

/-- A continuous weight on an interval has a continuous primitive there. -/
theorem continuousOn_primitive_of_ordConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} (hw : ContinuousOn w s) (hc : s.OrdConnected) (ha : a ∈ s) :
    ContinuousOn (fun b ↦ ∫ r in a..b, w r) s :=
  (contDiffOn_primitive (contDiffOn_zero.mpr hw) hc ha).continuousOn

variable {w : ℝ → ℝ}

/-- The primitive is strictly increasing if the weight is positive in the interior. -/
theorem strictMonoOn_primitive (hw : ContinuousOn w s) (hc : s.OrdConnected)
    (ha : a ∈ s) (hpos : ∀ t ∈ interior s, 0 < w t) :
    StrictMonoOn (fun b ↦ ∫ r in a..b, w r) s := by
  refine strictMonoOn_of_deriv_pos hc.convex (continuousOn_primitive_of_ordConnected hw hc ha) ?_
  intro b hb
  rw [(hasDerivAt_primitive hw (mem_interior_iff_mem_nhds.mp hb)
    (hc.uIcc_subset ha (interior_subset hb))).deriv]
  exact hpos b hb

/-- The primitive of a continuous positive weight maps an open interval onto an open set. -/
theorem isOpen_image_primitive (hw : ContinuousOn w s) (hs : IsOpen s) (hc : s.OrdConnected)
    (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) : IsOpen ((fun b ↦ ∫ r in a..b, w r) '' s) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (strictMonoOn_primitive hw hc ha (by rwa [hs.interior_eq])).image_mem_nhds
    (continuousOn_primitive_of_ordConnected hw hc ha) (hs.mem_nhds hb)

/-- The image of an interval under the primitive of a continuous weight is an interval. -/
theorem ordConnected_image_primitive (hw : ContinuousOn w s) (hc : s.OrdConnected)
    (ha : a ∈ s) : ((fun b ↦ ∫ r in a..b, w r) '' s).OrdConnected :=
  (hc.isPreconnected.image _ (continuousOn_primitive_of_ordConnected hw hc ha)).ordConnected

/-- At the image of an interior point, the inverse primitive has derivative the reciprocal
of the positive weight. -/
theorem hasDerivAt_invFunOn_primitive (hw : ContinuousOn w s) (hc : s.OrdConnected)
    (ha : a ∈ s) (ht : s ∈ 𝓝 t) (hpos : ∀ t ∈ interior s, 0 < w t) :
    HasDerivAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s) (w t)⁻¹ (∫ r in a..t, w r) :=
  (strictMonoOn_primitive hw hc ha hpos).hasDerivAt_invFunOn
    (continuousOn_primitive_of_ordConnected hw hc ha) ht
    (hasDerivAt_primitive hw ht (hc.uIcc_subset ha (mem_of_mem_nhds ht)))
    (hpos t (mem_interior_iff_mem_nhds.mpr ht)).ne'

/-- The inverse primitive of a positive `C^n` weight is `C^(n+1)` on the image of the interval. -/
theorem contDiffOn_invFunOn_primitive {n : ℕ∞} (hw : ContDiffOn ℝ n w s)
    (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) :
    ContDiffOn ℝ (n + 1) (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      ((fun b ↦ ∫ r in a..b, w r) '' s) := by
  let f := fun b ↦ ∫ r in a..b, w r
  have hm : StrictMonoOn f s :=
    strictMonoOn_primitive hw.continuousOn hc ha fun t ht ↦ hpos t (interior_subset ht)
  have hmaps : MapsTo (invFunOn f s) (f '' s) s := fun _ hy ↦ invFunOn_mem hy
  -- The inverse is the inverse order isomorphism between the two intervals.
  have hcont : ContinuousOn (invFunOn f s) (f '' s) := by
    have : (f '' s).OrdConnected := ordConnected_image_primitive hw.continuousOn hc ha
    let e := hm.orderIso f s
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp e.symm.continuous).congr ?_
    intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [Function.comp_apply, OrderIso.symm_apply_apply]
    exact (hm.injOn.leftInvOn_invFunOn z.property).symm
  apply contDiffOn_succ_of_hasDerivWithinAt_comp (v := fun t ↦ (w t)⁻¹)
    (hw.inv fun t ht ↦ (hpos t ht).ne') hmaps
  intro y hy
  -- Over ℝ the forward and inverse maps of this equivalence are definitionally the
  -- linear maps in HasDerivWithinAt for the weight and its reciprocal, respectively.
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 _ (hpos _ (hmaps hy)).ne')
  have hd : HasFDerivWithinAt f (L : ℝ →L[ℝ] ℝ) s (invFunOn f s y) :=
    hasDerivWithinAt_integral hw.continuousOn ha (hmaps hy)
  exact HasFDerivWithinAt.of_local_left_inverse (f' := L)
    ((hcont y hy).tendsto_nhdsWithin hmaps) hd hy
    (eventually_mem_nhdsWithin.mono fun _ hz ↦ invFunOn_eq hz)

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
`[0, A(b)]` which maps into `[a, b]` and is `C^(n + 1)` there. -/
theorem exists_contDiffOn_inverse_intervalIntegral {n : ℕ∞} {v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hv : ContDiffOn ℝ n v (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < v t) :
    ∃ ψ : ℝ → ℝ, MapsTo (fun t ↦ ∫ r in a..t, v r) (Icc a b) (Icc 0 (∫ r in a..b, v r)) ∧
      MapsTo ψ (Icc 0 (∫ r in a..b, v r)) (Icc a b) ∧
      InvOn ψ (fun t ↦ ∫ r in a..t, v r) (Icc a b) (Icc 0 (∫ r in a..b, v r)) ∧
      ContDiffOn ℝ (n + 1) ψ (Icc 0 (∫ r in a..b, v r)) := by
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
      fun s hs ↦ (hψ' s hs).2.2.hasDerivWithinAt)

end TauCeti
