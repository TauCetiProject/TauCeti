/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.ODE.Regularity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Maps.IsInducing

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
* `ContinuousOn.hasDerivWithinAt_invFunOn_primitive`: the inverse derivative formula within
  the image interval, including its endpoints.
* `ContDiffOn.contDiffOn_invFunOn_primitive`: smoothness of the inverse
  on the image of an interval.
* `ContDiffOn.contDiffOn_primitive` and
  `TauCeti.exists_contDiffOn_inverse_intervalIntegral`: smoothness of the primitive and of its
  inverse on closed intervals.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Filter MeasureTheory Set
open scoped ContDiff Topology

section Inverse

variable {w : ℝ → ℝ} {s : Set ℝ} {a t : ℝ}

/-- At the image of an interior point, the inverse primitive has derivative the reciprocal
of the positive weight. -/
theorem ContinuousOn.hasDerivAt_invFunOn_primitive (hw : ContinuousOn w s) (hc : s.OrdConnected)
    (ha : a ∈ s) (ht : s ∈ 𝓝 t) (hpos : ∀ t ∈ interior s, 0 < w t) :
    HasDerivAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s) (w t)⁻¹ (∫ r in a..t, w r) :=
  (hw.strictMonoOn_primitive hc ha hpos).hasDerivAt_invFunOn
    (hw.continuousOn_primitive_of_ordConnected hc a) ht
    (hw.hasDerivAt_primitive ht (hc.uIcc_subset ha (mem_of_mem_nhds ht)))
    (hpos t (mem_interior_iff_mem_nhds.mpr ht)).ne'

/-- At an image point the inverse primitive has within derivative equal to the reciprocal
of the weight at its preimage. The weight must be positive in the interior and nonzero at
that preimage, but may vanish at the opposite endpoint. -/
theorem ContinuousOn.hasDerivWithinAt_invFunOn_primitive (hw : ContinuousOn w s)
    (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ interior s, 0 < w t) {y : ℝ}
    (hy : y ∈ (fun b ↦ ∫ r in a..b, w r) '' s)
    (hne : w (invFunOn (fun b ↦ ∫ r in a..b, w r) s y) ≠ 0) :
    HasDerivWithinAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      (w (invFunOn (fun b ↦ ∫ r in a..b, w r) s y))⁻¹ ((fun b ↦ ∫ r in a..b, w r) '' s) y := by
  let f := fun b ↦ ∫ r in a..b, w r
  have hm : StrictMonoOn f s := hw.strictMonoOn_primitive hc ha hpos
  have hmaps : MapsTo (invFunOn f s) (f '' s) s := (surjOn_image f s).mapsTo_invFunOn
  have hcont : ContinuousOn (invFunOn f s) (f '' s) :=
    (hm.domRestrict.isEmbedding_of_ordConnected (by
      rw [Set.range_domRestrict]
      exact hw.ordConnected_image_primitive hc a)).isInducing.continuousOn_invFunOn
  -- Over ℝ the forward and inverse maps of this equivalence are definitionally the
  -- linear maps in HasDerivWithinAt for the weight and its reciprocal, respectively.
  let L := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne)
  have hd : HasFDerivWithinAt f (L : ℝ →L[ℝ] ℝ) s (invFunOn f s y) :=
    hw.hasDerivWithinAt_integral ha (hmaps hy)
  exact HasFDerivWithinAt.of_local_left_inverse (f' := L)
    ((hcont y hy).tendsto_nhdsWithin hmaps) hd hy
    (eventually_mem_nhdsWithin.mono fun _ hz ↦ invFunOn_eq hz)

/-- The inverse primitive of a positive `C^n` weight is `C^(n+1)` on the image of the interval. -/
theorem ContDiffOn.contDiffOn_invFunOn_primitive {n : ℕ∞} (hw : ContDiffOn ℝ n w s)
    (hc : s.OrdConnected) (ha : a ∈ s) (hpos : ∀ t ∈ s, 0 < w t) :
    ContDiffOn ℝ (n + 1) (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      ((fun b ↦ ∫ r in a..b, w r) '' s) :=
  TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (v := fun t ↦ (w t)⁻¹)
    (hw.inv fun t ht ↦ (hpos t ht).ne') (surjOn_image _ _).mapsTo_invFunOn
    fun _ hy ↦ hw.continuousOn.hasDerivWithinAt_invFunOn_primitive hc ha
      (fun t ht ↦ hpos t (interior_subset ht)) hy (hpos _ (invFunOn_mem hy)).ne'

end Inverse

namespace TauCeti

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
  let f := fun t ↦ ∫ r in a..t, v r
  have ha := left_mem_Icc.mpr hab
  have hm : StrictMonoOn f (Icc a b) :=
    hv.continuousOn.strictMonoOn_primitive ordConnected_Icc ha fun t ht ↦
      hpos t (interior_subset ht)
  have hc : ContinuousOn f (Icc a b) :=
    hv.continuousOn.continuousOn_primitive_of_ordConnected ordConnected_Icc a
  have him : f '' Icc a b = Icc 0 (f b) := by
    rw [hc.image_Icc_of_monotoneOn hab hm.monotoneOn]
    simp [f]
  rw [← him]
  exact ⟨invFunOn f (Icc a b), mapsTo_image _ _, (surjOn_image _ _).mapsTo_invFunOn,
    hm.injOn.bijOn_image.invOn_invFunOn, hv.contDiffOn_invFunOn_primitive ordConnected_Icc ha hpos⟩

end TauCeti
