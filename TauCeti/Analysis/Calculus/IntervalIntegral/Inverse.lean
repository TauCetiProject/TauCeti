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
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.ODE.Regularity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Topology.Order.IntermediateValue

/-!
# Inverting the integral of a continuous function

For a positive continuous speed `v` on `[a, b]` with `a ≤ b`, the accumulated integral
`F t = ∫ r in a..t, v r` has an inverse on `[0, F b]`. This inverse extends to a strictly
increasing `C¹` function `ψ` on `ℝ` with derivative `1 / v (ψ s)` at each `s ∈ [0, F b]`.
This is the construction used in arc-length reparametrization.

More generally, let `F` be a primitive of a continuous real weight `w` on an interval `s`.
If `F` is injective there, its inverse has derivative `1 / w t` within the image at `F t`
whenever `t ∈ s` and `w t ≠ 0`. This includes endpoints and both orientations. For example,
the primitive of `t ↦ t²` based at zero is strictly increasing on `[-1, 1]` by almost-everywhere
positivity, and its inverse has within derivative one at the image of one.

If `w` is nowhere zero and `C^n` on `s`, the chosen right inverse `invFunOn F s` is `C^(n+1)`
on the image for any base point. It is a two-sided inverse when `F` is injective on `s`.
A base point outside `s` can make the integral undefined throughout `s`. In that case
`F` is identically zero there and the image has at most one point.

## Main results

* `TauCeti.exists_contDiff_inverse_intervalIntegral` gives the global `C¹` extension and
  reciprocal derivative formula for positive continuous speeds on closed intervals.
* `ContinuousOn.hasDerivWithinAt_invFunOn_primitive` gives the within derivative formula
  for an injective primitive of a continuous weight at points where the weight is nonzero.
* For a `C^n` weight on an interval, `ContDiffOn.contDiffOn_primitive` gives a `C^(n+1)`
  primitive. If the weight never vanishes, `ContDiffOn.contDiffOn_invFunOn_primitive`
  gives the same regularity for the chosen right inverse on the image.
* `TauCeti.exists_contDiffOn_inverse_intervalIntegral` gives a `C^(n+1)` two-sided inverse
  on `[0, F b]` for the accumulated integral of a positive `C^n` speed on `[a, b]` with `a ≤ b`.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Function Filter MeasureTheory Set
open scoped ContDiff Topology

section Inverse

variable {w : ℝ → ℝ} {s : Set ℝ} {a t : ℝ}

/-- For a continuous real weight on an interval, the inverse of an injective primitive has
within derivative equal to the reciprocal of the weight at the preimage. Only that value
of the weight needs to be nonzero. -/
theorem ContinuousOn.hasDerivWithinAt_invFunOn_primitive (hw : ContinuousOn w s)
    (hc : s.OrdConnected) (hi : InjOn (fun b ↦ ∫ r in a..b, w r) s) {y : ℝ}
    (hy : y ∈ (fun b ↦ ∫ r in a..b, w r) '' s)
    (hne : w (invFunOn (fun b ↦ ∫ r in a..b, w r) s y) ≠ 0) :
    HasDerivWithinAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      (w (invFunOn (fun b ↦ ∫ r in a..b, w r) s y))⁻¹ ((fun b ↦ ∫ r in a..b, w r) '' s) y := by
  refine hi.hasDerivWithinAt_invFunOn (hw.continuousOn_primitive_of_ordConnected hc a)
    hc hy ?_ hne
  rcases hw.eqOn_zero_or_hasDerivWithinAt_primitive hc a with hz | hd
  · exact HasFDerivWithinAt.of_subsingleton fun _ hx _ hy ↦ hi hx hy ((hz hx).trans (hz hy).symm)
  · exact hd _ (invFunOn_mem hy)

/-- At the image of an interior point, the inverse of an injective primitive has derivative
the reciprocal of the weight, provided the weight is nonzero there. Continuity of the weight
on a neighbourhood inside the set suffices. -/
theorem ContinuousOn.hasDerivAt_invFunOn_primitive {u : Set ℝ} (hw : ContinuousOn w u)
    (hi : InjOn (fun b ↦ ∫ r in a..b, w r) s) (hus : u ⊆ s) (ht : u ∈ 𝓝 t) (hne : w t ≠ 0) :
    HasDerivAt (invFunOn (fun b ↦ ∫ r in a..b, w r) s) (w t)⁻¹ (∫ r in a..t, w r) := by
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ht
  have hc := hw.mono hsub
  have hs := hsub.trans hus
  have hinj := hi.mono hs
  have hx : t ∈ Ioo l r := ⟨hl, hr⟩
  have him := hinj.image_mem_nhds (hc.continuousOn_primitive_of_ordConnected ordConnected_Ioo a)
    (Ioo_mem_nhds hl hr)
  have he := hinj.leftInvOn_invFunOn hx
  have hd := hc.hasDerivWithinAt_invFunOn_primitive ordConnected_Ioo hinj (mem_image_of_mem _ hx)
    (by rwa [he])
  rw [he] at hd
  have h := hinj.bijOn_image.surjOn
  exact (hd.hasDerivAt him).congr_of_eventuallyEq
    ((Set.eqOn_of_leftInvOn_of_rightInvOn (hi.leftInvOn_invFunOn.mono hs)
      h.rightInvOn_invFunOn h.mapsTo_invFunOn).eventuallyEq_of_mem him)

/-- For a nowhere vanishing `C^n` weight on an interval `s`, let `F` be its primitive based
at any `a`. The chosen right inverse `invFunOn F s` is `C^(n+1)` on `F '' s`. It is a two-sided
inverse if `F` is injective on `s`, but an arbitrary base point can give a constant primitive. -/
theorem ContDiffOn.contDiffOn_invFunOn_primitive {n : ℕ∞} (hw : ContDiffOn ℝ n w s)
    (hc : s.OrdConnected) (a : ℝ) (hne : ∀ t ∈ s, w t ≠ 0) :
    ContDiffOn ℝ (n + 1) (invFunOn (fun b ↦ ∫ r in a..b, w r) s)
      ((fun b ↦ ∫ r in a..b, w r) '' s) := by
  let f := fun b ↦ ∫ r in a..b, w r
  rcases hw.continuousOn.eqOn_zero_or_hasDerivWithinAt_primitive hc a with hz | hd
  · refine (contDiffOn_const (c := invFunOn f s 0)).congr ?_
    rintro _ ⟨t, ht, rfl⟩
    exact congrArg (invFunOn f s) (hz ht)
  have hf : ContinuousOn f s := hw.continuousOn.continuousOn_primitive_of_ordConnected hc a
  have hi : InjOn f s := hc.convex.injOn_of_hasDerivWithinAt_ne_zero hf
    (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hne t (interior_subset ht))
  exact TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (v := fun t ↦ (w t)⁻¹)
    (hw.inv hne) (surjOn_image _ _).mapsTo_invFunOn fun _ hy ↦
      hi.hasDerivWithinAt_invFunOn hf hc hy (hd _ (invFunOn_mem hy)) (hne _ (invFunOn_mem hy))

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

/-- For `a ≤ b` and `v` positive and `C^n` on `[a, b]`, the accumulated integral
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
    hm.injOn.bijOn_image.invOn_invFunOn,
    hv.contDiffOn_invFunOn_primitive ordConnected_Icc a fun t ht ↦ (hpos t ht).ne'⟩

end TauCeti
