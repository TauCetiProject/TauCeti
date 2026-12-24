/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Calculus.Deriv.LipschitzReparametrization
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Local
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Function.LusinN.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.Order.IntermediateValue

/-!
# Oriented changes of parameter

An *oriented change of parameter* `TauCeti.IsOrientedChangeOfParameter φ s t` from an interval `s`
onto a set `t` is a strictly increasing function `φ` with `φ '' s = t` that is locally absolutely
continuous on `s` and has a positive derivative at almost every point of `s`. The interval `s` can
be open, half-open or closed, bounded or not.

The image `t` is again an interval, and the inverse of `φ` is an oriented change of parameter from
`t` onto `s`: positivity of the derivative almost everywhere makes `φ⁻¹` send null sets to null
sets, so `φ⁻¹` is locally absolutely continuous by the Banach–Zarecki theorem. No regularity of the
inverse has to be assumed. Oriented changes of parameter also compose and restrict.

Increasing `C¹` functions with positive derivative and increasing locally bi-Lipschitz functions are
oriented changes of parameter. The converse fails: `x ↦ x ^ 3` is an oriented change of parameter
whose inverse is not Lipschitz near `0`.

## Main definitions

* `TauCeti.IsOrientedChangeOfParameter φ s t`.

## Main results

* `TauCeti.IsOrientedChangeOfParameter.comp`, `TauCeti.IsOrientedChangeOfParameter.mono` and
  `TauCeti.IsOrientedChangeOfParameter.of_leftInvOn`: composition, restriction and inverse.
* `TauCeti.IsOrientedChangeOfParameter.ae_comp_iff`: a property holds at almost every point of `t`
  iff it holds at `φ x` for almost every `x ∈ s`.
* `TauCeti.IsOrientedChangeOfParameter.setIntegral_deriv_smul_comp`: change of variables in
  integrals.
* `TauCeti.IsOrientedChangeOfParameter.of_contDiffOn` and
  `TauCeti.IsOrientedChangeOfParameter.of_locallyLipschitzOn`: the `C¹` and bi-Lipschitz cases,
  with `TauCeti.IsIncreasingBiLipschitzOn.isOrientedChangeOfParameter` for compact intervals.

## References

* J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Theorem 4.6.2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {φ ψ : ℝ → ℝ} {s t u : Set ℝ}

/-- `φ` is an *oriented change of parameter* from the interval `s` onto `t`: it is strictly
increasing and locally absolutely continuous on `s`, its derivative is positive at almost every
point of `s`, and its image is `t`. -/
structure IsOrientedChangeOfParameter (φ : ℝ → ℝ) (s t : Set ℝ) : Prop where
  /-- The parameter domain is an interval. -/
  ordConnected : s.OrdConnected
  /-- The function is strictly increasing. -/
  strictMonoOn : StrictMonoOn φ s
  /-- The function maps `s` onto `t`. -/
  image_eq : φ '' s = t
  /-- The function is locally absolutely continuous. -/
  locallyAbsolutelyContinuousOn : LocallyAbsolutelyContinuousOn φ s
  /-- The derivative is positive almost everywhere. -/
  ae_deriv_pos : ∀ᵐ x, x ∈ s → 0 < deriv φ x

namespace IsOrientedChangeOfParameter

/-- An increasing locally absolutely continuous function on an interval with positive derivative
almost everywhere is an oriented change of parameter onto its image: strict monotonicity is
automatic. -/
theorem of_monotoneOn (hs : s.OrdConnected) (hmono : MonotoneOn φ s)
    (hac : LocallyAbsolutelyContinuousOn φ s) (hpos : ∀ᵐ x, x ∈ s → 0 < deriv φ x) :
    IsOrientedChangeOfParameter φ s (φ '' s) := by
  refine ⟨hs, fun x hx y hy hxy ↦ (hmono hx hy hxy.le).lt_of_ne fun heq ↦ ?_, rfl, hac, hpos⟩
  -- If `φ x = φ y` then `φ` is constant on `[x, y]`, so its derivative vanishes on `(x, y)`.
  have hsub : Icc x y ⊆ s := hs.out hx hy
  have hconst : Ioo x y ⊆ {z | ¬(z ∈ s → 0 < deriv φ z)} := fun z hz h ↦ by
    refine (h (hsub (Ioo_subset_Icc_self hz))).ne' ?_
    have hev : φ =ᶠ[𝓝 z] fun _ ↦ φ x := by
      filter_upwards [Icc_mem_nhds hz.1 hz.2] with w hw
      exact le_antisymm ((hmono (hsub hw) hy hw.2).trans heq.ge) (hmono hx (hsub hw) hw.1)
    rw [hev.deriv_eq, deriv_const]
  have hnull : volume (Ioo x y) = 0 := measure_mono_null hconst hpos
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hnull
  linarith

/-- The identity is an oriented change of parameter. -/
protected theorem id (hs : s.OrdConnected) : IsOrientedChangeOfParameter id s s where
  ordConnected := hs
  strictMonoOn := strictMono_id.strictMonoOn s
  image_eq := image_id s
  locallyAbsolutelyContinuousOn :=
    LocallyLipschitz.id.locallyLipschitzOn.locallyAbsolutelyContinuousOn
  ae_deriv_pos := .of_forall fun x _ ↦ by rw [deriv_id]; exact one_pos

variable (h : IsOrientedChangeOfParameter φ s t)
include h

/-- An oriented change of parameter is a bijection between the parameter intervals. -/
theorem bijOn : BijOn φ s t :=
  h.image_eq ▸ h.strictMonoOn.injOn.bijOn_image

/-- An oriented change of parameter maps the domain into the target. -/
theorem mapsTo : MapsTo φ s t := h.bijOn.mapsTo

/-- An oriented change of parameter is continuous. -/
theorem continuousOn : ContinuousOn φ s :=
  h.locallyAbsolutelyContinuousOn.continuousOn h.ordConnected

/-- The image of an oriented change of parameter is an interval. -/
theorem ordConnected_right : t.OrdConnected := by
  rw [← h.image_eq]
  exact (h.ordConnected.isPreconnected.image φ h.continuousOn).ordConnected

/-- An oriented change of parameter is differentiable, with positive derivative, at almost every
parameter. -/
theorem ae_hasDerivAt : ∀ᵐ x, x ∈ s → HasDerivAt φ (deriv φ x) x ∧ 0 < deriv φ x := by
  filter_upwards [h.ae_deriv_pos] with x hx hxs
  exact ⟨(differentiableAt_of_deriv_ne_zero (hx hxs).ne').hasDerivAt, hx hxs⟩

/-- Oriented changes of parameter only depend on their values on the parameter interval. -/
theorem congr (heq : EqOn φ ψ s) : IsOrientedChangeOfParameter ψ s t where
  ordConnected := h.ordConnected
  strictMonoOn := h.strictMonoOn.congr heq
  image_eq := heq.image_eq ▸ h.image_eq
  locallyAbsolutelyContinuousOn := h.locallyAbsolutelyContinuousOn.congr heq
  ae_deriv_pos := by
    filter_upwards [h.ae_deriv_pos, h.ordConnected.convex.ae_mem_interior] with x hx hxi hxs
    have hev : φ =ᶠ[𝓝 x] ψ := heq.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hxi hxs))
    exact hev.deriv_eq ▸ hx hxs

/-- **Restriction** of an oriented change of parameter to a subinterval. -/
theorem mono (hu : u.OrdConnected) (hus : u ⊆ s) : IsOrientedChangeOfParameter φ u (φ '' u) where
  ordConnected := hu
  strictMonoOn := h.strictMonoOn.mono hus
  image_eq := rfl
  locallyAbsolutelyContinuousOn := h.locallyAbsolutelyContinuousOn.mono hus
  ae_deriv_pos := h.ae_deriv_pos.mono fun _ hx hxu ↦ hx (hus hxu)

/-- A property that holds at almost every point of the target holds at `φ x` for almost every
parameter `x`. -/
theorem ae_comp {p : ℝ → Prop} (hp : ∀ᵐ y, y ∈ t → p y) : ∀ᵐ x, x ∈ s → p (φ x) := by
  refine ae_of_mem_of_ae_of_mem_inter_Ioo fun a b ha hb hab ↦ ?_
  have hsub : uIcc a b ⊆ s := h.ordConnected.uIcc_subset ha hb
  have hsub' : Icc a b ⊆ s := uIcc_of_le hab.le ▸ hsub
  have hnull : volume.restrict (Icc (φ a) (φ b)) {y | ¬(y ∈ t → p y)} = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (ae_iff.1 hp).le)
  have hac := h.locallyAbsolutelyContinuousOn.on_uIcc hsub
  filter_upwards [hac.ae_notMem_of_deriv_ne_zero_of_monotoneOn
    (h.strictMonoOn.monotoneOn.mono hsub') hnull, h.ae_deriv_pos] with x hx hpos hxs
  have hN := hx (Ioo_subset_Icc_self hxs.2) (hpos hxs.1).ne'
  exact not_not.1 hN (h.mapsTo hxs.1)

/-- The image under an oriented change of parameter of a null set is a null set. -/
theorem volume_image_eq_zero {N : Set ℝ} (hNs : N ⊆ s) (hN : volume N = 0) :
    volume (φ '' N) = 0 := by
  -- Cover `s` up to a finite set by countably many compact intervals.
  have key : ∀ᵐ y, y ∈ t → y ∉ φ '' N := by
    refine ae_of_mem_of_ae_of_mem_inter_Ioo fun c d hc hd _ ↦ ?_
    obtain ⟨a, ha, rfl⟩ := h.image_eq ▸ hc
    obtain ⟨b, hb, rfl⟩ := h.image_eq ▸ hd
    have hsub : uIcc a b ⊆ s := h.ordConnected.uIcc_subset ha hb
    have h0 := hasLusinN_def.1 (h.locallyAbsolutelyContinuousOn.on_uIcc hsub).hasLusinN
      (N ∩ uIcc a b) inter_subset_right (measure_mono_null inter_subset_left hN)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with y hy hyt
    rintro ⟨x, hxN, rfl⟩
    refine hy ⟨x, ⟨hxN, Icc_subset_uIcc ⟨?_, ?_⟩⟩, rfl⟩
    · exact ((h.strictMonoOn.lt_iff_lt ha (hNs hxN)).1 hyt.2.1).le
    · exact ((h.strictMonoOn.lt_iff_lt (hNs hxN) hb).1 hyt.2.2).le
  refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 key)
  exact fun hcon ↦ hcon (h.mapsTo.image_subset (image_mono hNs hy)) hy

/-- **Null sets.** A property holds at almost every point of the target iff it holds at `φ x` for
almost every parameter `x`. -/
theorem ae_comp_iff {p : ℝ → Prop} :
    (∀ᵐ x, x ∈ s → p (φ x)) ↔ ∀ᵐ y, y ∈ t → p y := by
  refine ⟨fun hp ↦ ?_, h.ae_comp⟩
  have h0 := h.volume_image_eq_zero (N := {x | ¬(x ∈ s → p (φ x))})
    (fun x hx ↦ (Classical.not_imp.1 hx).1) hp
  refine measure_mono_null (fun y hy ↦ ?_) h0
  obtain ⟨hyt, hpy⟩ := Classical.not_imp.1 hy
  obtain ⟨x, hx, rfl⟩ := h.image_eq ▸ hyt
  exact ⟨x, Classical.not_imp.2 ⟨hx, hpy⟩, rfl⟩

/-- The points of the domain where an oriented change of parameter is differentiable form a
measurable set, almost all of the domain, and its image is almost all of the target. -/
private theorem ae_eq_inter_differentiableAt :
    MeasurableSet (s ∩ {x | DifferentiableAt ℝ φ x}) ∧
      (s ∩ {x | DifferentiableAt ℝ φ x} : Set ℝ) =ᵐ[volume] s ∧
      (φ '' (s ∩ {x | DifferentiableAt ℝ φ x}) : Set ℝ) =ᵐ[volume] t := by
  refine ⟨h.ordConnected.measurableSet.inter (measurableSet_of_differentiableAt ℝ φ), ?_, ?_⟩
  · filter_upwards [h.ae_hasDerivAt] with x hx
    exact ⟨fun hxs ↦ hxs.1, fun hxs ↦ ⟨hxs, (hx hxs).1.differentiableAt⟩⟩
  · have hφ : ∀ᵐ x, x ∈ s → φ x ∈ φ '' (s ∩ {x | DifferentiableAt ℝ φ x}) := by
      filter_upwards [h.ae_hasDerivAt] with x hx hxs
      exact mem_image_of_mem φ ⟨hxs, (hx hxs).1.differentiableAt⟩
    filter_upwards [(h.ae_comp_iff (p := (· ∈ φ '' (s ∩ {x | DifferentiableAt ℝ φ x})))).1 hφ]
      with y hy
    exact ⟨fun hy' ↦ h.image_eq ▸ image_mono inter_subset_left hy', hy⟩

/-- **Change of variables**: a function `f` is integrable on the target of an oriented change of
parameter `φ` iff `φ' • (f ∘ φ)` is integrable on the domain. -/
theorem integrableOn_deriv_smul_comp_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) :
    IntegrableOn (fun x ↦ deriv φ x • f (φ x)) s ↔ IntegrableOn f t := by
  obtain ⟨hm, hs, ht⟩ := h.ae_eq_inter_differentiableAt
  rw [← integrableOn_congr_set_ae hs, ← integrableOn_congr_set_ae ht]
  exact (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hm
    (fun _ hx ↦ hx.2.hasDerivAt.hasDerivWithinAt)
    (h.strictMonoOn.monotoneOn.mono inter_subset_left) f).symm

/-- **Change of variables** for an oriented change of parameter `φ`: the integral of
`φ' • (f ∘ φ)` over the domain is the integral of `f` over the target. The function `f` is
arbitrary; if it is not integrable, both sides are `0`. -/
theorem setIntegral_deriv_smul_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) : ∫ x in s, deriv φ x • f (φ x) = ∫ y in t, f y := by
  obtain ⟨hm, hs, ht⟩ := h.ae_eq_inter_differentiableAt
  rw [← setIntegral_congr_set hs, ← setIntegral_congr_set ht]
  exact (integral_image_eq_integral_deriv_smul_of_monotoneOn hm
    (fun _ hx ↦ hx.2.hasDerivAt.hasDerivWithinAt)
    (h.strictMonoOn.monotoneOn.mono inter_subset_left) f).symm

omit h in
/-- **Composition** of oriented changes of parameter. -/
theorem comp (hψ : IsOrientedChangeOfParameter ψ t u) (hφ : IsOrientedChangeOfParameter φ s t) :
    IsOrientedChangeOfParameter (ψ ∘ φ) s u where
  ordConnected := hφ.ordConnected
  strictMonoOn := hψ.strictMonoOn.comp hφ.strictMonoOn hφ.mapsTo
  image_eq := by rw [image_comp, hφ.image_eq, hψ.image_eq]
  locallyAbsolutelyContinuousOn := hψ.locallyAbsolutelyContinuousOn.comp_monotoneOn
    hφ.locallyAbsolutelyContinuousOn hφ.strictMonoOn.monotoneOn hφ.mapsTo
  ae_deriv_pos := by
    filter_upwards [hφ.ae_hasDerivAt, hφ.ae_comp hψ.ae_hasDerivAt] with x hx hx' hxs
    rw [((hx' hxs).1.comp x (hx hxs).1).deriv]
    exact mul_pos (hx' hxs).2 (hx hxs).2

/-- The inverse of an oriented change of parameter maps the target onto the domain. -/
private theorem image_of_leftInvOn (hψ : LeftInvOn ψ φ s) : ψ '' t = s := by
  rw [← h.image_eq, hψ.image_image]

/-- The inverse of an oriented change of parameter is strictly increasing. -/
private theorem strictMonoOn_of_leftInvOn (hψ : LeftInvOn ψ φ s) : StrictMonoOn ψ t := by
  rw [← h.image_eq]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [hψ hx, hψ hy]
  exact (h.strictMonoOn.lt_iff_lt hx hy).1 hxy

/-- The inverse of an oriented change of parameter is locally absolutely continuous, by the
Banach–Zarecki theorem. -/
private theorem locallyAbsolutelyContinuousOn_of_leftInvOn (hψ : LeftInvOn ψ φ s) :
    LocallyAbsolutelyContinuousOn ψ t := by
  refine locallyAbsolutelyContinuousOn_iff.2 fun c d hcd ↦ ?_
  wlog hle : c ≤ d generalizing c d
  · exact (this d c (uIcc_comm c d ▸ hcd) (le_of_not_ge hle)).symm
  have hmono := (h.strictMonoOn_of_leftInvOn hψ).monotoneOn.mono hcd
  refine absolutelyContinuousOnInterval_iff_hasLusinN.2 ⟨?_, ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := h.image_eq ▸ hcd left_mem_uIcc
    obtain ⟨b, hb, rfl⟩ := h.image_eq ▸ hcd right_mem_uIcc
    have hab : Icc a b ⊆ s := h.ordConnected.out ha hb
    rw [uIcc_of_le hle]
    refine ((h.strictMonoOn.mono hab).continuousOn_invFunOn_Icc
      (h.continuousOn.mono hab)).congr fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc ((h.strictMonoOn.le_iff_le ha hb).1 hle)
      (h.continuousOn.mono hab) hy
    rw [hψ (hab hx), (h.strictMonoOn.mono hab).injOn.leftInvOn_invFunOn hx]
  · rw [uIcc_of_le hle] at hmono ⊢
    exact hmono.boundedVariationOn fun x hx ↦ abs_le_max_abs_abs
      (hmono (left_mem_Icc.2 hle) hx hx.1) (hmono hx (right_mem_Icc.2 hle) hx.2)
  · refine hasLusinN_def.2 fun N hN h0 ↦ ?_
    have hN' : ∀ᵐ y, y ∈ t → y ∉ N :=
      (measure_eq_zero_iff_ae_notMem.1 h0).mono fun _ hy _ ↦ hy
    refine measure_mono_null ?_ (ae_iff.1 (h.ae_comp hN'))
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.image_eq ▸ hcd (hN hy)
    rw [hψ hx]
    exact fun hcon ↦ hcon hx hy

/-- **The inverse** of an oriented change of parameter is an oriented change of parameter. The
regularity of the inverse is a consequence, not a hypothesis. -/
theorem of_leftInvOn (hψ : LeftInvOn ψ φ s) : IsOrientedChangeOfParameter ψ t s where
  ordConnected := h.ordConnected_right
  strictMonoOn := h.strictMonoOn_of_leftInvOn hψ
  image_eq := h.image_of_leftInvOn hψ
  locallyAbsolutelyContinuousOn := h.locallyAbsolutelyContinuousOn_of_leftInvOn hψ
  ae_deriv_pos := by
    have hder : ∀ᵐ y, y ∈ t → HasDerivAt φ (deriv φ (ψ y)) (ψ y) ∧ 0 < deriv φ (ψ y) := by
      refine h.ae_comp_iff.1 ?_
      filter_upwards [h.ae_hasDerivAt] with x hx hxs
      rw [hψ hxs]
      exact hx hxs
    filter_upwards [hder, h.ordConnected_right.convex.ae_mem_interior] with y hy hyi hyt
    have hnhds : t ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (hyi hyt)
    have hcont : ContinuousAt ψ y := ((h.locallyAbsolutelyContinuousOn_of_leftInvOn hψ).continuousOn
      h.ordConnected_right).continuousAt hnhds
    have hinv : ∀ᶠ z in 𝓝 y, φ (ψ z) = z := by
      filter_upwards [hnhds] with z hz
      obtain ⟨x, hx, rfl⟩ := h.image_eq ▸ hz
      rw [hψ hx]
    rw [((hy hyt).1.of_local_left_inverse hcont (hy hyt).2.ne' hinv).deriv]
    exact inv_pos.2 (hy hyt).2

/-- Every oriented change of parameter has an inverse. -/
theorem exists_inverse :
    ∃ ψ, IsOrientedChangeOfParameter ψ t s ∧ LeftInvOn ψ φ s ∧ RightInvOn ψ φ t := by
  have hψ := h.strictMonoOn.injOn.leftInvOn_invFunOn
  refine ⟨_, h.of_leftInvOn hψ, hψ, ?_⟩
  rw [← h.image_eq]
  exact hψ.rightInvOn_image

omit h

/-- An increasing `C¹` function with positive derivative on an interval is an oriented change of
parameter onto its image. -/
theorem of_contDiffOn (hs : s.OrdConnected) (hφ : ContDiffOn ℝ 1 φ s)
    (hpos : ∀ x ∈ interior s, 0 < deriv φ x) : IsOrientedChangeOfParameter φ s (φ '' s) := by
  refine ⟨hs, strictMonoOn_of_deriv_pos hs.convex hφ.continuousOn hpos, rfl,
    locallyAbsolutelyContinuousOn_iff.2 fun a b hab ↦ ?_, ?_⟩
  · exact (hφ.mono hab).absolutelyContinuousOnInterval
  · exact hs.convex.ae_mem_interior.mono fun x hx hxs ↦ hpos x (hx hxs)

/-- An increasing locally Lipschitz function on an interval with a locally Lipschitz inverse is an
oriented change of parameter. -/
theorem of_locallyLipschitzOn (hs : s.OrdConnected) (hmono : StrictMonoOn φ s)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn (φ '' s) ψ) (hinv : LeftInvOn ψ φ s) :
    IsOrientedChangeOfParameter φ s (φ '' s) := by
  refine ⟨hs, hmono, rfl, hφ.locallyAbsolutelyContinuousOn, ?_⟩
  filter_upwards [hφ.ae_differentiableWithinAt_of_mem, hs.convex.ae_mem_interior] with x hx hxi hxs
  have hnhds : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 (hxi hxs)
  have hnn : 0 ≤ deriv φ x := by
    rw [← derivWithin_of_mem_nhds hnhds]
    exact hmono.monotoneOn.derivWithin_nonneg
  exact hnn.lt_of_ne' (deriv_ne_zero_of_leftInvOn hnhds hψ (mapsTo_image φ s) hinv
    ((hx hxs).differentiableAt hnhds))

end IsOrientedChangeOfParameter

/-- An increasing bi-Lipschitz change of parameter on `[c, d]` is an oriented change of parameter
from `[c, d]` onto `[φ c, φ d]`. -/
theorem IsIncreasingBiLipschitzOn.isOrientedChangeOfParameter {c d : ℝ}
    (h : IsIncreasingBiLipschitzOn φ c d) :
    IsOrientedChangeOfParameter φ (Icc c d) (Icc (φ c) (φ d)) where
  ordConnected := ordConnected_Icc
  strictMonoOn := h.strictMonoOn
  image_eq := h.bijOn.image_eq
  locallyAbsolutelyContinuousOn := h.exists_lipschitzOnWith.elim fun _ hK ↦
    hK.locallyLipschitzOn.locallyAbsolutelyContinuousOn
  ae_deriv_pos := (ae_restrict_iff' measurableSet_Icc).1 (h.ae_hasDerivAt.mono fun _ ht ↦ ht.2)

end TauCeti
