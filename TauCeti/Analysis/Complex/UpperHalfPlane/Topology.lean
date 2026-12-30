/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.Normed.Field.AtInfinity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Bornology.BoundedOperation
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Logic.Function.Update

/-!
# Topology of the upper half-plane

Every real point lies in the closure of the open upper half-plane, so limits taken along the
half-plane at a real point are well posed; along them `Im z → 0⁺` and `Re z` tends to the real
point.  The half-plane is also unbounded: the positive imaginary axis runs off to infinity
inside it, so the filter along which it approaches infinity is nontrivial and limits taken along
it are unique.

For a function conjugation-symmetric near infinity, decay along the upper half-plane implies
decay along the whole plane, provided it is continuous at sufficiently distant real points.

A continuous injection of the closed upper half-plane sends every real point to the frontier of
the image of the open half-plane.  The inversion `w ↦ -w⁻¹` preserves the closed upper
half-plane, and so transfers limits at infinity in it to limits at `0`.  More generally, for real
`c` the Möbius map `z ↦ c - z⁻¹` exchanges `0` with infinity and infinity with `c`: a function
continuous on the closed upper half-plane with a limit at infinity, precomposed with this map and
given that limit at `0`, stays continuous there, and now tends at infinity to its value at `c`. If
the function is injective away from its zeros, so is the new one, provided the value at `0` is not
a nonzero value of the old one. Likewise, for a function `f` continuous on the closed upper
half-plane and tending to infinity there, the map `w ↦ b / (f (-w⁻¹) - c)` extended by `0` at the
origin is continuous, and, for `b ≠ 0`, injective when `f` is, on a half-ball where
`f (-w⁻¹) ≠ c` at nonzero `w`.

A function on the upper half-plane, extended to `ℂ` by `ofComplex`, is periodic with a real
period exactly when the original function is invariant under the corresponding translation.

A closed rectangle `[a, b] × [c, d]` with `0 < c` lies in `ℍ` and is compact there.

The real-part map `re : ℍ → ℝ` is continuous and open, so taking closures commutes with taking
preimages under it. In particular the closure of the open half-plane `{z | a < z.re}` is the
closed half-plane `{z | a ≤ z.re}`, and likewise for `{z | z.re < a}`.

Since `w ↦ re w + exp (im w) i` is a continuous bijection from `ℂ` onto `ℍ`, the complement of a
countable subset of `ℍ` is path connected and dense, as it is in the plane. Removing countably
many points, such as the vertices of a tessellation, therefore keeps `ℍ` connected.

## Main declarations

* `TauCeti.add_mul_I_mem_upperHalfPlaneSet`: `x + y i ∈ ℂ₊` for `y > 0`.
* `TauCeti.reProdIm_univ_Ioi_zero`: `ℂ₊ = univ ×ℂ Ioi 0`.
* `Real.nhdsWithin_upperHalfPlaneSet_neBot`.
* `Real.tendsto_im_nhdsWithin_upperHalfPlaneSet`,
  `Real.tendsto_re_nhdsWithin_upperHalfPlaneSet`: the coordinates along the half-plane at a
  real point.
* `TauCeti.mem_closedBall_and_eq_of_tendsto` — transport a boundary limit through a map
  continuous on the closed unit disc.
* `TauCeti.tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet`: the positive
  imaginary axis approaches infinity inside the half-plane.
* `TauCeti.cobounded_inf_principal_upperHalfPlaneSet_neBot`.
* `TauCeti.tendsto_zero_cobounded_of_tendsto_upperHalfPlaneSet`.
* `TauCeti.tendsto_zero_cobounded_of_tendsto_mul_upperHalfPlaneSet`.
* `TauCeti.mem_frontier_image_upperHalfPlaneSet_of_im_eq_zero`.
* `TauCeti.notMem_image_upperHalfPlaneSet_of_im_eq_zero`.
* `TauCeti.im_neg_inv_nonneg`, `TauCeti.mapsTo_neg_inv_inter_ball_diff_singleton`: the map
  `w ↦ -w⁻¹` preserves the closed upper half-plane and sends punctured half-discs about `0` to the
  half-plane outside discs.
* `TauCeti.im_neg_inv`, `TauCeti.im_mul_im_neg_inv_le_one`: `Im(-1 / w) = Im w / |w|²`, so
  `Im w · Im(-1 / w) ≤ 1`.
* `TauCeti.div_sq_add_sq_le_im_neg_inv`, `TauCeti.im_neg_inv_le_inv_im`: for `|Re w| ≤ c` and
  `Im w ≥ 0`, `Im w / (c² + (Im w)²) ≤ Im(-1 / w) ≤ 1 / Im w`.
* `TauCeti.bijOn_const_sub_inv_upperHalfPlaneSet`.
* `TauCeti.tendsto_neg_inv_cobounded`, `TauCeti.tendsto_comp_neg_inv_nhdsWithin_zero`,
  `TauCeti.continuousOn_comp_neg_inv`.
* `TauCeti.continuousOn_update_comp_const_sub_inv`,
  `TauCeti.tendsto_update_comp_const_sub_inv_cobounded`,
  `TauCeti.insert_image_update_comp_const_sub_inv`,
  `TauCeti.injOn_update_comp_const_sub_inv`: moving infinity to a real point.
* `TauCeti.continuousOn_update_div_sub_neg_inv`, `TauCeti.injOn_update_div_sub_neg_inv`: the
  reciprocal `b / (f (-w⁻¹) - c)`, extended by `0` at the origin.
* `TauCeti.upperHalfPlaneOpens`: the upper half-plane as an open subset of `ℂ`.
* `TauCeti.homeomorphUpperHalfPlaneOpens`: `ℍ` is homeomorphic to this open subset.
* `TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff`.
* `TauCeti.UpperHalfPlane.closure_preimage_re`, `closure_setOfPred_lt_re`,
  `closure_setOfPred_re_lt`.
* `TauCeti.UpperHalfPlane.isCompact_setOf_re_mem_Icc_im_mem_Icc`: closed rectangles of positive
  height are compact.
* `Set.Countable.isPathConnected_compl_upperHalfPlane`,
  `Set.Countable.dense_compl_upperHalfPlane`: complements of countable sets.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft the periodicity criterion ports onto the current
  Mathlib pin.
-/

public section

open Bornology Complex Filter Metric Set Topology UpperHalfPlane

/-- A point `x + y i` with `y > 0` lies in the upper half-plane. -/
theorem TauCeti.add_mul_I_mem_upperHalfPlaneSet (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (x : ℂ) + y * Complex.I ∈ upperHalfPlaneSet := by
  simpa using hy

/-- The upper half-plane is the product `univ ×ℂ Ioi 0` of the real line and the positive
half-line. -/
theorem TauCeti.reProdIm_univ_Ioi_zero :
    (univ : Set ℝ) ×ℂ Ioi (0 : ℝ) = upperHalfPlaneSet := by
  ext; simp [upperHalfPlaneSet, mem_reProdIm]

/-- A closed ball whose radius is smaller than the height of its centre lies in the upper
half-plane. -/
theorem TauCeti.UpperHalfPlane.closedBall_subset_upperHalfPlaneSet {z : ℂ} {r : ℝ}
    (hr : r < z.im) : closedBall z r ⊆ upperHalfPlaneSet := by
  intro y hy
  have hdelta : |y.im - z.im| ≤ r :=
    (abs_im_le_norm (y - z)).trans (by simpa [dist_eq_norm] using hy)
  rw [upperHalfPlaneSet, mem_ofPred_eq]
  linarith [abs_le.mp hdelta |>.1]

/-- Restrict a continuous function on the upper half-plane to a horizontal line of positive
height. -/
theorem ContinuousOn.comp_ofReal_add_mul_I_upperHalfPlane {Y : Type*} [TopologicalSpace Y]
    {F : ℂ → Y} (hF : ContinuousOn F upperHalfPlaneSet) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ F (x + y * Complex.I)) :=
  hF.comp_continuous (continuous_ofReal.add continuous_const) fun x ↦
    TauCeti.add_mul_I_mem_upperHalfPlaneSet x hy

namespace Real

/-- Every real point is in the closure of the open upper half-plane, so limits along the
half-plane at a real point are well posed. An instance, so that `tendsto_nhds_unique` and its
relatives apply along the half-plane at a real point directly. -/
instance nhdsWithin_upperHalfPlaneSet_neBot (x : ℝ) :
    (𝓝[upperHalfPlaneSet] ((x : ℂ))).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by simp [upperHalfPlaneSet])

/-- Along the approach to a real point through the upper half-plane, `Im z → 0⁺`. -/
theorem tendsto_im_nhdsWithin_upperHalfPlaneSet (x : ℝ) :
    Tendsto Complex.im (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨(Complex.continuous_im.tendsto' _ 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hz => hz⟩

/-- Along the approach to a real point `x` through the upper half-plane, `Re z → x`. -/
theorem tendsto_re_nhdsWithin_upperHalfPlaneSet (x : ℝ) :
    Tendsto Complex.re (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 x) :=
  (Complex.continuous_re.tendsto' _ x (by simp)).mono_left nhdsWithin_le_nhds

end Real

namespace TauCeti

/-- Along the upper half-plane, a limit of `f = G ∘ h` at a real point `x` is `G (h x)`, when `h`
is continuous within the half-plane at `x` and maps the upper half-plane into the closed disc, on
which `G` is continuous. -/
theorem mem_closedBall_and_eq_of_tendsto {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {G f : ℂ → Y} {h : ℂ → ℂ} {x : ℝ} {w : Y}
    (hGc : ContinuousOn G (closedBall 0 1)) (hh : ContinuousWithinAt h upperHalfPlaneSet (x : ℂ))
    (hmaps : ∀ z ∈ upperHalfPlaneSet, h z ∈ closedBall (0 : ℂ) 1)
    (hf : ∀ z ∈ upperHalfPlaneSet, f z = G (h z))
    (hfw : Tendsto f (𝓝[upperHalfPlaneSet] (x : ℂ)) (𝓝 w)) :
    h x ∈ closedBall (0 : ℂ) 1 ∧ G (h x) = w := by
  have hev : ∀ᶠ z in 𝓝[upperHalfPlaneSet] (x : ℂ), h z ∈ closedBall (0 : ℂ) 1 :=
    eventually_nhdsWithin_of_forall hmaps
  have hmem : h x ∈ closedBall (0 : ℂ) 1 := isClosed_closedBall.mem_of_tendsto hh.tendsto hev
  refine ⟨hmem, tendsto_nhds_unique ?_ hfw⟩
  exact ((hGc _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto, hev⟩)).congr'
    (eventually_nhdsWithin_of_forall fun z hz => (hf z hz).symm)

/-- The positive imaginary axis runs off to infinity inside the open upper half-plane. -/
theorem tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * Complex.I) atTop (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) := by
  refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [norm_mul, norm_I, mul_one, norm_real] using tendsto_norm_atTop_atTop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simpa only [upperHalfPlaneSet, mem_ofPred_eq, mul_I_im, ofReal_re] using hy

/-- The upper half-plane is unbounded, so the filter along which it approaches infinity is
nontrivial and limits taken along it are unique. -/
instance cobounded_inf_principal_upperHalfPlaneSet_neBot :
    (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet).NeBot :=
  tendsto_ofReal_mul_I_cobounded_inf_principal_upperHalfPlaneSet.neBot

/-- For a function conjugation-symmetric near infinity and continuous within the upper half-plane
at all sufficiently distant real points, decay along the upper half-plane implies decay along the
whole plane. -/
theorem tendsto_zero_cobounded_of_tendsto_upperHalfPlaneSet {φ : ℂ → ℂ}
    (hcont : ∀ᶠ z in cobounded ℂ, z.im = 0 → ContinuousWithinAt φ upperHalfPlaneSet z)
    (hconj : ∀ᶠ z in cobounded ℂ, φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hlim : Tendsto φ (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 0)) :
    Tendsto φ (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hbound := eventually_inf_principal.mp (hlim (ε / 2) (half_pos hε))
  obtain ⟨R, _, hR⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_iff.mp
    (hcont.and hbound)
  have hupper : ∀ z : ℂ, R < ‖z‖ → 0 ≤ z.im → ‖φ z‖ ≤ ε / 2 := by
    intro z hz hzim
    have hzR : z ∈ (Metric.closedBall (0 : ℂ) R)ᶜ := by simpa using hz
    rcases hzim.eq_or_lt with hreal | hpos
    · have hzre : (z.re : ℂ) = z := by
        apply Complex.ext <;> simp [hreal.symm]
      have : (𝓝[upperHalfPlaneSet] z).NeBot := by
        rw [← hzre]
        exact Real.nhdsWithin_upperHalfPlaneSet_neBot _
      apply le_of_tendsto (x := 𝓝[upperHalfPlaneSet] z)
        (((hR hzR).1 hreal.symm).norm.tendsto)
      filter_upwards [nhdsWithin_le_nhds
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hzR), self_mem_nhdsWithin] with w hw hwim
      exact (by simpa using (hR hw).2 hwim : ‖φ w‖ < ε / 2).le
    · exact (by simpa using (hR hzR).2 hpos : ‖φ z‖ < ε / 2).le
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop R), hconj]
    with z hz hzconj
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rcases le_or_gt 0 z.im with hi | hi
  · exact hupper z hz hi
  · have h := hupper ((starRingEnd ℂ) z) (by simpa using hz) (by simpa using hi.le)
    simpa only [hzconj, norm_conj] using h

/-- A conjugation-symmetric continuation agreeing with `ψ` above the real axis tends to zero
at infinity if `z * ψ z` has a finite limit there within the upper half-plane. The continuation
`φ` must also be continuous within the upper half-plane at all sufficiently distant real points. -/
theorem tendsto_zero_cobounded_of_tendsto_mul_upperHalfPlaneSet
    {φ ψ : ℂ → ℂ} {c : ℂ}
    (h : Tendsto (fun z : ℂ => z * ψ z) (cobounded ℂ ⊓ 𝓟 upperHalfPlaneSet) (𝓝 c))
    (hφcont : ∀ᶠ z in cobounded ℂ, z.im = 0 → ContinuousWithinAt φ upperHalfPlaneSet z)
    (hφconj : ∀ᶠ z in cobounded ℂ, φ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (φ z))
    (hφ : EqOn φ ψ upperHalfPlaneSet) : Tendsto φ (cobounded ℂ) (𝓝 0) := by
  apply tendsto_zero_cobounded_of_tendsto_upperHalfPlaneSet hφcont hφconj
  apply (tendsto_zero_of_tendsto_mul_cobounded inf_le_left h).congr'
  rw [eventuallyEq_inf_principal_iff]
  exact Eventually.of_forall fun z hz => (hφ hz).symm

/-- A boundary point of the closed upper half-plane whose image avoids the open half-plane image
maps to the frontier when the map is continuous there within the open upper half-plane. -/
theorem mem_frontier_image_upperHalfPlaneSet_of_im_eq_zero {f : ℂ → ℂ}
    {z : ℂ} (hfc : ContinuousWithinAt f upperHalfPlaneSet z)
    (hz : z.im = 0) (hnot : f z ∉ f '' upperHalfPlaneSet) :
    f z ∈ frontier (f '' upperHalfPlaneSet) :=
  ⟨hfc.mem_closure_image (by simp [upperHalfPlaneSet, hz]), fun h => hnot (interior_subset h)⟩

/-- An injection on the closed upper half-plane cannot send a real point into the image of the
open upper half-plane. -/
theorem notMem_image_upperHalfPlaneSet_of_im_eq_zero {f : ℂ → ℂ}
    (hfi : InjOn f {z : ℂ | 0 ≤ z.im}) {z : ℂ} (hz : z.im = 0) :
    f z ∉ f '' upperHalfPlaneSet := by
  rintro ⟨y, hy, heq⟩
  have hypos : 0 < y.im := by simpa only [upperHalfPlaneSet, Set.mem_ofPred_eq] using hy
  have hyz : y = z := hfi hypos.le hz.symm.le heq
  simp [upperHalfPlaneSet, hyz, hz] at hy

/-- The imaginary part of `-w⁻¹` is `Im w / |w|²`. -/
theorem im_neg_inv (w : ℂ) : (-w⁻¹).im = w.im / normSq w := by
  simp [neg_div]

/-- The inversion `w ↦ -w⁻¹` sends `w` into the closed upper half-plane exactly when `w` lies in
it. -/
theorem im_neg_inv_nonneg {w : ℂ} : 0 ≤ (-w⁻¹).im ↔ 0 ≤ w.im := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [im_neg_inv, le_div_iff₀ (normSq_pos.mpr hw), zero_mul]

/-- The inversion `w ↦ -w⁻¹` preserves the open upper half-plane. -/
theorem im_neg_inv_pos {w : ℂ} : 0 < (-w⁻¹).im ↔ 0 < w.im := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [im_neg_inv, lt_div_iff₀ (normSq_pos.mpr hw), zero_mul]

/-- `Im w · Im(-1 / w) = (Im w)² / |w|² ≤ 1` for every complex `w`. -/
theorem im_mul_im_neg_inv_le_one (w : ℂ) : w.im * (-w⁻¹).im ≤ 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [im_neg_inv, ← mul_div_assoc, div_le_one (normSq_pos.2 hw), normSq_apply]
  nlinarith [mul_self_nonneg w.re]

/-- On the part `|Re w| ≤ c` of the closed upper half-plane, the imaginary part of `-w⁻¹` is at
least `Im w / (c² + (Im w)²)`. -/
theorem div_sq_add_sq_le_im_neg_inv {w : ℂ} {c : ℝ} (hre : |w.re| ≤ c) (him : 0 ≤ w.im) :
    w.im / (c ^ 2 + w.im ^ 2) ≤ (-w⁻¹).im := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [im_neg_inv]
  refine div_le_div_of_nonneg_left him (normSq_pos.2 hw) ?_
  rw [normSq_apply, ← sq, ← sq]
  exact add_le_add_left (sq_le_sq.2 (hre.trans (le_abs_self c))) _

/-- On the closed upper half-plane, the imaginary part of `-w⁻¹` is at most `(Im w)⁻¹`. -/
theorem im_neg_inv_le_inv_im {w : ℂ} (him : 0 ≤ w.im) : (-w⁻¹).im ≤ w.im⁻¹ := by
  rcases him.eq_or_lt with h | h
  · rw [im_neg_inv, ← h, zero_div, inv_zero]
  · rw [← one_div w.im, le_div_iff₀' h]
    exact im_mul_im_neg_inv_le_one w

/-- The map `w ↦ -w⁻¹` sends the punctured half-disc `{0 ≤ im w} ∩ B(0, R⁻¹) \ {0}` into the part
`{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper half-plane outside the disc of radius `R`. -/
theorem mapsTo_neg_inv_inter_ball_diff_singleton (R : ℝ) :
    MapsTo (fun w : ℂ ↦ -w⁻¹) ({z | 0 ≤ z.im} ∩ (ball 0 R⁻¹ \ {0}))
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) := fun w hw ↦
  ⟨im_neg_inv_nonneg.2 hw.1, by
    simpa [mem_compl_iff, mem_closedBall_zero_iff, norm_neg] using
      mapsTo_inv_ball_diff_singleton_compl_closedBall (𝕜 := ℂ) R hw.2⟩

/-- For real `c`, the Möbius map `z ↦ c - z⁻¹`, which sends `0` to infinity and infinity to `c`, is
a bijection of the open upper half-plane. -/
theorem bijOn_const_sub_inv_upperHalfPlaneSet (c : ℝ) :
    BijOn (fun z : ℂ => (c : ℂ) - z⁻¹) upperHalfPlaneSet upperHalfPlaneSet := by
  refine ⟨fun z (hz : 0 < z.im) => ?_, (sub_right_injective.comp inv_injective).injOn,
    fun w (hw : 0 < w.im) => ⟨-(w - c)⁻¹, im_neg_inv_pos.mpr (by simpa using hw), by simp⟩⟩
  simpa [upperHalfPlaneSet] using im_neg_inv_pos.mpr hz

/-- For real `c`, the Möbius map `z ↦ c - z⁻¹` sends `z` into the closed upper half-plane exactly
when `z` lies in it. -/
theorem im_const_sub_inv_nonneg (c : ℝ) {z : ℂ} : 0 ≤ ((c : ℂ) - z⁻¹).im ↔ 0 ≤ z.im := by
  rw [sub_im, ofReal_im, zero_sub, ← neg_im]
  exact im_neg_inv_nonneg

/-- For real `c`, the Möbius map `z ↦ c - z⁻¹` sends `z` to the real axis exactly when `z` lies on
it. -/
theorem im_const_sub_inv_eq_zero (c : ℝ) {z : ℂ} : ((c : ℂ) - z⁻¹).im = 0 ↔ z.im = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · simp [div_eq_zero_iff, (normSq_pos.mpr hz).ne']

/-- For real `c`, the Möbius map `z ↦ c - z⁻¹` carries the punctured closed upper half-plane near
`0` to the closed upper half-plane near infinity. -/
theorem tendsto_const_sub_inv_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun z : ℂ => (c : ℂ) - z⁻¹) (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) :=
  tendsto_inf.mpr ⟨(tendsto_const_sub_cobounded _).comp
      (tendsto_inv₀_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ hz => hz.2)),
    tendsto_principal.mpr (eventually_nhdsWithin_of_forall fun _ hz =>
      (im_const_sub_inv_nonneg c).mpr hz.1)⟩

/-- `z ↦ -z⁻¹` carries the closed upper half-plane near infinity to the punctured closed upper
half-plane near `0`. -/
theorem tendsto_neg_inv_cobounded :
    Tendsto (fun z : ℂ => -z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_inv₀_cobounded (α := ℂ)).neg.mono_left inf_le_left
  · filter_upwards [(eventually_ne_cobounded 0).filter_mono inf_le_left,
      mem_inf_of_right (mem_principal_self _)] with z hz0 hz
    exact ⟨im_neg_inv_nonneg.mpr hz, by simpa using hz0⟩

/-- `w ↦ -w⁻¹` carries the closed upper half-plane near `0` to the closed upper half-plane near
infinity, so a limit of `f` at infinity in the closed upper half-plane is a limit of `w ↦ f (-w⁻¹)`
at `0` in the punctured closed upper half-plane. -/
theorem tendsto_comp_neg_inv_nhdsWithin_zero {α : Type*} {l : Filter α} {f : ℂ → α}
    (hp : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) l) :
    Tendsto (fun w => f (-w⁻¹)) (𝓝[{w : ℂ | 0 ≤ w.im} \ {0}] 0) l := by
  simpa [Function.comp_def] using hp.comp (tendsto_const_sub_inv_nhdsWithin_zero 0)

/-- If `f` is continuous on the closed upper half-plane, then `w ↦ f (-w⁻¹)` is continuous on the
closed upper half-plane with `0` removed. -/
theorem continuousOn_comp_neg_inv {α : Type*} [TopologicalSpace α] {f : ℂ → α}
    (hfc : ContinuousOn f {z : ℂ | 0 ≤ z.im}) :
    ContinuousOn (fun w => f (-w⁻¹)) ({w : ℂ | 0 ≤ w.im} \ {0}) := fun _ hw =>
  (hfc _ (im_neg_inv_nonneg.mpr hw.1)).comp (f := fun w : ℂ => -w⁻¹)
    (continuousAt_inv₀ hw.2).neg.continuousWithinAt fun _ hy => im_neg_inv_nonneg.mpr hy.1

/-- For real `c`, the Möbius map `z ↦ c - z⁻¹` carries the closed upper half-plane near infinity
to the closed upper half-plane near `c`. -/
theorem tendsto_const_sub_inv_cobounded (c : ℝ) :
    Tendsto (fun z : ℂ => (c : ℂ) - z⁻¹) (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im})
      (𝓝[{z : ℂ | 0 ≤ z.im}] (c : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_inf_principal.mpr
    (Eventually.of_forall fun _ hz => (im_const_sub_inv_nonneg c).mpr hz)⟩
  simpa using (tendsto_const_nhds (x := (c : ℂ))).sub
    (tendsto_inv₀_cobounded.mono_left inf_le_left)

/-- **Moving infinity to a real point, continuously.** Let `g` be continuous on the closed upper
half-plane with limit `L` at infinity there. Precomposing `g` with `z ↦ c - z⁻¹`, which sends `0` to
infinity, and giving it the value `L` at `0` yields a function continuous on the closed upper
half-plane. -/
theorem continuousOn_update_comp_const_sub_inv {α : Type*} [TopologicalSpace α] {g : ℂ → α}
    {L : α} (hgc : ContinuousOn g {z : ℂ | 0 ≤ z.im})
    (hg : Tendsto g (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 L)) (c : ℝ) :
    ContinuousOn (Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L) {z : ℂ | 0 ≤ z.im} := by
  -- at `0`, continuity is the limit of `g` at infinity; away from `0`, the function is `g`
  -- composed with a continuous self-map of the half-plane
  refine continuousOn_update_iff.mpr
    ⟨?_, fun _ => hg.comp (tendsto_const_sub_inv_nhdsWithin_zero c)⟩
  exact hgc.comp (continuousOn_const.sub (continuousOn_inv₀.mono fun _ hz => hz.2))
    fun _ hz => (im_const_sub_inv_nonneg c).mpr hz.1

/-- **Moving infinity to a real point, at infinity.** If `g` is continuous at the real point `c`
within the closed upper half-plane, then `g` precomposed with `z ↦ c - z⁻¹`, whatever its value at
`0`, tends to `g c` at infinity in the closed upper half-plane. -/
theorem tendsto_update_comp_const_sub_inv_cobounded {α : Type*} [TopologicalSpace α] {g : ℂ → α}
    {c : ℝ} (hg : ContinuousWithinAt g {z : ℂ | 0 ≤ z.im} (c : ℂ)) (L : α) :
    Tendsto (Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L)
      (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (𝓝 (g c)) :=
  (hg.tendsto.comp (tendsto_const_sub_inv_cobounded c)).congr'
    ((eventually_ne_cobounded 0).filter_mono inf_le_left |>.mono fun _ hz =>
      (Function.update_of_ne hz _ _).symm)

/-- **Moving infinity to a real point, on images.** Let `S` contain `0` and be invariant under the
Möbius map `z ↦ c - z⁻¹`, as the closed upper half-plane and the real axis are. Precomposing `g`
with this map and giving it the value `L` at `0` exchanges, on the image of `S`, the value `g c` at
the image `c` of `0` for the value `L` at the preimage `0` of infinity. -/
theorem insert_image_update_comp_const_sub_inv {α : Type*} (g : ℂ → α) (L : α) {c : ℝ}
    {S : Set ℂ} (h0 : 0 ∈ S) (hS : ∀ z, (c : ℂ) - z⁻¹ ∈ S ↔ z ∈ S) :
    insert (g c) (Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L '' S) =
      insert L (g '' S) := by
  have hc : (c : ℂ) ∈ S := by simpa using (hS 0).mpr h0
  ext y
  simp only [mem_insert_iff, mem_image]
  constructor
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact Or.inr ⟨c, hc, rfl⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (Function.update_self _ _ _)
    · exact Or.inr ⟨_, (hS z).mpr hz, by rw [Function.update_of_ne hz0]⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact Or.inr ⟨0, h0, Function.update_self _ _ _⟩
    rcases eq_or_ne x c with rfl | hxc
    · exact Or.inl rfl
    -- the preimage of `x` is `(c - x)⁻¹`, a nonzero point of `S`
    have hφ : (c : ℂ) - ((c : ℂ) - x)⁻¹⁻¹ = x := by rw [inv_inv, sub_sub_cancel]
    refine Or.inr ⟨((c : ℂ) - x)⁻¹, (hS _).mp (by rw [hφ]; exact hx), ?_⟩
    rw [Function.update_of_ne (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hxc))), hφ]

/-- **Moving infinity to a real point, injectivity.** Let `g` be injective on the closed upper
half-plane away from its zeros. Precomposing `g` with the Möbius map `z ↦ c - z⁻¹` and giving it at
`0` a value `L` which is not a nonzero value of `g` there keeps it injective away from its zeros. -/
theorem injOn_update_comp_const_sub_inv {α : Type*} [Zero α] {g : ℂ → α}
    (hgi : InjOn g {z : ℂ | 0 ≤ z.im ∧ g z ≠ 0}) {L : α}
    (hL : L ∉ g '' {z : ℂ | 0 ≤ z.im ∧ g z ≠ 0}) (c : ℝ) :
    InjOn (Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L)
      {z : ℂ | 0 ≤ z.im ∧ Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L z ≠ 0} := by
  -- away from `0`, the new function is `g` at a point of the closed upper half-plane
  have hT {z : ℂ} (hz : 0 ≤ z.im) (hz0 : z ≠ 0)
      (hGz : Function.update (fun z : ℂ => g ((c : ℂ) - z⁻¹)) 0 L z ≠ 0) :
      (c : ℂ) - z⁻¹ ∈ {z : ℂ | 0 ≤ z.im ∧ g z ≠ 0} :=
    ⟨(im_const_sub_inv_nonneg c).mpr hz, by rwa [Function.update_of_ne hz0] at hGz⟩
  refine Set.injOn_update_of_injOn_diff (fun z hz z' hz' h => ?_) fun z hz hz0 h =>
    hL ⟨_, hT hz.1 hz0 hz.2, h⟩
  exact inv_injective (sub_right_injective
    (hgi (hT hz.1.1 hz.2 hz.1.2) (hT hz'.1.1 hz'.2 hz'.1.2) h))

/-- The map `w ↦ b / (f (-w⁻¹) - c)`, extended by `0` at the origin, is continuous on the part of
the closed upper half-plane in `ball 0 r`, when `f` is continuous on the closed upper half-plane,
tends to infinity at infinity there, and `f (-w⁻¹) ≠ c` at every nonzero `w` of that half-ball. -/
theorem continuousOn_update_div_sub_neg_inv {f : ℂ → ℂ} {r : ℝ} {c b : ℂ}
    (hfc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (hp : Tendsto f (cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.im}) (cobounded ℂ))
    (hne : ∀ w ∈ ball (0 : ℂ) r, 0 ≤ w.im → w ≠ 0 → f (-w⁻¹) - c ≠ 0) :
    ContinuousOn (Function.update (fun w => b / (f (-w⁻¹) - c)) 0 0)
      (ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) := by
  have hT := tendsto_comp_neg_inv_nhdsWithin_zero hp
  refine continuousOn_update_iff.mpr ⟨fun w hw => ?_, fun _ => ?_⟩
  · exact continuousWithinAt_const.div
      (((continuousOn_comp_neg_inv hfc).mono (sdiff_subset_sdiff_left inter_subset_right) w
        hw).sub_const c) (hne w hw.1.1 hw.1.2 hw.2)
  · have hlim := (tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded c).comp
      (hT.mono_left (nhdsWithin_mono _
        (sdiff_subset_sdiff_left (inter_subset_right (s := ball (0 : ℂ) r))))))).const_mul b
    simpa only [mul_zero, Function.comp_def, div_eq_mul_inv] using hlim

/-- The map `w ↦ b / (f (-w⁻¹) - c)`, extended by `0` at the origin, is injective on the part of
the closed upper half-plane in `ball 0 r`, when `f` is injective on the closed upper half-plane,
`b ≠ 0`, and `f (-w⁻¹) ≠ c` at every nonzero `w` of that half-ball. -/
theorem injOn_update_div_sub_neg_inv {f : ℂ → ℂ} {r : ℝ} {c b : ℂ} (hb : b ≠ 0)
    (hfi : InjOn f {z : ℂ | 0 ≤ z.im})
    (hne : ∀ w ∈ ball (0 : ℂ) r, 0 ≤ w.im → w ≠ 0 → f (-w⁻¹) - c ≠ 0) :
    InjOn (Function.update (fun w => b / (f (-w⁻¹) - c)) 0 0)
      (ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}) := by
  refine Set.injOn_update_of_injOn_diff (fun w₁ hw₁ w₂ hw₂ h => ?_) fun w hw hw0 =>
    div_ne_zero hb (hne w hw.1 hw.2 hw0)
  have h' := congrArg (·⁻¹) h
  simp only [inv_div, div_left_inj₀ hb, sub_left_inj] at h'
  simpa using hfi (im_neg_inv_nonneg.mpr hw₁.1.2) (im_neg_inv_nonneg.mpr hw₂.1.2) h'

/-- The upper half-plane `{z | 0 < z.im}` as an open subset of `ℂ`. -/
def upperHalfPlaneOpens : TopologicalSpace.Opens ℂ :=
  ⟨upperHalfPlaneSet, isOpen_upperHalfPlaneSet⟩

/-- The underlying set of `TauCeti.upperHalfPlaneOpens` is `UpperHalfPlane.upperHalfPlaneSet`. -/
@[simp]
theorem coe_upperHalfPlaneOpens : (upperHalfPlaneOpens : Set ℂ) = upperHalfPlaneSet :=
  (rfl)

/-- Membership in `TauCeti.upperHalfPlaneOpens` is positivity of the imaginary part. -/
@[simp]
theorem mem_upperHalfPlaneOpens {z : ℂ} : z ∈ upperHalfPlaneOpens ↔ 0 < z.im :=
  Iff.rfl

/-- The upper half-plane `ℍ` is homeomorphic to the open subset `TauCeti.upperHalfPlaneOpens` of
`ℂ`, sending each point to the same complex number. -/
def homeomorphUpperHalfPlaneOpens : ℍ ≃ₜ upperHalfPlaneOpens where
  toFun z := ⟨z, mem_upperHalfPlaneOpens.2 z.im_pos⟩
  invFun τ := ⟨τ, mem_upperHalfPlaneOpens.1 τ.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := UpperHalfPlane.continuous_coe.subtype_mk _
  continuous_invFun :=
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.2 continuous_subtypeVal

@[simp]
theorem coe_homeomorphUpperHalfPlaneOpens_apply (z : ℍ) :
    (homeomorphUpperHalfPlaneOpens z : ℂ) = z :=
  (rfl)

@[simp]
theorem coe_homeomorphUpperHalfPlaneOpens_symm_apply (τ : upperHalfPlaneOpens) :
    (homeomorphUpperHalfPlaneOpens.symm τ : ℂ) = τ :=
  (rfl)

end TauCeti

namespace TauCeti.UpperHalfPlane

/-- A nonzero continuous function on the upper half-plane has infinite support. -/
theorem infinite_support_of_continuous_ne_zero {E : Type*} [TopologicalSpace E] [Zero E]
    [T1Space E] {h : ℍ → E} (hh : Continuous h) (h0 : h ≠ 0) : (Function.support h).Infinite := by
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp h0
  have hopen : IsOpen (UpperHalfPlane.coe '' Function.support h) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hh.isOpen_support
  exact (infinite_of_mem_nhds (τ₀ : ℂ)
    (hopen.mem_nhds ⟨τ₀, hτ₀, rfl⟩)).of_image


/-- A function `ℍ → α`, extended to `ℂ` via `ofComplex`, is periodic with real period `c` iff
the original function is invariant under translation by `c`. -/
lemma periodic_comp_ofComplex_iff {α : Type*} {f : ℍ → α} {c : ℝ} :
    Function.Periodic (f ∘ ofComplex) c ↔ ∀ τ : ℍ, f (c +ᵥ τ) = f τ := by
  constructor
  · intro h τ
    have := h ↑τ
    simp only [Function.comp_apply] at this
    -- Identify the translated coercion with the coercion of the translate, so both
    -- `ofComplex` applications land back on `ℍ`.
    rwa [show (τ : ℂ) + ↑c = ↑(c +ᵥ τ) by rw [coe_vadd]; ring, ofComplex_apply,
      ofComplex_apply] at this
  · intro h w
    rcases le_or_gt w.im 0 with hw | hw
    · exact congrArg f (ofComplex_apply_eq_of_im_nonpos (by simpa using hw) hw)
    · have hw' : 0 < (w + ↑c).im := by simpa using hw
      simp only [Function.comp_apply]
      -- Both points have positive imaginary part; identify the shifted point with the
      -- vector translate so the hypothesis applies.
      rw [ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw,
        show (⟨w + ↑c, hw'⟩ : ℍ) = c +ᵥ (⟨w, hw⟩ : ℍ) from _root_.UpperHalfPlane.ext
          (by simp [add_comm])]
      exact h _

/-- `UpperHalfPlane.re`'s closures and preimages commute, the `ℍ` analogue of
`Complex.closure_preimage_re`. -/
theorem closure_preimage_re (s : Set ℝ) :
    closure (UpperHalfPlane.re ⁻¹' s) = UpperHalfPlane.re ⁻¹' closure s :=
  (UpperHalfPlane.isOpenMap_re.preimage_closure_eq_closure_preimage
    UpperHalfPlane.continuous_re s).symm

/-- The closure of an open right half-plane of `ℍ`, the analogue for `ℍ` of
`Complex.closure_setOfPred_lt_re` for `ℂ`. -/
@[simp]
theorem closure_setOfPred_lt_re (a : ℝ) : closure {z : ℍ | a < z.re} = {z : ℍ | a ≤ z.re} := by
  -- `{z | a < z.re}` unfolds to the preimage of `Set.Ioi a` under `re`, both being the same
  -- predicate `fun z => a < z.re` spelled two ways.
  rw [show {z : ℍ | a < z.re} = UpperHalfPlane.re ⁻¹' Set.Ioi a from rfl,
    closure_preimage_re, closure_Ioi]
  -- `re ⁻¹' Set.Ici a` unfolds to `{z | a ≤ z.re}` for the same reason, in the other direction.
  rfl

/-- The closure of an open left half-plane of `ℍ`, the analogue for `ℍ` of
`Complex.closure_setOfPred_re_lt` for `ℂ`. -/
@[simp]
theorem closure_setOfPred_re_lt (a : ℝ) : closure {z : ℍ | z.re < a} = {z : ℍ | z.re ≤ a} := by
  -- `{z | z.re < a}` unfolds to the preimage of `Set.Iio a` under `re`, both being the same
  -- predicate `fun z => z.re < a` spelled two ways.
  rw [show {z : ℍ | z.re < a} = UpperHalfPlane.re ⁻¹' Set.Iio a from rfl,
    closure_preimage_re, closure_Iio]
  -- `re ⁻¹' Set.Iic a` unfolds to `{z | z.re ≤ a}` for the same reason, in the other direction.
  rfl

/-- A closed rectangle of positive height in the upper half-plane is compact. -/
theorem isCompact_setOf_re_mem_Icc_im_mem_Icc {a b c d : ℝ} (hc : 0 < c) :
    IsCompact {z : ℍ | z.re ∈ Icc a b ∧ z.im ∈ Icc c d} :=
  (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff fun w hw ↦ by
    rw [range_coe]
    exact hc.trans_le (Complex.mem_reProdIm.mp hw).2.1).mpr
    (isCompact_Icc.reProdIm isCompact_Icc)

/-- There is a continuous bijection from `ℂ` onto `ℍ`, for example
`w ↦ re w + exp (im w) i`. -/
theorem exists_continuous_bijective_complex :
    ∃ f : ℂ → ℍ, Continuous f ∧ Function.Bijective f := by
  refine ⟨fun w ↦ ⟨w.re + Real.exp w.im * Complex.I,
    by simp [-Complex.ofReal_exp, Real.exp_pos]⟩, by fun_prop, fun w w' h ↦ ?_, fun z ↦
    ⟨z.re + Real.log z.im * Complex.I, UpperHalfPlane.ext (by
      apply Complex.ext <;> simp [-Complex.ofReal_exp, Real.exp_log z.im_pos])⟩⟩
  have h' := congrArg (fun z : ℍ ↦ (z : ℂ)) h
  apply Complex.ext
  · simpa [-Complex.ofReal_exp] using congrArg Complex.re h'
  · simpa [-Complex.ofReal_exp] using congrArg Complex.im h'

end TauCeti.UpperHalfPlane

namespace Set.Countable

/-- The complement of a countable subset of the upper half-plane is path connected, the analogue
for `ℍ` of `Set.Countable.isPathConnected_compl_of_one_lt_rank`. -/
theorem isPathConnected_compl_upperHalfPlane {s : Set ℍ} (hs : s.Countable) :
    IsPathConnected sᶜ := by
  obtain ⟨f, hf, hinj, hsurj⟩ := TauCeti.UpperHalfPlane.exists_continuous_bijective_complex
  have := ((hs.preimage hinj).isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).image hf
  rwa [← preimage_compl, image_preimage_eq _ hsurj] at this

/-- The complement of a countable subset of the upper half-plane is dense, the analogue for `ℍ`
of `Set.Countable.dense_compl`. -/
theorem dense_compl_upperHalfPlane {s : Set ℍ} (hs : s.Countable) : Dense sᶜ := by
  obtain ⟨f, hf, hinj, hsurj⟩ := TauCeti.UpperHalfPlane.exists_continuous_bijective_complex
  have := hsurj.denseRange.dense_image hf ((hs.preimage hinj).dense_compl ℝ)
  rwa [← preimage_compl, image_preimage_eq _ hsurj] at this

end Set.Countable

end
