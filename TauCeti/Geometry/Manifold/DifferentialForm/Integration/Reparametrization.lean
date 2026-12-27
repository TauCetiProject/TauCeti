/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# The area of reparametrized maps of the plane

The ends of a punctured surface are read over the half-cylinder `[0, ∞) × [0, 1]`. This file
computes areas over it for maps that are only `C¹` on an open set, as happens for a map of a
punctured surface read in a coordinate rectangle that does not reach the punctures, using the
invariance of `TauCeti.rectangleIntegral` under a `C¹` change of the first coordinate for such maps
(`TauCeti.rectangleIntegral_comp_prodMap_of_contMDiffOn`, in `Integration.Homotopy`).

If a map reparametrized in the height by a `C¹` function that is constant at large heights agrees
there with a `C¹` map of the plane, its area density is integrable over the half-cylinder, with
integral the integral over a rectangle
(`TauCeti.integrableOn_Ici_prod_Icc_and_setIntegral_comp_prodMap`). Two maps with the same germs at
the points of `(0, ∞) × (0, 1)` have the same area over the half-cylinder
(`TauCeti.integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq`).

Over an arbitrary measurable region, the area of a map is unchanged by an injective change of the
region with nonnegative Jacobian determinant (`TauCeti.integral_apply_mfderiv_image`).
-/

public section

open Set MeasureTheory
open scoped Manifold Interval ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

/-- **The area of a half-cylinder reparametrized in the height by a function constant at large
heights.** Let `w` be `C¹` on an open set containing `[[c, d]] × ℝ`, and `g` a `C¹` function sending
`[0, ∞)` into `[[c, d]]` whose derivative vanishes beyond the height `S ≥ 0`. If
`(s, t) ↦ w (g s, t)` agrees on `s ≥ 0` with a `C¹` map of the plane, the pullback of `φ` by it is
integrable over `[0, ∞) × [0, 1]`, with the integral of `φ` over `w` on the rectangle between the
heights `g 0` and `g S`. -/
theorem integrableOn_Ici_prod_Icc_and_setIntegral_comp_prodMap {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ)
    {w : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w U)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {c d S : ℝ} (hS : 0 ≤ S)
    (hgI : ∀ s, 0 ≤ s → g s ∈ [[c, d]]) (hcd : [[c, d]] ×ˢ univ ⊆ U)
    (hderiv : ∀ s, S < s → deriv g s = 0) {W : ℝ × ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 W) (hWeq : ∀ z : ℝ × ℝ, 0 ≤ z.1 → w (g z.1, z.2) = W z) :
    IntegrableOn (fun z ↦ φ ((w ∘ Prod.map g id) z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ ((w ∘ Prod.map g id) z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] =
      rectangleIntegral φ w (g 0, 0) (g S, 1) := by
  have hmem (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : (g s, t) ∈ U := hcd ⟨hgI s hs, mem_univ t⟩
  -- The area density at height `s ≥ 0` is `g' s` times that of `w` at height `g s`.
  have hdens (z : ℝ × ℝ) (hz : 0 ≤ z.1) :
      φ ((w ∘ Prod.map g id) z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] =
        deriv g z.1 • φ (w (g z.1, z.2)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (0, 1)] := by
    obtain ⟨s, t⟩ := z
    have h := mpullback_comp_prodMap_apply φ (hg.differentiable one_ne_zero s).hasDerivAt
      (hasDerivAt_id t)
      ((hw.contMDiffAt (hU.mem_nhds (hmem s hz t))).mdifferentiableAt one_ne_zero)
    rw [mul_one] at h
    exact (mpullback_apply_pair _ _ _ _ _).symm.trans
      (h.trans (congrArg (deriv g s • ·) (mpullback_apply_pair w φ (g s, t) (1, 0) (0, 1))))
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ deriv g z.1 • φ (w (g z.1, z.2))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (0, 1)]) (Ici 0 ×ˢ univ) :=
    ((hg.continuous_deriv le_rfl).comp continuous_fst).continuousOn.smul
      ((hφ.continuousOn_apply_mfderiv hU hw (1, 0) (0, 1)).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (g z.1, z.2)).continuousOn
        fun z hz ↦ hmem z.1 hz.1 z.2)
  -- Beyond the height `S` the density vanishes.
  have hzero : ∀ z ∈ Ici 0 ×ˢ Icc 0 1 \ Icc 0 S ×ˢ Icc 0 1,
      φ ((w ∘ Prod.map g id) z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] = 0 := by
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
    rw [hdens _ hs, hderiv s (lt_of_not_ge fun h ↦ hn ⟨⟨hs, h⟩, ht⟩), zero_smul]
  have hmeas : MeasurableSet (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Icc
  refine ⟨(((hcont.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).congr_fun (fun z hz ↦ (hdens z hz.1.1).symm)
    (measurableSet_Icc.prod measurableSet_Icc)).of_forall_sdiff_eq_zero hmeas hzero, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas
    (prod_mono Icc_subset_Ici_self le_rfl) hzero, Icc_prod_Icc]
  refine (hφ.setIntegral_eq_rectangleIntegral_of_eqOn hW (Prod.mk_le_mk.2 ⟨hS, zero_le_one⟩)
    fun z hz ↦ hWeq z hz.1.1).trans ?_
  exact rectangleIntegral_comp_prodMap_of_contMDiffOn (u := w) (a := (0, 0)) (b := (S, 1)) hφ hU hw
    (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
    (hg.continuous_deriv le_rfl).continuousOn
    (fun s hs ↦ hgI s ((uIcc_of_le hS).subset hs).1)
    fun z hz ↦ hcd ⟨hz.1, mem_univ _⟩

omit [IsManifold I 1 M] in
/-- **Maps with the same germs at positive heights have the same area over the half-cylinder.** If
`v` and `w` have the same germ at every point of `(0, ∞) × (0, 1)`, which has full measure in the
half-cylinder `[0, ∞) × [0, 1]`, then the integrand of `φ` over `v` is integrable there exactly when
that over `w` is, and their integrals agree. -/
theorem integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq (φ : RoughForm I M F 2)
    {v w : ℝ × ℝ → M} (h : ∀ z ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, v =ᶠ[𝓝 z] w) :
    (IntegrableOn (fun z ↦ φ (v z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ↔
      IntegrableOn (fun z ↦ φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (v z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] := by
  have hae : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Ici 0 ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ioo_ae_eq_Icc
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Ioo
  have heq : EqOn (fun z ↦ φ (v z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
      (fun z ↦ φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
      (Ioi 0 ×ˢ Ioo 0 1) := fun z hz ↦ apply_mfderiv_congr_of_eventuallyEq φ (h z hz)
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_congr_set_ae hae, ← integrableOn_congr_set_ae hae]
    exact ⟨fun hv ↦ hv.congr_fun heq hm, fun hw ↦ hw.congr_fun heq.symm hm⟩
  · rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae, setIntegral_congr_fun hm heq]

omit [IsManifold I 1 M] in
/-- **The area of a map does not change under an orientation preserving change of the region.** If
`ψ` is injective and differentiable on a measurable region `s` of the plane, with nonnegative
Jacobian determinant, and `u` is differentiable on `ψ '' s`, then the integral of `u^* φ` over
`ψ '' s` is that of `(u ∘ ψ)^* φ` over `s`. -/
theorem integral_apply_mfderiv_image (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    {ψ : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hinj : InjOn ψ s)
    (hψ : ∀ w ∈ s, DifferentiableAt ℝ ψ w) (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ ψ w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (ψ w)) :
    ∫ z in ψ '' s, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      ∫ w in s, φ ((u ∘ ψ) w)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ ψ) w (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ ψ) w (0, 1)] := by
  refine integral_image_eq_integral_of_eq_abs_det_smul hs hinj hψ fun w hw ↦ ?_
  rw [abs_of_nonneg (hdet w hw)]
  exact (mpullback_apply_pair (u ∘ ψ) φ w _ _).symm.trans
    ((mpullback_comp_apply_eq_det_smul φ (hψ w hw).hasFDerivAt (hu w hw)).trans
      (congrArg _ (mpullback_apply_pair u φ (ψ w) _ _)))

end TauCeti
