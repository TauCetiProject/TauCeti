/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Homotopy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Reparametrizing integrals over rectangles of maps defined near a rectangle

The integral `TauCeti.rectangleIntegral φ u a b` of a two-form over a map of the plane is
invariant under a `C¹` change of parameter `σ` in the first coordinate:
`∫_{u ∘ (σ × id)} φ` over the rectangle with corners `a`, `b` is `∫_u φ` over the rectangle with
corners `(σ a.1, a.2)`, `(σ b.1, b.2)` (`TauCeti.rectangleIntegral_comp_prodMap`). That statement
asks `u` to be `C¹` on the whole plane. This file proves it for a map `u` that is only `C¹` on an
open set `U` containing a rectangle `[[c, d]] × [[a.2, b.2]]` into whose first factor `σ` maps
`[[a.1, b.1]]` (`TauCeti.rectangleIntegral_comp_prodMap_of_contMDiffOn`), and the additivity
over two adjacent rectangles (`TauCeti.rectangleIntegral_add_adjacent_fst_of_contMDiffOn`) in the
same setting. These are the forms needed for a map of a punctured surface read in a coordinate
rectangle that does not reach the punctures, such as a cylindrical end reparametrized in its height,
where the map is not defined on the whole plane.

Both rest on the continuity of the inner integral in the first coordinate over `[[c, d]]`
(`TauCeti.continuousOn_integral_mpullback`): there it agrees with the inner integral of the
continuous map obtained by projecting both coordinates onto the rectangle. The change of variables
`s ↦ σ s` in the outer integral (`intervalIntegral.integral_deriv_smul_comp'`) only asks for this
continuity on the image of `σ`.

Two consequences concern the half-cylinder `[0, ∞) × [0, 1]`, over which the ends of a punctured
surface are read. If a map reparametrized in the height by a `C¹` function that is constant at
large heights agrees there with a `C¹` map of the plane, its area density is integrable over the
half-cylinder, with integral the integral over a rectangle
(`TauCeti.integrableOn_Ici_prod_Icc_and_setIntegral_comp_prodMap`). Two maps with the same germs at
the points of `(0, ∞) × (0, 1)` have the same area over the half-cylinder
(`TauCeti.integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq`).
-/

public section

open Set MeasureTheory
open scoped Manifold Interval ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [IsManifold I 1 M]

/-- For a continuous form and a map `C¹` on an open set `U` containing the rectangle
`[[c, d]] × [[a, b]]`, the inner integral defining `TauCeti.rectangleIntegral` is continuous in the
first coordinate on `[[c, d]]`. -/
theorem continuousOn_integral_mpullback {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    {a b c d : ℝ} (hcd : [[c, d]] ×ˢ [[a, b]] ⊆ U) :
    ContinuousOn (fun s ↦ ∫ t in a..b, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)])
      [[c, d]] := by
  have hF : ContinuousOn (fun z ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ z ![(1, 0), (0, 1)]) U :=
    (hφ.continuousOn_apply_mfderiv hU hu (1, 0) (0, 1)).congr fun z _ ↦
      mpullback_apply_pair _ _ _ _ _
  -- Projecting both coordinates onto the rectangle gives a continuous map of the plane which
  -- agrees with the integrand over the rectangle.
  set P : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (projIcc (c ⊓ d) (c ⊔ d) inf_le_sup z.1, projIcc (a ⊓ b) (a ⊔ b) inf_le_sup z.2)
  have hP : Continuous P := by fun_prop
  have hPU (z : ℝ × ℝ) : P z ∈ U :=
    hcd ⟨(projIcc (c ⊓ d) (c ⊔ d) inf_le_sup z.1).property,
      (projIcc (a ⊓ b) (a ⊔ b) inf_le_sup z.2).property⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (P (s, t)) ![(1, 0), (0, 1)])
    (hF.comp_continuous hP hPU) a b).continuousOn.congr fun s hs ↦
      intervalIntegral.integral_congr fun t ht ↦ ?_
  -- `projIcc` fixes the points of the rectangle.
  rw [show P (s, t) = (s, t) from Prod.ext (congrArg Subtype.val (projIcc_of_mem inf_le_sup hs))
    (congrArg Subtype.val (projIcc_of_mem inf_le_sup ht))]

/-- **Reparametrization invariance in the first coordinate, for a map `C¹` near the rectangle.**
For a continuous form `φ`, a `C¹` change of parameter `σ` mapping `[[a.1, b.1]]` into `[[c, d]]`,
and a map `u` which is `C¹` on an open set containing `[[c, d]] × [[a.2, b.2]]`, the integral over
`(s, t) ↦ u (σ s, t)` is the integral over `u` on the rectangle between the image corners. The
change of parameter need not be monotone. -/
theorem rectangleIntegral_comp_prodMap_of_contMDiffOn {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {σ σ' : ℝ → ℝ} {a b : ℝ × ℝ} {c d : ℝ}
    (hσ : ∀ s ∈ [[a.1, b.1]], HasDerivAt σ (σ' s) s) (hσ' : ContinuousOn σ' [[a.1, b.1]])
    (hσcd : MapsTo σ [[a.1, b.1]] [[c, d]]) (hcd : [[c, d]] ×ˢ [[a.2, b.2]] ⊆ U) :
    rectangleIntegral φ (u ∘ Prod.map σ id) a b =
      rectangleIntegral φ u (σ a.1, a.2) (σ b.1, b.2) := by
  rw [rectangleIntegral_def, rectangleIntegral_def,
    ← intervalIntegral.integral_deriv_smul_comp' hσ hσ'
      ((continuousOn_integral_mpullback hφ hU hu hcd).mono (image_subset_iff.2 hσcd))]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Function.comp_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simpa using mpullback_comp_prodMap_apply φ (hσ s hs) (hasDerivAt_id t)
    ((hu.contMDiffAt (hU.mem_nhds (hcd ⟨hσcd hs, ht⟩))).mdifferentiableAt one_ne_zero)

/-- **Additivity over adjacent rectangles, for a map `C¹` near the rectangle.** For a continuous
form `φ` and a map `u` which is `C¹` on an open set containing `[[a.1, b.1]] × [[a.2, b.2]]`, the
integrals over the two rectangles into which the line `s = c`, for `c ∈ [[a.1, b.1]]`, cuts the
rectangle add up to the integral over the whole rectangle. -/
theorem rectangleIntegral_add_adjacent_fst_of_contMDiffOn {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {a b : ℝ × ℝ} (hab : [[a.1, b.1]] ×ˢ [[a.2, b.2]] ⊆ U)
    {c : ℝ} (hc : c ∈ [[a.1, b.1]]) :
    rectangleIntegral φ u a (c, b.2) + rectangleIntegral φ u (c, a.2) b =
      rectangleIntegral φ u a b := by
  have h := continuousOn_integral_mpullback hφ hU hu hab
  simp only [rectangleIntegral_def]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((h.mono (uIcc_subset_uIcc left_mem_uIcc hc)).intervalIntegrable)
    ((h.mono (uIcc_subset_uIcc hc right_mem_uIcc)).intervalIntegrable)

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
    (fun s hs ↦ hgI s (show s ∈ Icc 0 S by simpa [uIcc_of_le hS] using hs).1)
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

end TauCeti
