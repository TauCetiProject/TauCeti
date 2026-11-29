/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Topology.Algebra.Support
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Integrability of the polar terms for compactly supported cone tests

The weighted radial derivative and tangential gradient terms of a compactly
supported regular cone test are integrable. A continuous link potential
preserves this integrability, because multiplication by it preserves the
compact support of the test.
-/

public noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Module Set TauCeti
open scoped Bundle ContDiff Manifold Topology

namespace TauCeti.Manifold.Cone

variable {M : Type*} [TopologicalSpace M]

private theorem deriv_slice_eq_zero_of_notMem_tsupport {u : ℝ × M → ℝ} {p : radiusDomain × M}
    (hp : p ∉ tsupport (fun q : radiusDomain × M ↦ u (q.1, q.2))) :
    deriv (fun r ↦ u (r, p.2)) (p.1 : ℝ) = 0 := by
  have hU := notMem_tsupport_iff_eventuallyEq.mp hp
  have hR : (fun r : radiusDomain ↦ u (r, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
    hU.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have h_map : (fun r : ℝ ↦ u (r, p.2)) =ᶠ[Filter.map Subtype.val (𝓝 p.1)] fun _ ↦ 0 := hR
  have h_filter : Filter.map (Subtype.val : radiusDomain → ℝ) (𝓝 p.1) = 𝓝 (p.1 : ℝ) :=
    radiusDomain.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p.1
  rw [h_filter] at h_map
  simpa only [deriv_const] using h_map.deriv_eq

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

/-- The squared radial derivative of a regular compactly supported test is integrable against
any locally finite measure after multiplication by a continuous weight. -/
theorem integrable_weight_mul_sq_radial_deriv_of_hasCompactSupport
    [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    {μ : Measure (radiusDomain × M)} [IsFiniteMeasureOnCompacts μ]
    {u : ℝ × M → ℝ} (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
    (hc : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2)))
    {w : radiusDomain × M → ℝ} (hw : Continuous w) :
    Integrable (fun p : radiusDomain × M ↦ w p * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2) μ := by
  have hderiv : Continuous (fun p : ℝ × M ↦ deriv (fun r ↦ u (r, p.2)) p.1) :=
    ContMDiff.continuous (n := 0) (fun p ↦ (hu p).deriv_uncurry (f := fun r x ↦ u (r, x))
      (n := 0) (by simp : (0 : ℕ∞ω) + 1 ≤ 1))
  have hRadius : Continuous (fun p : radiusDomain × M ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hh : Continuous (fun p : radiusDomain × M ↦
      w p * deriv (fun r ↦ u (r, p.2)) (p.1 : ℝ) ^ 2) :=
    hw.mul ((hderiv.comp (hRadius.prodMk continuous_snd)).pow 2)
  apply hh.integrable_of_hasCompactSupport
  refine hc.mono' fun p hp ↦ ?_
  by_contra h
  apply hp
  simp [deriv_slice_eq_zero_of_notMem_tsupport h]

variable [FiniteDimensional ℝ E] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {k : ℕ∞ω}

/-- For a compactly supported regular cone test, the weighted radial and link terms are integrable
against the product of the radius measure and link volume. -/
theorem integrable_conePolarTerms_of_hasCompactSupport
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {V : M → ℝ} (hV : Continuous V) {u : ℝ × M → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
    (hc : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2))) (m : ℕ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let μ := ((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)).prod
      (riemannianVolume I M)
    Integrable (fun p : radiusDomain × M ↦
      (p.1 : ℝ) ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2) μ ∧
    Integrable (fun p : radiusDomain × M ↦
      (p.1 : ℝ) ^ m * (‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2 -
        V p.2 * u (p.1, p.2) ^ 2)) μ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro μ
  let uC : radiusDomain × M → ℝ := fun p ↦ u (p.1, p.2)
  let R : radiusDomain × M → ℝ := fun p ↦
    (p.1 : ℝ) ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2
  let L : radiusDomain × M → ℝ := fun p ↦
    (p.1 : ℝ) ^ m * (‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2 -
      V p.2 * uC p ^ 2)
  have hC : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 uC :=
    hu.comp (contMDiff_subtypeVal.comp contMDiff_fst |>.prodMk contMDiff_snd)
  have hRadius : Continuous (fun p : radiusDomain × M ↦ (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  let G : radiusDomain × M → ℝ := fun p ↦ (p.1 : ℝ) ^ (m + 2) *
    ‖mgradient (𝓘(ℝ).prod I) uC p‖ ^ 2
  have hG : Continuous G := (hRadius.pow _).mul (continuous_norm_sq_mgradient hC)
  have hG_supp : HasCompactSupport G := by
    have h := (hc.inner_mgradient (mgradient (𝓘(ℝ).prod I) uC)).mul_left
      (f := fun p : radiusDomain × M ↦ (p.1 : ℝ) ^ (m + 2))
    -- Unpack multiplication of functions before rewriting the inner product.
    change HasCompactSupport (fun p : radiusDomain × M ↦ (p.1 : ℝ) ^ (m + 2) *
      inner ℝ (mgradient (𝓘(ℝ).prod I) uC p) (mgradient (𝓘(ℝ).prod I) uC p)) at h
    simpa only [G, real_inner_self_eq_norm_sq] using h
  let W : radiusDomain × M → ℝ := fun p ↦ (p.1 : ℝ) ^ m * (V p.2 * uC p ^ 2)
  have hW : Continuous W := (hRadius.pow _).mul ((hV.comp continuous_snd).mul (hC.continuous.pow _))
  have hW_supp : HasCompactSupport W := hc.mono_of_eq_zero (fun p hp ↦ by simp [W, uC, hp])
  have h_eq : L = G - R - W := by
    funext p
    obtain ⟨r, x⟩ := p
    change L (r, x) = G (r, x) - R (r, x) - W (r, x)
    simp only [L, G, R, W, uC]
    rw [g.norm_sq_mgradient_cone (hu.mdifferentiableAt one_ne_zero), pow_add]
    field_simp [(coe_radiusDomain_pos r).ne']
    ring
  have : IsLocallyFiniteMeasure
      ((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)) :=
    Measure.instIsLocallyFiniteMeasureComapSubtype _ (fun r : ℝ ↦ r ∈ (radiusDomain : Set ℝ))
  have : IsLocallyFiniteMeasure (riemannianVolume I M) := isLocallyFiniteMeasure_riemannianVolume
  have : IsLocallyFiniteMeasure μ := Measure.prod.instIsLocallyFiniteMeasure
  have hRad_int : Integrable R μ :=
    integrable_weight_mul_sq_radial_deriv_of_hasCompactSupport hu hc (hRadius.pow _)
  refine ⟨hRad_int, ?_⟩
  change Integrable L μ
  rw [h_eq]
  exact ((hG.integrable_of_hasCompactSupport hG_supp).sub hRad_int).sub
    (hW.integrable_of_hasCompactSupport hW_supp)

open scoped TauCeti in
omit [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] in
private theorem continuous_norm_sq_mgradient_slice
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {u : ℝ × M → ℝ} (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u)
    (hd : Continuous (fun p : ℝ × M ↦ deriv (fun r ↦ u (r, p.2)) p.1)) :
    Continuous (fun p : ℝ × M ↦ ‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2) := by
  let d : ℝ × M → ℝ := fun p ↦ deriv (fun r ↦ u (r, p.2)) p.1
  let A : ℝ × M → ℝ := fun p ↦ ‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2
  let : IsContinuousRiemannianBundle ℝ (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r) :=
    instIsContinuousRiemannianBundle (riemannianMetricVectorSpace ℝ).toContinuousRiemannianMetric
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun p : ℝ × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    instIsContinuousRiemannianBundleProd
  have hprod := isWarpedProduct_one (I := 𝓘(ℝ)) (J := I) (M := ℝ) (N := M)
  have hsum p := hprod.norm_sq_mgradient (hu.mdifferentiableAt one_ne_zero (x := p))
  have hrad (p : ℝ × M) :
      ‖mgradient 𝓘(ℝ) (fun r ↦ u (r, p.2)) p.1‖ ^ 2 = d p ^ 2 := by
    rw [norm_mgradient_eq_norm_gradient_of_eq rfl, gradient_eq_deriv', Real.norm_eq_abs, sq_abs]
  have heq : A = fun p ↦ ‖mgradient (𝓘(ℝ).prod I) u p‖ ^ 2 - d p ^ 2 := by
    funext p
    have h := hsum p
    rw [hrad] at h
    simp only [one_pow, inv_one, one_mul] at h
    exact eq_sub_of_add_eq' h.symm
  -- Express the angular norm using the product metric and radial derivative.
  change Continuous A
  rw [heq]
  exact (continuous_norm_sq_mgradient hu).sub (hd.pow 2)

open scoped TauCeti in
/-- The radial, angular and weighted mass terms are integrable for a compactly supported
`C¹` profile on the full radial product, even if it is nonzero at radius zero. -/
theorem integrable_fullConePolarTerms_of_hasCompactSupport
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    {V : M → ℝ} (hV : Continuous V) {u : ℝ × M → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u) (hc : HasCompactSupport u) (m : ℕ) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    let μ := (volume : Measure ℝ).prod (riemannianVolume I M)
    Integrable (fun p : ℝ × M ↦ p.1 ^ (m + 2) * deriv (fun r ↦ u (r, p.2)) p.1 ^ 2) μ ∧
    Integrable (fun p : ℝ × M ↦ p.1 ^ m *
      (‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2 - V p.2 * u p ^ 2)) μ ∧
    Integrable (fun p : ℝ × M ↦ p.1 ^ m * u p ^ 2) μ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  intro μ
  have : IsLocallyFiniteMeasure (riemannianVolume I M) := isLocallyFiniteMeasure_riemannianVolume
  have : IsLocallyFiniteMeasure μ := Measure.prod.instIsLocallyFiniteMeasure
  let d : ℝ × M → ℝ := fun p ↦ deriv (fun r ↦ u (r, p.2)) p.1
  let A : ℝ × M → ℝ := fun p ↦ ‖mgradient I (fun x ↦ u (p.1, x)) p.2‖ ^ 2
  have hd : Continuous d :=
    ContMDiff.continuous (n := 0) (fun p ↦ (hu p).deriv_uncurry (f := fun r x ↦ u (r, x))
      (n := 0) (by simp : (0 : ℕ∞ω) + 1 ≤ 1))
  have hA : Continuous A := continuous_norm_sq_mgradient_slice hu hd
  have hd0 (p : ℝ × M) (hp : p ∉ tsupport u) : d p = 0 := by
    have h : (fun r ↦ u (r, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        (continuousAt_id.prodMk (continuousAt_const (y := p.2)))
    simpa only [d, deriv_const] using h.deriv_eq
  have hA0 (p : ℝ × M) (hp : p ∉ tsupport u) : A p = 0 := by
    have h : (fun x ↦ u (p.1, x)) =ᶠ[𝓝 p.2] (0 : M → ℝ) :=
      (notMem_tsupport_iff_eventuallyEq.mp hp).comp_tendsto
        ((continuousAt_const (y := p.1)).prodMk continuousAt_id)
    have hg : mgradient I (fun x ↦ u (p.1, x)) p.2 = 0 :=
      mgradient_eq_zero_iff.2 ((h.mvfderiv_eq (I := I)).trans mvfderiv_zero)
    simp only [A, hg, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨?_, ?_, ?_⟩
  · apply ((continuous_fst.pow _).mul (hd.pow 2)).integrable_of_hasCompactSupport
    refine hc.mono' fun p hp ↦ ?_
    by_contra h
    exact hp (by simp [hd0 p h])
  · have hpot := (hV.comp continuous_snd).mul (hu.continuous.pow 2)
    apply ((continuous_fst.pow _).mul (hA.sub hpot)).integrable_of_hasCompactSupport
    refine hc.mono' fun p hp ↦ ?_
    by_contra h
    exact hp (by
      simp [hA0 p h, image_eq_zero_of_notMem_tsupport h])
  · apply ((continuous_fst.pow _).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
    exact hc.mono_of_eq_zero (fun p hp ↦ by simp [hp])

end TauCeti.Manifold.Cone
