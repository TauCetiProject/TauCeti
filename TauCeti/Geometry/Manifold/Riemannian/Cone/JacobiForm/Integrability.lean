/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone.JacobiForm
public import TauCeti.Geometry.Manifold.Riemannian.Cone.Gradient
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.Prod.Gradient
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

/-- Integrability on the product with the positive radial domain is integrability for the
product whose radial measure is restricted to positive reals. -/
theorem integrable_comap_radius_prod_iff {M : Type*} [MeasurableSpace M]
    (ν : Measure M) [SFinite ν] (u : ℝ × M → ℝ) :
    Integrable (fun p : radiusDomain × M ↦ u (p.1, p.2))
      (((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)).prod ν) ↔
      Integrable u ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
  have hs : MeasurableSet (radiusDomain : Set ℝ) := radiusDomain.isOpen.measurableSet
  let ι : radiusDomain × M → ℝ × M := Prod.map Subtype.val id
  have hι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtypeVal hs).prodMap MeasurableEmbedding.id
  have hm := (measurePreserving_subtypeVal (μa := (volume : Measure ℝ)) hs).prod
    (MeasurePreserving.id ν)
  rw [← coe_radiusDomain]
  exact hm.integrable_comp_emb hι (g := u)

/-- A continuous profile with compact support on the regular cone has integrable
radially weighted square there, expressed using the restricted product measure. -/
theorem integrable_radial_weight_mul_sq {M : Type*}
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (ν : Measure M) [SFinite ν] [IsLocallyFiniteMeasure ν]
    {u : ℝ × M → ℝ} (hu : Continuous u)
    (hc : HasCompactSupport (fun p : radiusDomain × M ↦ u (p.1, p.2))) (m : ℕ) :
    Integrable (fun p : ℝ × M ↦ p.1 ^ m * u p ^ 2)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν) := by
  let φ : radiusDomain × M → ℝ := fun p ↦ u (p.1, p.2)
  let w : radiusDomain × M → ℝ := fun p ↦ (p.1 : ℝ) ^ m
  have h_cont : Continuous φ :=
    hu.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have h_w : Continuous w := (continuous_subtypeVal.comp continuous_fst).pow _
  have h_supp : HasCompactSupport (fun p ↦ φ p ^ 2) :=
    hc.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  have : IsLocallyFiniteMeasure
      ((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)) :=
    Measure.instIsLocallyFiniteMeasureComapSubtype _ (fun r : ℝ ↦ r ∈ (radiusDomain : Set ℝ))
  exact (integrable_comap_radius_prod_iff ν (fun p ↦ p.1 ^ m * u p ^ 2)).mp
    ((h_w.mul (h_cont.pow _)).integrable_of_hasCompactSupport (h_supp.mul_left (f := w)))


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
    [MeasurableSpace M] [OpensMeasurableSpace M]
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

end TauCeti.Manifold.Cone

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti.Manifold TauCeti.Manifold.Cone

variable {M : Type*} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M]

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
    have hC_supp : HasCompactSupport uC := hc
    have h : HasCompactSupport (fun p : radiusDomain × M ↦ (p.1 : ℝ) ^ (m + 2) *
        Inner.inner ℝ (mgradient (𝓘(ℝ).prod I) uC p) (mgradient (𝓘(ℝ).prod I) uC p)) :=
      (hC_supp.inner_mgradient (mgradient (𝓘(ℝ).prod I) uC)).mul_left
    simpa only [G, real_inner_self_eq_norm_sq] using h
  let W : radiusDomain × M → ℝ := fun p ↦ (p.1 : ℝ) ^ m * (V p.2 * uC p ^ 2)
  have h_eq : L = G - R - W := by
    funext ⟨r, x⟩
    simp only [Pi.sub_apply, L, G, R, W, uC,
      g.norm_sq_mgradient_cone (hu.mdifferentiableAt one_ne_zero), pow_add]
    field_simp [(coe_radiusDomain_pos r).ne']
    ring
  have : IsLocallyFiniteMeasure
      ((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)) :=
    Measure.instIsLocallyFiniteMeasureComapSubtype _ (fun r : ℝ ↦ r ∈ (radiusDomain : Set ℝ))
  have : IsLocallyFiniteMeasure (riemannianVolume I M) := isLocallyFiniteMeasure_riemannianVolume
  have : IsLocallyFiniteMeasure μ := Measure.prod.instIsLocallyFiniteMeasure
  have hRad_int : Integrable R μ :=
    integrable_weight_mul_sq_radial_deriv_of_hasCompactSupport hu hc (hRadius.pow _)
  have hW_cont : Continuous W :=
    (hRadius.pow _).mul ((hV.comp continuous_snd).mul (hC.continuous.pow 2))
  have hW : Integrable W μ := hW_cont.integrable_of_hasCompactSupport
    (hc.mono_of_eq_zero (fun p hp ↦ by simp [W, uC, hp]))
  have hL : Integrable L μ := by
    rw [h_eq]
    exact ((hG.integrable_of_hasCompactSupport hG_supp).sub hRad_int).sub hW
  exact ⟨hRad_int, hL⟩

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
  have hA : Continuous A := TauCeti.Manifold.continuous_norm_sq_mgradient_slice hu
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

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold.Cone

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {n : ℕ} [Fact (finrank ℝ F = n + 1)] {k : ℕ∞ω}
  {f : M → sphere (0 : F) 1}

local notation "incl" => (((↑) : sphere (0 : F) 1 → F))

/-- Gradient, curvature and inverse-square mass of a full compactly supported cone profile are
separately integrable for a compact link in the Hardy dimension range. -/
theorem integrable_coneJacobiComponents_of_hasCompactSupport [CompactSpace M]
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
    (hf : ContMDiff I (𝓡 n) 2 f) {u : ℝ × M → ℝ}
    (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 u) (hc : HasCompactSupport u)
    {m : ℕ} (hd : finrank ℝ E = m + 2) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    letI : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      ⟨g.cone.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
    let V := immersionSecondFundamentalFormNormSq (I := I)
      (leviCivitaConnection (𝓡 n) (sphere (0 : F) 1)) f
    let μ := riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)
    Continuous V →
    Integrable (fun p : radiusDomain × M ↦
      ‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2) μ ∧
    Integrable (fun p : radiusDomain × M ↦
       immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I) (leviCivitaConnection 𝓘(ℝ, F) F)
         (parametrization (incl ∘ f)) p * u (p.1, p.2) ^ 2) μ ∧
    Integrable (fun p : radiusDomain × M ↦ ((p.1 : ℝ) ^ 2)⁻¹ * u (p.1, p.2) ^ 2) μ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    ⟨g.cone.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (ℝ × E)
      (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
    instIsContinuousRiemannianBundle g.cone.toContinuousRiemannianMetric
  intro V μ hV
  let ν := riemannianVolume I M
  have : SFinite ν := inferInstanceAs (SFinite (riemannianVolume I M))
  let ρ := ((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)).prod ν
  have hρ {b : ℝ × M → ℝ} (hb : Integrable b ((volume : Measure ℝ).prod ν)) :
      Integrable (fun p : radiusDomain × M ↦ b (p.1, p.2)) ρ := by
    apply (integrable_comap_radius_prod_iff ν b).mpr
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hb.restrict
  have hdensity :
      Measurable (fun p : radiusDomain × M ↦ ENNReal.ofReal ((p.1 : ℝ) ^ finrank ℝ E)) :=
    (((continuous_subtypeVal.comp continuous_fst).pow _).measurable).ennreal_ofReal
  have hcompare (b : radiusDomain × M → ℝ) :
      Integrable b μ ↔ Integrable (fun p ↦ (p.1 : ℝ) ^ finrank ℝ E * b p) ρ := by
    -- Expose the local cone volume so that its polar density formula can rewrite the measure.
    change Integrable b (riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M)) ↔ _
    rw [g.riemannianVolume_cone, integrable_withDensity_iff_integrable_smul' hdensity
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (pow_nonneg (coe_radiusDomain_pos _).le _), smul_eq_mul]
    rfl
  have hcancel (p : radiusDomain × M) :
      (p.1 : ℝ) ^ finrank ℝ E * ((p.1 : ℝ) ^ 2)⁻¹ = (p.1 : ℝ) ^ m := by
    rw [hd, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (coe_radiusDomain_pos p.1).ne'),
      mul_one]
  obtain ⟨hR, hL, hM⟩ := g.integrable_fullConePolarTerms_of_hasCompactSupport hV hu hc m
  let G : radiusDomain × M → ℝ := fun p ↦
    ‖mgradient (𝓘(ℝ).prod I) (fun q : radiusDomain × M ↦ u (q.1, q.2)) p‖ ^ 2
  let K : radiusDomain × M → ℝ := fun p ↦
    immersionSecondFundamentalFormNormSq (I := 𝓘(ℝ).prod I) (leviCivitaConnection 𝓘(ℝ, F) F)
      (parametrization (incl ∘ f)) p * u (p.1, p.2) ^ 2
  let W : radiusDomain × M → ℝ := fun p ↦ ((p.1 : ℝ) ^ 2)⁻¹ * u (p.1, p.2) ^ 2
  have hW : Integrable W μ := (hcompare W).mpr (by
    simp only [W, ← mul_assoc, hcancel]
    exact hρ hM)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuousOn
  have hK : Integrable K μ := by
    have hVcont : Continuous (fun p : radiusDomain × M ↦ V p.2) := hV.comp continuous_snd
    have hVmeas : AEStronglyMeasurable (fun p : radiusDomain × M ↦ V p.2) μ :=
      hVcont.aestronglyMeasurable
    have hint := hW.bdd_mul hVmeas (.of_forall fun p ↦ hC p.2 (mem_univ _))
    refine hint.congr (.of_forall fun p ↦ ?_)
    dsimp only [W, K]
    rw [immersionSecondFundamentalFormNormSq_parametrization_sphere g p (hf p.2), inv_pow]
    ring
  have hQ : Integrable (G - K) μ := (hcompare _).mpr (by
    refine ((hρ hR).add (hρ hL)).congr (.of_forall fun p ↦ ?_)
    simp only [G, K, Pi.sub_apply, Pi.add_apply]
    rw [jacobiIntegrand_parametrization_sphere g hf p (hu.mdifferentiableAt one_ne_zero),
      mul_add, ← mul_assoc, hcancel p, hd])
  refine ⟨?_, hK, hW⟩
  simpa only [sub_add_cancel] using hQ.add hK

end TauCeti.Manifold.Cone
