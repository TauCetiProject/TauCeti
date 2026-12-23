/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.SmoothSheetMass
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Hausdorff
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport

/-!
# Riemannian mass and first variation of a smooth sheet current

For a smooth proper deformation `G`, the mass of the deformed patch current is the volume of the
patch for the metric pulled back by `G ∘ f`, when this composite is a `C²` immersion on all of
`ℝᵏ` and is injective on the patch.

If the sheets in a family form a jointly `C²` family of immersions, are injective on the patch
near the base time, and agree with the base sheet outside the patch near that time, differentiating
the masses gives the first variation of the corresponding patch varifold.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold NNReal Topology

namespace Distribution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin k)
local notation "C" => 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ
local notation "𝓘D" => 𝓘(ℝ, D)
local notation "𝓘V" => 𝓘(ℝ, V)

/-- The mass of the pushforward by a smooth proper map `G` of the oriented current of a compact
`C¹` sheet is the volume of the patch for the pullback of the Euclidean metric `g` of `V`,
provided `G ∘ f` is a `C²` immersion on all of `ℝᵏ` and injective on the patch. -/
theorem mass_comp_pullbackCLM_eq_riemannianVolume
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G) (hi : InjOn (G ∘ f) s)
    (g : ContMDiffRiemannianMetric 𝓘V 1 V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    (hC : ContMDiff 𝓘D 𝓘V (1 + 1) (G ∘ f))
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V (G ∘ f) x)) :
    mass (T ∘L pullbackCLM G hG.contDiffOn
      (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) : C) =
      riemannianVolume 𝓘D (WithMetric (g.pullback (G ∘ f) hC hD))
        (WithMetric.ofWithMetric ⁻¹' s) := by
  have hD' (x : D) (_ : x ∈ s) : Injective (fderiv ℝ (G ∘ f) x) := by
    have h := hD x
    rw [mfderiv_eq_fderiv] at h
    intro v w hvw
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.injective
    apply h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hvw]
  rw [mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure hs hU hsU hf hT hG hp hi hD']
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback g hg hC hD hs.measurableSet hi

/-- **First variation of mass of a smooth sheet.** Let `T` be the oriented current of a compact
`C¹` sheet, and `G t` a family of smooth proper maps such that the sheets `G t ∘ f` form a
jointly `C²` family of immersions, injective on the patch and fixed outside it near `t₀`. Then the
derivative at `t₀` of the mass of the pushforwards of `T` by `G t`, with constant multiplicity
`m`, is the first variation of the tangent-plane measure of the patch of `G t₀ ∘ f` over `s`, with
multiplicity `m`, along a `C¹` field `X` extending the velocity of the family. -/
theorem hasDerivAt_mass_smul_comp_pullbackCLM_firstVariation
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (g : ContMDiffRiemannianMetric 𝓘V 1 V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {G : ℝ → V → V} {t₀ : ℝ} (hG : ∀ t, ContDiff ℝ ∞ (G t))
    (hp : ∀ t, IsProperMap (G t))
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V (1 + 1) (uncurry fun t ↦ G t ∘ f))
    (hi : ∀ᶠ t in 𝓝 t₀, InjOn (G t ∘ f) s)
    (hD : ∀ t x, Injective (mfderiv 𝓘D 𝓘V (G t ∘ f) x))
    (hΦoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, (G t ∘ f) x = (G t₀ ∘ f) x)
    {X : (y : V) → TangentSpace 𝓘V y}
    (hX : ContMDiff 𝓘V (𝓘V).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘V V)))
    (hvel : familyVariationField 𝓘V (fun t ↦ G t ∘ f) t₀ = fun x ↦ X ((G t₀ ∘ f) x))
    (m : ℕ) :
    let g₀ := g.pullback (G t₀ ∘ f) (hΦ.curry_right (x := t₀)) (hD t₀)
    let μ := (riemannianVolume 𝓘D (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (mass ((m : ℝ) • (T ∘L pullbackCLM (G t) (hG t).contDiffOn
      (fun K hK _ ↦ by simpa using (hp t).isCompact_preimage hK) : C))).toReal)
      (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
        (hD t₀) (μ.restrict s) m) X) t₀ := by
  intro g₀ μ
  let g₁ (t : ℝ) := g.pullback (G t ∘ f) (hΦ.curry_right (x := t)) (hD t)
  let P (t : ℝ) : C := (m : ℝ) • (T ∘L pullbackCLM (G t) (hG t).contDiffOn
    (fun K hK _ ↦ by simpa using (hp t).isCompact_preimage hK))
  have hmass (t : ℝ) (hit : InjOn (G t ∘ f) s) : (mass (P t)).toReal =
      (m : ℝ) *
        (riemannianVolume 𝓘D (WithMetric (g₁ t)) (WithMetric.ofWithMetric ⁻¹' s)).toReal := by
    have hP : mass (P t) = ‖(m : ℝ)‖ₑ * mass (T ∘L pullbackCLM (G t) (hG t).contDiffOn
        (fun K hK _ ↦ by simpa using (hp t).isCompact_preimage hK) : C) :=
      mass_smul _
    rw [hP, mass_comp_pullbackCLM_eq_riemannianVolume hs hU hsU hf hT (hG t) (hp t) hit g hg
      hΦ.curry_right (hD t), ENNReal.toReal_mul, Real.eNorm_natCast, ENNReal.toReal_natCast]
  have heq : (fun t ↦ (mass (P t)).toReal) =ᶠ[𝓝 t₀]
      (fun t ↦ (m : ℝ) * ContMDiffRiemannianMetric.relativeVolume g₀ (g₁ t) +
        (mass (P t₀)).toReal) := by
    filter_upwards [g.eventually_forall_notMem_pullback_inner_eq hΦ hD hs.isClosed hΦoff, hi]
      with t ht hit
    have hJ (x : D) (hx : x ∉ s) :
        ContMDiffRiemannianMetric.relativeVolumeDensity g₀ (g₁ t) x = 1 :=
      (g₀.relativeVolumeDensity_congr (g₁ t) rfl (ht x hx)).trans
        (ContMDiffRiemannianMetric.relativeVolumeDensity_self g₀ x)
    rw [g₀.relativeVolume_eq_sub_of_isCompact (g₁ t) hs hJ, hmass t hit, hmass t₀ hi.self_of_nhds,
      MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    change _ = (m : ℝ) * (_ -
      (riemannianVolume 𝓘D (WithMetric (g₁ t₀)) (WithMetric.ofWithMetric ⁻¹' s)).toReal) + _
    ring
  have h := g.hasDerivAt_relativeVolume_pullback_firstVariation_immersionMeasure le_rfl hg hΦ
    hD hX hvel hs (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hΦoff m
  have hC : ContMDiff 𝓘D 𝓘V 1 (G t₀ ∘ f) := hΦ.curry_right.of_le le_self_add
  have hlift := grassmannBundle.continuous_immersionLift 𝓘D 𝓘V (hD t₀) hC
  have hdiv := grassmannBundle.continuous_tangentialDivergence (k := finrank ℝ D) 𝓘V hX
  have hzero (x : D) (hx : x ∉ s) :
      grassmannBundle.tangentialDivergence 𝓘V X (grassmannBundle.immersionLift 𝓘D 𝓘V (hD t₀ x)) =
        0 := by
    have hvel0 : ∀ᶠ y in 𝓝 x, (0 : TangentSpace 𝓘V ((G t₀ ∘ f) y)) = X ((G t₀ ∘ f) y) := by
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [← congrFun hvel y]
      exact (familyVariationField_eq_zero (hΦoff.mono fun t ht ↦ ht y hy)).symm
    exact grassmannBundle.tangentialDivergence_immersionLift_eq_zero_of_eventuallyEq_zero
      𝓘D 𝓘V (hD t₀ x) (hC.mdifferentiableAt one_ne_zero)
      ((hX _).mdifferentiableAt one_ne_zero) hvel0
  change HasDerivAt (fun t ↦ (m : ℝ) * ContMDiffRiemannianMetric.relativeVolume g₀ (g₁ t))
    (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
      (hD t₀) μ m) X) t₀ at h
  rw [grassmannBundle.firstVariation_immersionMeasure 𝓘D 𝓘V (hD t₀) μ m X
    hlift.aemeasurable hdiv.aestronglyMeasurable] at h
  rw [grassmannBundle.firstVariation_immersionMeasure 𝓘D 𝓘V (hD t₀) (μ.restrict s) m X
    hlift.aemeasurable hdiv.aestronglyMeasurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact (h.add_const (mass (P t₀)).toReal).congr_of_eventuallyEq heq

end Distribution
