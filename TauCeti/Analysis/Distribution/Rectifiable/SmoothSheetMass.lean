/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
import TauCeti.Analysis.Distribution.Rectifiable.LipschitzPatch
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff

/-!
# The mass of a deformed smooth Euclidean sheet

Let `f : ℝᵏ → V` be a `C¹` parametrization near a compact parameter patch `s`, and let `T` be
the oriented current of the sheet, acting on a test form `ω` by the pullback integral
`∫ x in s, ω (f x) (Df(x) e₁, …, Df(x) eₖ)`. Push `T` forward by a smooth proper map `G` of
the ambient space. If `G ∘ f` is injective with injective differential on `s`, the result is
integer-rectifiable and its mass is the `k`-dimensional Hausdorff measure of the deformed patch
`(G ∘ f) '' s`, which is also the Riemannian volume of `s` for the metric induced by `G ∘ f`.

For a family `G t` of such deformations fixed outside the patch near `t₀`, the derivative at
`t₀` of the mass of the deformed currents with constant multiplicity `m` is the first variation,
along the velocity field of the family, of the tangent-plane measure obtained by lifting
the induced volume restricted to the patch, with multiplicity `m`. This identifies the first
variation of mass of a smooth current with the first variation of its varifold.

## Main results

* `Distribution.isIntegerRectifiable_comp_pullbackCLM`: the deformed current is
  integer-rectifiable.
* `Distribution.mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure`: its mass is the Hausdorff
  measure of the deformed patch.
* `Distribution.mass_comp_pullbackCLM_eq_riemannianVolume`: its mass is the Riemannian volume of
  the patch for the induced metric.
* `Distribution.hasDerivAt_mass_smul_comp_pullbackCLM_firstVariation`: the derivative of the
  mass of a family of deformed currents is the first variation of the tangent-plane measure.

## References

* H. Federer, *Geometric Measure Theory*, §§3.2.19, 4.1.28.
* L. Simon, *Lectures on Geometric Measure Theory*, §§9, 39.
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

private theorem exists_comp_pullbackCLM_eq
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    ∃ S : C, IsIntegerRectifiable S ∧ mass S = μHE[k] ((G ∘ f) '' s) ∧
      T ∘L pullbackCLM G hG.contDiffOn
        (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) = S := by
  have hC : ContDiffOn ℝ 1 (G ∘ f) U := (hG.of_le (by simp)).comp_contDiffOn hf
  obtain ⟨S, hS, hmass, hSapply⟩ :=
    exists_isIntegerRectifiable_massMeasure_of_contDiffOn (Ω := ⊤) hs hU hsU hC hi hD
  refine ⟨S, hS, ?_, ?_⟩
  · rw [← massMeasure_univ hS.hasLocallyFiniteMass, hmass]
    refine ((MeasurableEmbedding.subtypeVal (⊤ : Opens V).isOpen.measurableSet).comap_apply _
      univ).trans ?_
    simp
  · ext φ
    rw [ContinuousLinearMap.comp_apply, hT, hSapply]
    refine setIntegral_congr_fun hs.measurableSet fun x hx ↦ ?_
    rw [pullbackCLM_apply_of_mem _ (by simp : f x ∈ (⊤ : Opens V)),
      fderiv_comp x (hG.differentiable (by simp) (f x))
        ((hf.contDiffAt (hU.mem_nhds (hsU hx))).differentiableAt one_ne_zero)]
    rfl

/-- The pushforward by a smooth proper map `G` of the oriented current of a compact `C¹` sheet
is integer-rectifiable, if `G ∘ f` is injective with injective differential on the patch. -/
theorem isIntegerRectifiable_comp_pullbackCLM
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    IsIntegerRectifiable (T ∘L pullbackCLM G hG.contDiffOn
      (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) : C) := by
  obtain ⟨S, hS, -, hTS⟩ := exists_comp_pullbackCLM_eq hs hU hsU hf hT hG hp hi hD
  exact hTS ▸ hS

/-- The mass of the pushforward by a smooth proper map `G` of the oriented current of a compact
`C¹` sheet is the Hausdorff measure of the deformed patch, if `G ∘ f` is injective with
injective differential on the patch. -/
theorem mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure
    {f : D → V} {s U : Set D} (hs : IsCompact s) (hU : IsOpen U) (hsU : s ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) {T : C}
    (hT : ∀ φ : 𝓓((⊤ : Opens V), V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : V → V} (hG : ContDiff ℝ ∞ G) (hp : IsProperMap G)
    (hi : InjOn (G ∘ f) s) (hD : ∀ x ∈ s, Injective (fderiv ℝ (G ∘ f) x)) :
    mass (T ∘L pullbackCLM G hG.contDiffOn
      (fun K hK _ ↦ by simpa using hp.isCompact_preimage hK) : C) = μHE[k] ((G ∘ f) '' s) := by
  obtain ⟨S, -, hmass, hTS⟩ := exists_comp_pullbackCLM_eq hs hU hsU hf hT hG hp hi hD
  rw [hTS, hmass]

private theorem euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback
    (g : ContMDiffRiemannianMetric 𝓘V 1 V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {f : D → V} (hf : ContMDiff 𝓘D 𝓘V (1 + 1) f)
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V f x))
    {s : Set D} (hs : MeasurableSet s) (hi : InjOn f s) :
    let g' := g.pullback f hf hD
    μHE[k] (f '' s) =
      riemannianVolume 𝓘D (WithMetric g') (WithMetric.ofWithMetric ⁻¹' s) := by
  intro g'
  let s' : Set (WithMetric g') := WithMetric.ofWithMetric ⁻¹' s
  have hs' : MeasurableSet s' := hs.preimage WithMetric.continuous_ofWithMetric.measurable
  have hi' : InjOn (f ∘ WithMetric.ofWithMetric) s' :=
    hi.comp WithMetric.ofWithMetric_injective.injOn fun _ hx ↦ hx
  have hinner (x : WithMetric g') (v w : TangentSpace 𝓘D x) :
      ⟪mfderiv 𝓘D 𝓘V (f ∘ WithMetric.ofWithMetric) x v,
        mfderiv 𝓘D 𝓘V (f ∘ WithMetric.ofWithMetric) x w⟫_ℝ = ⟪v, w⟫_ℝ := by
    rw [WithMetric.mfderiv_comp_ofWithMetric, WithMetric.inner_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change _ = (g.pullback f hf hD).inner _ _ _
    rw [ContMDiffRiemannianMetric.pullback_inner, hg]
  have hvol := euclideanHausdorffMeasure_image_eq_riemannianVolume_of_inner_mfderiv
    (I := 𝓘D) hs' hi' (fun x _ ↦ hinner x)
  rw [finrank_euclideanSpace_fin, image_comp] at hvol
  have hsurj : Surjective (WithMetric.ofWithMetric : WithMetric g' → D) :=
    fun x ↦ ⟨WithMetric.toWithMetric g' x, rfl⟩
  rwa [hsurj.image_preimage s] at hvol

/-- The mass of the pushforward by a smooth proper map `G` of the oriented current of a compact
`C¹` sheet is the Riemannian volume of the patch for the metric induced by `G ∘ f`, if `G ∘ f` is
an immersion injective on the patch. -/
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
  rw [mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure hs hU hsU hf hT hG hp hi hD',
    euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback g hg hC hD hs.measurableSet hi]

private theorem relativeVolume_eq_sub_of_isCompact
    (g g' : ContMDiffRiemannianMetric 𝓘D 1 D (fun x : D ↦ TangentSpace 𝓘D x))
    {s : Set D} (hs : IsCompact s)
    (hJ : ∀ x ∉ s, ContMDiffRiemannianMetric.relativeVolumeDensity g g' x = 1) :
    ContMDiffRiemannianMetric.relativeVolume g g' =
      (riemannianVolume 𝓘D (WithMetric g') (WithMetric.ofWithMetric ⁻¹' s)).toReal -
        (riemannianVolume 𝓘D (WithMetric g) (WithMetric.ofWithMetric ⁻¹' s)).toReal := by
  let s₀ : Set (WithMetric g) := WithMetric.ofWithMetric ⁻¹' s
  let μ₀ := riemannianVolume 𝓘D (WithMetric g)
  let F (x : WithMetric g) := ContMDiffRiemannianMetric.relativeVolumeDensity g g' x.ofWithMetric
  have hs₀ : IsCompact s₀ := WithMetric.isCompact_preimage_ofWithMetric g |>.mpr hs
  have hF : IntegrableOn F s₀ μ₀ := ContinuousOn.integrableOn_compact hs₀
    ((g.continuous_relativeVolumeDensity g').comp WithMetric.continuous_ofWithMetric).continuousOn
  rw [ContMDiffRiemannianMetric.relativeVolume_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s₀) (fun x hx ↦ sub_eq_zero.mpr
      (hJ x.ofWithMetric hx)), integral_sub hF (integrableOn_const hs₀.measure_lt_top.ne),
    setIntegral_const, smul_eq_mul, mul_one, ← measureReal_def, ← measureReal_def,
    ContMDiffRiemannianMetric.riemannianVolume_real_eq_setIntegral_relativeVolumeDensity g g'
      hs.measurableSet]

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
    (hi : ∀ t, InjOn (G t ∘ f) s)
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
  have hmass (t : ℝ) : (mass (P t)).toReal =
      (m : ℝ) *
        (riemannianVolume 𝓘D (WithMetric (g₁ t)) (WithMetric.ofWithMetric ⁻¹' s)).toReal := by
    have hP : mass (P t) = ‖(m : ℝ)‖ₑ * mass (T ∘L pullbackCLM (G t) (hG t).contDiffOn
        (fun K hK _ ↦ by simpa using (hp t).isCompact_preimage hK) : C) :=
      mass_smul _
    rw [hP, mass_comp_pullbackCLM_eq_riemannianVolume hs hU hsU hf hT (hG t) (hp t) (hi t) g hg
      hΦ.curry_right (hD t), ENNReal.toReal_mul, Real.eNorm_natCast, ENNReal.toReal_natCast]
  have heq : (fun t ↦ (mass (P t)).toReal) =ᶠ[𝓝 t₀]
      (fun t ↦ (m : ℝ) * ContMDiffRiemannianMetric.relativeVolume g₀ (g₁ t) +
        (mass (P t₀)).toReal) := by
    filter_upwards [g.eventually_forall_notMem_pullback_inner_eq hΦ hD hs.isClosed hΦoff]
      with t ht
    have hJ (x : D) (hx : x ∉ s) :
        ContMDiffRiemannianMetric.relativeVolumeDensity g₀ (g₁ t) x = 1 :=
      (g₀.relativeVolumeDensity_congr (g₁ t) rfl (ht x hx)).trans
        (ContMDiffRiemannianMetric.relativeVolumeDensity_self g₀ x)
    rw [relativeVolume_eq_sub_of_isCompact g₀ (g₁ t) hs hJ, hmass, hmass]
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
