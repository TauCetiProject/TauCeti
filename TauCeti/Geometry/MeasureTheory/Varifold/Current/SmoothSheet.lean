/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Distribution.Rectifiable.SmoothSheetMass
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Hausdorff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Volume

/-!
# Riemannian mass and first variation of a smooth sheet current

Let `T` be the oriented current of a sheet `f` over a compact patch `s ⊆ ℝᵏ`, on an open subset
`Ω` of a normed space, and let `G` be a map into a Euclidean space `V`, smooth on `Ω` and proper
from `Ω` to an open set `Ω'`. If `G ∘ f` is a `C¹` immersion of `ℝᵏ`, injective on `s`, the mass of
the pushforward of `T` by `G` is the volume of the part of `s` that `G ∘ f` maps into `Ω'`, for the
metric pulled back by `G ∘ f`.

For a jointly `C²` family of such immersions, injective on the patch at the base time, whose sheet
over the patch lies in `Ω'` at that time and which agree with the base sheet outside the patch near
that time, differentiating the masses gives the first variation of the corresponding patch varifold.

## Main results

* `Distribution.mass_comp_pullbackCLM_eq_riemannianVolume`: the mass of the pushforward as a
  Riemannian volume.
* `Distribution.hasDerivAt_mass_zsmul_comp_pullbackCLM_firstVariation`: the derivative of the mass
  of the pushforwards, with an integer multiplicity `q`, is the first variation of the patch
  varifold with multiplicity `|q|`.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
  TestFunction TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold NNReal Topology

namespace Distribution

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}
  {Ω : Opens E} {Ω' : Opens V}

local notation "D" => EuclideanSpace ℝ (Fin k)
local notation "𝓘D" => 𝓘(ℝ, D)
local notation "𝓘V" => 𝓘(ℝ, V)

private theorem toReal_mass_zsmul (T : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) (q : ℤ) :
    (mass (q • T)).toReal = q.natAbs * (mass T).toReal := by
  rw [← Int.cast_smul_eq_zsmul ℝ, FunLike.coe_smul, mass_smul, ENNReal.toReal_mul, toReal_eNorm,
    Real.norm_eq_abs, Nat.cast_natAbs, Int.cast_abs]

/-- In a `C¹` family of immersions, injectivity on a compact set persists. -/
private theorem eventually_injOn_of_contMDiff {Φ : ℝ → D → V} {t₀ : ℝ} {s : Set D}
    (hs : IsCompact s) (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V 1 (uncurry Φ)) (hi : InjOn (Φ t₀) s)
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V (Φ t₀) x)) : ∀ᶠ t in 𝓝 t₀, InjOn (Φ t) s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦ
  refine eventually_injOn_of_hasStrictFDerivAt (φ := uncurry Φ) hs
    (fun _ _ ↦ hΦ.hasStrictFDerivAt one_ne_zero) (fun x _ ↦ ?_) hi
  rw [← ((hΦ.differentiable one_ne_zero (t₀, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t₀ x)).fderiv]
  exact injective_mfderiv_iff_injective_fderiv.1 (hD x)

variable [FiniteDimensional ℝ V]

/-- The mass of the pushforward by `G` of the oriented current of a sheet `f` over a compact patch
is the volume of the part of the patch that `G ∘ f` maps into `Ω'`, for the pullback of the
Euclidean metric `g` of `V`, bundled as a `C^n` metric, provided `G ∘ f` is a `C^(n+1)` immersion on
all of `ℝᵏ` and injective on the patch. -/
theorem mass_comp_pullbackCLM_eq_riemannianVolume
    {f : D → E} {s : Set D} (hs : IsCompact s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hfΩ : MapsTo f s Ω) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {G : E → V} {hG : ContDiffOn ℝ (⊤ : ℕ∞) G Ω}
    {hGp : ∀ K : Set V, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ G ⁻¹' K)}
    (hi : InjOn (G ∘ f) s) {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    (hC : ContMDiff 𝓘D 𝓘V (n + 1) (G ∘ f))
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V (G ∘ f) x)) :
    mass (T ∘L pullbackCLM G hG hGp) =
      riemannianVolume 𝓘D (WithMetric (g.pullback (G ∘ f) hC hD))
        (WithMetric.ofWithMetric ⁻¹' (s ∩ (G ∘ f) ⁻¹' Ω')) := by
  borelize V
  have hC₁ : ContDiff ℝ 1 (G ∘ f) := (contMDiff_iff_contDiff.1 hC).of_le le_add_self
  rw [mass_comp_pullbackCLM_eq_euclideanHausdorffMeasure hs isOpen_univ (subset_univ s) hf hfΩ hT
    hC₁.contDiffOn hi fun x _ ↦ injective_mfderiv_iff_injective_fderiv.1 (hD x),
    ← image_inter_preimage]
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback g hg hC hD
      (hs.measurableSet.inter (Ω'.isOpen.preimage hC.continuous).measurableSet)
      (hi.mono inter_subset_left)

/-- **First variation of mass of a smooth sheet.** Let `T` be the oriented current of a sheet `f`
over a compact patch, and `G t` a family of maps, smooth on `Ω` and proper from `Ω` to `Ω'`, such
that the sheets `G t ∘ f` form a jointly `C²` family of immersions, fixed outside the patch near
`t₀`. Suppose that `G t₀ ∘ f` is injective on the patch and maps it into `Ω'`. Then the derivative
at `t₀` of the mass of the pushforwards of `T` by `G t`, with constant integer multiplicity `q`, is
the first variation of the tangent-plane measure of the patch of `G t₀ ∘ f` over `s`, with
multiplicity `|q|`, along a `C¹` field `X` extending the velocity of the family. -/
theorem hasDerivAt_mass_zsmul_comp_pullbackCLM_firstVariation
    {f : D → E} {s : Set D} (hs : IsCompact s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hfΩ : MapsTo f s Ω) {T : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hn : 1 ≤ n) (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {G : ℝ → E → V} {t₀ : ℝ} {hG : ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (G t) Ω}
    {hGp : ∀ t, ∀ K : Set V, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set E) ∩ G t ⁻¹' K)}
    (hGΩ' : MapsTo (G t₀ ∘ f) s Ω') (hi : InjOn (G t₀ ∘ f) s)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V (n + 1) (uncurry fun t ↦ G t ∘ f))
    (hD : ∀ t x, Injective (mfderiv 𝓘D 𝓘V (G t ∘ f) x))
    (hΦoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, (G t ∘ f) x = (G t₀ ∘ f) x)
    {X : (y : V) → TangentSpace 𝓘V y}
    (hX : ContMDiff 𝓘V (𝓘V).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘V V)))
    (hvel : familyVariationField 𝓘V (fun t ↦ G t ∘ f) t₀ = fun x ↦ X ((G t₀ ∘ f) x))
    (q : ℤ) :
    let g₀ := g.pullback (G t₀ ∘ f) (hΦ.curry_right (x := t₀)) (hD t₀)
    let μ := (riemannianVolume 𝓘D (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (mass (q • (T ∘L pullbackCLM (G t) (hG t) (hGp t)))).toReal)
      (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
        (hD t₀) (μ.restrict s) q.natAbs) X) t₀ := by
  intro g₀ μ
  let g₁ (t : ℝ) := g.pullback (G t ∘ f) (hΦ.curry_right (x := t)) (hD t)
  let M (t : ℝ) : ℝ := (mass (q • (T ∘L pullbackCLM (G t) (hG t) (hGp t)))).toReal
  have hC : ContMDiff 𝓘D 𝓘V 1 (G t₀ ∘ f) := hΦ.curry_right.of_le (hn.trans le_self_add)
  -- Near `t₀` the sheet over the patch is injective and stays in `Ω'`, so its mass is its volume.
  have hmass (t : ℝ) (hit : InjOn (G t ∘ f) s) (htΩ : MapsTo (G t ∘ f) s Ω') :
      M t = q.natAbs * (riemannianVolume 𝓘D (WithMetric (g₁ t))).real
        (WithMetric.ofWithMetric ⁻¹' s) := by
    dsimp only [M, g₁]
    rw [toReal_mass_zsmul, mass_comp_pullbackCLM_eq_riemannianVolume hs hf hfΩ hT hit g hg
      hΦ.curry_right (hD t), inter_eq_left.2 htΩ, measureReal_def]
  have hΩ' : ∀ᶠ t in 𝓝 t₀, MapsTo (G t ∘ f) s Ω' :=
    hs.eventually_forall_of_forall_eventually fun x hx ↦
      hΦ.continuous.continuousAt.preimage_mem_nhds (Ω'.isOpen.mem_nhds (hGΩ' hx))
  have heq : M =ᶠ[𝓝 t₀]
      fun t ↦ q.natAbs * ContMDiffRiemannianMetric.relativeVolume g₀ (g₁ t) + M t₀ := by
    filter_upwards [g.eventually_forall_notMem_pullback_inner_eq hΦ hD hs.isClosed hΦoff,
      eventually_injOn_of_contMDiff hs (hΦ.of_le (hn.trans le_self_add)) hi (hD t₀), hΩ']
      with t ht hit htΩ
    rw [g₀.relativeVolume_eq_sub_of_isCompact (g₁ t) hs fun x hx ↦
        (g₀.relativeVolumeDensity_congr (g₁ t) rfl (ht x hx)).trans
          (ContMDiffRiemannianMetric.relativeVolumeDensity_self g₀ x),
      hmass t hit htΩ, hmass t₀ hi hGΩ']
    dsimp only [g₀, g₁]
    ring
  have h := g.hasDerivAt_relativeVolume_pullback_firstVariation_immersionMeasure hn hg hΦ
    hD hX hvel hs (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hΦoff q.natAbs
  have hlift := grassmannBundle.continuous_immersionLift 𝓘D 𝓘V (hD t₀) hC
  have hdiv := grassmannBundle.continuous_tangentialDivergence (k := finrank ℝ D) 𝓘V hX
  dsimp only at h
  rw [grassmannBundle.firstVariation_immersionMeasure 𝓘D 𝓘V (hD t₀) _ q.natAbs X
    hlift.aemeasurable hdiv.aestronglyMeasurable] at h
  -- Off the patch the family is stationary, so the tangential divergence vanishes there.
  rw [grassmannBundle.firstVariation_immersionMeasure 𝓘D 𝓘V (hD t₀) (μ.restrict s) q.natAbs X
    hlift.aemeasurable hdiv.aestronglyMeasurable,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      grassmannBundle.tangentialDivergence_immersionLift_eq_zero_of_notMem 𝓘D 𝓘V
        (Φ := fun t ↦ G t ∘ f) (hD t₀ x) ((hX _).mdifferentiableAt one_ne_zero)
        (.of_forall (congrFun hvel)) hs.isClosed hΦoff hx]
  exact (h.add_const (M t₀)).congr_of_eventuallyEq heq

end Distribution
