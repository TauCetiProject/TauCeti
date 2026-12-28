/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.ImmersedSheet
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.LocalInjectivity
import TauCeti.Analysis.Distribution.Rectifiable.SmoothSheetMass
import TauCeti.Geometry.Manifold.Immersion.Family
import TauCeti.Geometry.Manifold.IsManifold.Basic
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

For a jointly `C²` family whose base sheet is an immersion, injective on the patch, and maps the
patch into `Ω'`, differentiating the masses gives the first variation of the corresponding patch
varifold when the family agrees with the base sheet outside the patch near the base time.

## Main results

* `Distribution.mass_eq_riemannianVolume_of_smoothSheet`: the mass of a sheet current as a
  Riemannian volume.
* `Distribution.hasDerivAt_mass_zsmul_of_smoothSheet_firstVariation`: the first variation of
  mass for a smooth family of sheets with fixed integer multiplicity.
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

variable [FiniteDimensional ℝ V]

/-- The mass of the current of an injective compact patch of a smooth immersed sheet equals
its volume for the pulled-back Euclidean metric, restricted to the part of the patch mapped
into `Ω'`. -/
theorem mass_eq_riemannianVolume_of_smoothSheet
    {f : D → V} {s : Set D} (hs : IsCompact s)
    {T : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : ∀ φ : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ),
      T φ = ∫ x in s, φ (f x) (fderiv ℝ f x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    (hi : InjOn f s) {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    (hC : ContMDiff 𝓘D 𝓘V (n + 1) f)
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V f x)) :
    mass T = riemannianVolume 𝓘D (WithMetric (g.pullback f hC hD))
      (WithMetric.ofWithMetric ⁻¹' (s ∩ f ⁻¹' Ω')) := by
  borelize V
  have hC₁ : ContDiff ℝ 1 f := (contMDiff_iff_contDiff.1 hC).of_le le_add_self
  rw [mass_eq_euclideanHausdorffMeasure_of_contDiffOn hs isOpen_univ (subset_univ s)
    hC₁.contDiffOn hi (fun x _ ↦ injective_mfderiv_iff_injective_fderiv.1 (hD x)) hT,
    ← image_inter_preimage]
  simpa only [finrank_euclideanSpace_fin] using
    euclideanHausdorffMeasure_image_eq_riemannianVolume_pullback g hg hC hD
      (hs.measurableSet.inter (Ω'.isOpen.preimage hC.continuous).measurableSet)
      (hi.mono inter_subset_left)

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
        (WithMetric.ofWithMetric ⁻¹' (s ∩ (G ∘ f) ⁻¹' Ω')) :=
  mass_eq_riemannianVolume_of_smoothSheet hs (comp_pullbackCLM_apply_eq_integral
    (ae_restrict_of_forall_mem hs.measurableSet hf)
    (ae_restrict_of_forall_mem hs.measurableSet hfΩ) hT) hi g hg hC hD

private theorem hasDerivAt_mass_zsmul_of_smoothSheet_firstVariation_of_forall_injective
    {s : Set D} (hs : IsCompact s) {Φ : ℝ → D → V}
    {S : ℝ → 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hS : ∀ t (φ : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ)),
      S t φ = ∫ x in s, φ (Φ t x) (fderiv ℝ (Φ t) x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hn : 1 ≤ n) (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {t₀ : ℝ}
    (hΦΩ' : MapsTo (Φ t₀) s Ω') (hi : InjOn (Φ t₀) s)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V (n + 1) (uncurry Φ))
    (hD : ∀ t x, Injective (mfderiv 𝓘D 𝓘V (Φ t) x))
    (hΦoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, Φ t x = Φ t₀ x)
    {X : (y : V) → TangentSpace 𝓘V y}
    (hX : ContMDiff 𝓘V (𝓘V).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘V V)))
    (hvel : familyVariationField 𝓘V Φ t₀ = fun x ↦ X (Φ t₀ x))
    (q : ℤ) :
    let g₀ := g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hD t₀)
    let μ := (riemannianVolume 𝓘D (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (mass (q • S t)).toReal)
      (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
        (hD t₀) (μ.restrict s) q.natAbs) X) t₀ := by
  intro g₀ μ
  let g₁ (t : ℝ) := g.pullback (Φ t) (hΦ.curry_right (x := t)) (hD t)
  let M (t : ℝ) : ℝ := (mass (q • S t)).toReal
  have hC : ContMDiff 𝓘D 𝓘V 1 (Φ t₀) := hΦ.curry_right.of_le (hn.trans le_self_add)
  -- Near `t₀` the sheet over the patch is injective and stays in `Ω'`, so its mass is its volume.
  have hmass (t : ℝ) (hit : InjOn (Φ t) s) (htΩ : MapsTo (Φ t) s Ω') :
      M t = q.natAbs * (riemannianVolume 𝓘D (WithMetric (g₁ t))).real
        (WithMetric.ofWithMetric ⁻¹' s) := by
    dsimp only [M, g₁]
    rw [← Int.cast_smul_eq_zsmul ℝ, FunLike.coe_smul, Int.cast_smul_eq_zsmul ℝ,
      mass_zsmul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      mass_eq_riemannianVolume_of_smoothSheet hs (hS t) hit g hg hΦ.curry_right (hD t),
      inter_eq_left.2 htΩ, measureReal_def]
  have hΩ' : ∀ᶠ t in 𝓝 t₀, MapsTo (Φ t) s Ω' :=
    hs.eventually_forall_of_forall_eventually fun x hx ↦
      hΦ.continuous.continuousAt.preimage_mem_nhds (Ω'.isOpen.mem_nhds (hΦΩ' hx))
  have hΦdiff : ContDiff ℝ 1 (uncurry Φ) := by
    have h := hΦ.of_le (hn.trans le_self_add : 1 ≤ n + 1)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  have hinj : ∀ᶠ t in 𝓝 t₀, InjOn (Φ t) s :=
    hs.eventually_injOn_of_contDiffAt (fun _ _ ↦ hΦdiff.contDiffAt) one_ne_zero hi
      (fun x _ ↦ injective_mfderiv_iff_injective_fderiv.1 (hD t₀ x))
  have heq : M =ᶠ[𝓝 t₀]
      fun t ↦ q.natAbs * ContMDiffRiemannianMetric.relativeVolume g₀ (g₁ t) + M t₀ := by
    filter_upwards [g.eventually_forall_notMem_pullback_inner_eq hΦ hD hs.isClosed hΦoff,
      hinj, hΩ']
      with t ht hit htΩ
    rw [g₀.relativeVolume_eq_sub_of_isCompact (g₁ t) hs fun x hx ↦
        (g₀.relativeVolumeDensity_congr (g₁ t) rfl (ht x hx)).trans
          (ContMDiffRiemannianMetric.relativeVolumeDensity_self g₀ x),
      hmass t hit htΩ, hmass t₀ hi hΦΩ']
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
        (Φ := Φ) (hD t₀ x) ((hX _).mdifferentiableAt one_ne_zero)
        (.of_forall (congrFun hvel)) hs.isClosed hΦoff hx]
  exact (h.add_const (M t₀)).congr_of_eventuallyEq heq

private theorem exists_contDiff_two_mapsTo_nhds_eventuallyEq_id {t₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 t₀) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ 2 ρ ∧ MapsTo ρ univ U ∧ ρ =ᶠ[𝓝 t₀] id := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let b : ContDiffBump t₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ (t : ℝ) := t₀ + b t * (t - t₀)
  refine ⟨ρ, contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro t _
    apply hball
    by_cases ht : t ∈ ball t₀ r
    · rw [mem_ball, Real.dist_eq, show ρ t - t₀ = b t * (t - t₀) by dsimp [ρ]; ring,
        abs_mul, abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by
        simpa only [mem_ball, Real.dist_eq] using ht)
    · have hzero := b.zero_of_le_dist (not_lt.1 (mt mem_ball.2 ht))
      simpa only [ρ, hzero, zero_mul, add_zero] using mem_ball_self hr
  · filter_upwards [b.eventuallyEq_one] with t ht
    simp only [ρ, ht, Pi.one_apply, one_mul, id_eq, add_sub_cancel]

private theorem map_riemannianVolume_eq_of_inner_eq {n m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric 𝓘D n D (fun x : D ↦ TangentSpace 𝓘D x))
    (g' : ContMDiffRiemannianMetric 𝓘D m D (fun x : D ↦ TangentSpace 𝓘D x))
    (h : ∀ x, g.inner x = g'.inner x) :
    (riemannianVolume 𝓘D (WithMetric g)).map WithMetric.ofWithMetric =
      (riemannianVolume 𝓘D (WithMetric g')).map WithMetric.ofWithMetric := by
  ext A hA
  have hJ (x : D) : g'.relativeVolumeDensity g x = 1 :=
    (g'.relativeVolumeDensity_congr g rfl (h x)).trans (g'.relativeVolumeDensity_self x)
  rw [Measure.map_apply WithMetric.continuous_ofWithMetric.measurable hA,
    Measure.map_apply WithMetric.continuous_ofWithMetric.measurable hA,
    g'.riemannianVolume_eq_setLIntegral_relativeVolumeDensity g A]
  simp only [hJ, ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- For a jointly smooth family whose base sheet is an immersion, the derivative of the mass
with integer multiplicity `q` is the first variation of the base sheet with multiplicity `|q|`. -/
theorem hasDerivAt_mass_zsmul_of_smoothSheet_firstVariation
    {s : Set D} (hs : IsCompact s) {Φ : ℝ → D → V}
    {S : ℝ → 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hS : ∀ t (φ : 𝓓(Ω', V [⋀^Fin k]→L[ℝ] ℝ)),
      S t φ = ∫ x in s, φ (Φ t x) (fderiv ℝ (Φ t) x ∘ EuclideanSpace.basisFun (Fin k) ℝ))
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric 𝓘V n V (fun y : V ↦ TangentSpace 𝓘V y))
    (hn : 1 ≤ n) (hg : ∀ y (v w : TangentSpace 𝓘V y), g.inner y v w = ⟪v, w⟫_ℝ)
    {t₀ : ℝ}
    (hΦΩ' : MapsTo (Φ t₀) s Ω') (hi : InjOn (Φ t₀) s)
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V (n + 1) (uncurry Φ))
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V (Φ t₀) x))
    (hΦoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, Φ t x = Φ t₀ x)
    {X : (y : V) → TangentSpace 𝓘V y}
    (hX : ContMDiff 𝓘V (𝓘V).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘V V)))
    (hvel : familyVariationField 𝓘V Φ t₀ = fun x ↦ X (Φ t₀ x))
    (q : ℤ) :
    let g₀ := g.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) hD
    let μ := (riemannianVolume 𝓘D (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (mass (q • S t)).toReal)
      (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
        hD (μ.restrict s) q.natAbs) X) t₀ := by
  have hDnear := eventually_forall_injective_mfderiv_of_isCompact_of_eventually_eq
    (F := Φ) (fun x _ ↦ hΦ (t₀, x)) (hn.trans le_self_add)
    hD hs hs.isClosed hΦoff
  obtain ⟨ρ, hρ, hρU, hρeq⟩ := exists_contDiff_two_mapsTo_nhds_eventuallyEq_id hDnear
  have hρ₀ : ρ t₀ = t₀ := hρeq.self_of_nhds
  have hΦ₂ := hΦ.of_le (add_le_add_left hn 1)
  have hΦρ : ContMDiff (𝓘(ℝ).prod 𝓘D) 𝓘V ((1 : ℕ∞ω) + 1) (uncurry fun t ↦ Φ (ρ t)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at hΦ₂ ⊢
    exact hΦ₂.comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)
  have hDρ (t : ℝ) : ∀ x, Injective (mfderiv 𝓘D 𝓘V (Φ (ρ t)) x) := hρU (mem_univ t)
  have hΦρoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, Φ (ρ t) x = Φ (ρ t₀) x := by
    filter_upwards [hρeq, hΦoff] with t ht htΦ
    simpa only [ht, id_eq, hρ₀] using htΦ
  have hvelρ : familyVariationField 𝓘V (fun t ↦ Φ (ρ t)) t₀ = fun x ↦ X (Φ (ρ t₀) x) := by
    funext x
    have heq : (fun t ↦ Φ (ρ t) x) =ᶠ[𝓝 t₀] fun t ↦ Φ t x :=
      hρeq.mono fun t ht ↦ congrArg (fun u ↦ Φ u x) ht
    have hv := congrFun hvel x
    simp only [familyVariationField_apply, curveVelocity_apply] at hv ⊢
    rw [heq.mfderiv_eq]
    change tangentSpaceCast 𝓘V (Φ t₀ x) (Φ (ρ t₀) x)
      (mfderiv 𝓘(ℝ) 𝓘V (fun t ↦ Φ t x) t₀ (1 : ℝ)) = _
    have hcast (a : ℝ) (ha : a = t₀) :
        tangentSpaceCast 𝓘V (Φ t₀ x) (Φ a x) (X (Φ t₀ x)) = X (Φ a x) := by
      subst a
      exact tangentSpaceCast_self _
    exact (congrArg (tangentSpaceCast 𝓘V (Φ t₀ x) (Φ (ρ t₀) x)) hv).trans (hcast (ρ t₀) hρ₀)
  have h := hasDerivAt_mass_zsmul_of_smoothSheet_firstVariation_of_forall_injective
    (S := S ∘ ρ) hs (fun t ↦ hS (ρ t)) (g.ofLE hn) le_rfl
    (by simpa only [ContMDiffRiemannianMetric.ofLE_inner] using hg)
    (by simpa only [hρ₀] using hΦΩ') (by simpa only [hρ₀] using hi) hΦρ hDρ hΦρoff hX hvelρ q
  have hmass : (fun t ↦ (mass (q • S t)).toReal) =ᶠ[𝓝 t₀]
      fun t ↦ (mass (q • (S ∘ ρ) t)).toReal :=
    hρeq.mono fun _ ht ↦ congrArg (fun u ↦ (mass (q • S u)).toReal) ht.symm
  intro g₀ μ
  refine (h.congr_of_eventuallyEq hmass).congr_deriv ?_
  have hbase (a : ℝ) (ha : a = t₀) (hCa : ContMDiff 𝓘D 𝓘V ((1 : ℕ∞ω) + 1) (Φ a))
      (hDa : ∀ x, Injective (mfderiv 𝓘D 𝓘V (Φ a) x)) :
      let gₐ := (g.ofLE hn).pullback (Φ a) hCa hDa
      let μₐ := (riemannianVolume 𝓘D (WithMetric gₐ)).map WithMetric.ofWithMetric
      grassmannBundle.immersionMeasure 𝓘D 𝓘V hDa (μₐ.restrict s) q.natAbs =
        grassmannBundle.immersionMeasure 𝓘D 𝓘V hD (μ.restrict s) q.natAbs := by
    subst a
    intro gₐ μₐ
    have hμ : μₐ = μ := map_riemannianVolume_eq_of_inner_eq gₐ g₀ fun x ↦ by
      ext v w
      simp only [gₐ, g₀, ContMDiffRiemannianMetric.pullback_inner,
        ContMDiffRiemannianMetric.ofLE_inner]
    rw [hμ]
  rw [hbase (ρ t₀) hρ₀ hΦρ.curry_right (hDρ t₀)]

/-- **First variation of mass of a smooth sheet.** Let `T` be the oriented current of a sheet `f`
over a compact patch, and `G t` a family of maps, smooth on `Ω` and proper from `Ω` to `Ω'`, such
that the sheets `G t ∘ f` form a jointly `C²` family fixed outside the patch near `t₀`. Suppose that
`G t₀ ∘ f` is an immersion, is injective on the patch, and maps it into `Ω'`. Then the derivative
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
    (hD : ∀ x, Injective (mfderiv 𝓘D 𝓘V (G t₀ ∘ f) x))
    (hΦoff : ∀ᶠ t in 𝓝 t₀, ∀ x ∉ s, (G t ∘ f) x = (G t₀ ∘ f) x)
    {X : (y : V) → TangentSpace 𝓘V y}
    (hX : ContMDiff 𝓘V (𝓘V).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘V V)))
    (hvel : familyVariationField 𝓘V (fun t ↦ G t ∘ f) t₀ = fun x ↦ X ((G t₀ ∘ f) x))
    (q : ℤ) :
    let g₀ := g.pullback (G t₀ ∘ f) (hΦ.curry_right (x := t₀)) hD
    let μ := (riemannianVolume 𝓘D (WithMetric g₀)).map WithMetric.ofWithMetric
    HasDerivAt (fun t ↦ (mass (q • (T ∘L pullbackCLM (G t) (hG t) (hGp t)))).toReal)
      (grassmannBundle.firstVariation 𝓘V (grassmannBundle.immersionMeasure 𝓘D 𝓘V
        hD (μ.restrict s) q.natAbs) X) t₀ :=
  hasDerivAt_mass_zsmul_of_smoothSheet_firstVariation hs (fun t ↦
    comp_pullbackCLM_apply_eq_integral (hΦ := hG t) (hΦp := hGp t)
      (ae_restrict_of_forall_mem hs.measurableSet hf)
      (ae_restrict_of_forall_mem hs.measurableSet hfΩ) hT) g hn hg hGΩ' hi hΦ hD hΦoff hX hvel q

end Distribution
