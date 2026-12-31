/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.Basic
public import TauCeti.RepresentationTheory.Compact.Convolution
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Algebra.StoneWeierstrass
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic

/-!
# Densities on a compact subgroup as distributions

Let `K` be a compact subgroup of a real Lie group `G`, with normalized Haar measure `dk`. A
continuous function `a` on `K` defines the distribution `a · dk : f ↦ ∫ a(k) f(k) dk` on `G`. It is
supported on `K`, and its convolution with the point mass at an element of `K` is the density of a
translate of `a`.

## Main definitions

* `TauCeti.CompactlySupportedDistribution.haarDensity`: the distribution `a · dk`, linearly in `a`.

## Main results

* `TauCeti.CompactlySupportedDistribution.haarDensity_mem_supportedOn`: it is supported on `K`.
* `TauCeti.CompactlySupportedDistribution.haarDensity_injective`: it determines `a`.
* `TauCeti.CompactlySupportedDistribution.delta_mul_haarDensity`,
  `TauCeti.CompactlySupportedDistribution.haarDensity_mul_delta`: its translates by elements of `K`.
* `TauCeti.CompactlySupportedDistribution.haarDensity_mul_apply`,
  `TauCeti.CompactlySupportedDistribution.mul_haarDensity_apply`: convolution with a density
  averages the translates of a distribution.
* `TauCeti.CompactlySupportedDistribution.haarDensity_mul_haarDensity`: densities multiply by
  convolution on `K`.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff LieGroup Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.CompactlySupportedDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [FiniteDimensional ℝ E] {K : Subgroup G}

/-- The restriction of smooth functions to `K`. -/
private def restrict : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ →L[ℂ] C(K, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨Subtype.val, continuous_subtypeVal⟩ ∘L ContMDiffMap.toContinuousMapCLM

private theorem restrict_apply (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (k : K) : restrict f k = f k :=
  ContMDiffMap.toContinuousMapCLM_apply f k

variable [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
/-- The distribution `a · dk` of a continuous density `a` on the compact subgroup `K`, with respect
to the normalized Haar measure: `f ↦ ∫ a(k) f(k) dk`. -/
def haarDensity : C(K, ℂ) →ₗ[ℂ] CompactlySupportedDistribution I G where
  toFun a := .toConv (haarAverage K ∘L ContinuousLinearMap.mul ℂ C(K, ℂ) a ∘L restrict)
  map_add' a b := by ext f; simp
  map_smul' c a := by ext f; simp

private theorem haarDensity_eq_haarAverage (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    haarDensity I K a f = haarAverage K (𝕜 := ℂ) (a * restrict f) :=
  rfl

/-- The value of the density `a · dk` on `f` is `∫ a(k) f(k) dk`. -/
@[simp]
theorem haarDensity_apply (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    haarDensity I K a f = ∫ k : K, a k * f k ∂haarProb K := by
  simp [haarDensity_eq_haarAverage, haarAverage_apply, restrict_apply]

/-- The density `a · dk` is supported on `K`. -/
theorem haarDensity_mem_supportedOn (a : C(K, ℂ)) :
    haarDensity I K a ∈ supportedOn (K : Set G) := by
  refine mem_supportedOn_iff.2 fun f hf ↦ ?_
  have h (k : K) : f k = 0 := image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ hf h k.property
  simp [h]

/-- **A continuous density `a` is determined by the distribution `a · dk`.** -/
theorem haarDensity_injective : Function.Injective (haarDensity I K) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The functional `b ↦ ∫ a(k) b(k) dk` vanishes on the restrictions of smooth functions, and these
  -- are dense.
  let L : C(K, ℂ) →L[ℂ] ℂ := haarAverage K ∘L ContinuousLinearMap.mul ℂ C(K, ℂ) a
  have hL (b : C(K, ℂ)) : L b = ∫ k, a k * b k ∂haarProb K := by simp [L, haarAverage_apply]
  have hzero (b : C(K, ℂ)) : L b = 0 := by
    have : b ∈ closure {b : C(K, ℂ) | L b = 0} := Metric.mem_closure_iff.2 fun ε hε ↦ by
      obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_norm_sub_lt (I := I) (K := (K : Set G)) b hε
      refine ⟨restrict f, by simpa [hL, restrict_apply] using congr($ha f), ?_⟩
      exact (ContinuousMap.dist_lt_iff hε).2 fun k ↦ by
        simpa [dist_eq_norm, restrict_apply] using hf k
    rwa [(isClosed_eq L.continuous continuous_const).closure_eq] at this
  -- At `b = conj a` it is the integral of `|a|²`.
  have h := hzero (star a)
  simp only [hL, ContinuousMap.star_apply, RCLike.star_def, RCLike.mul_conj] at h
  rw [integral_congr_ae (g := fun k ↦ ((‖a k‖ ^ 2 : ℝ) : ℂ)) (.of_forall fun k ↦ by simp),
    integral_complex_ofReal, Complex.ofReal_eq_zero] at h
  ext k
  by_contra hk
  have hc : Continuous fun k ↦ ‖a k‖ ^ 2 := by fun_prop
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (μ := haarProb K) (x := k)
    (.of_compactSpace _) (fun _ ↦ by positivity) (by simpa using hk)).ne' h

section Translation

variable [SigmaCompactSpace G]

/-- Convolving a density on the left with `δ_k` translates its argument on the left by `k⁻¹`. -/
theorem delta_mul_haarDensity (k : K) (a : C(K, ℂ)) :
    delta (k : G) * haarDensity I K a = haarDensity I K (a.comp (ContinuousMap.mulLeft k⁻¹)) := by
  ext f
  rw [delta_mul_apply, haarDensity_eq_haarAverage, haarDensity_eq_haarAverage,
    ← haarAverage_comp_mulLeft K _ k⁻¹]
  congr 1
  ext
  simp [restrict_apply]

/-- Convolving a density on the right with `δ_k` translates its argument on the right by `k⁻¹`. -/
theorem haarDensity_mul_delta (a : C(K, ℂ)) (k : K) :
    haarDensity I K a * delta (k : G) = haarDensity I K (a.comp (ContinuousMap.mulRight k⁻¹)) := by
  ext f
  rw [mul_delta_apply, haarDensity_eq_haarAverage, haarDensity_eq_haarAverage,
    ← haarAverage_comp_mulRight K _ k⁻¹]
  congr 1
  ext
  simp [restrict_apply]

/-- Convolving a distribution on the left with a density averages its left translates:
`((a · dk) * T) f = ∫ a(k) (δ_k * T) f dk`. -/
theorem haarDensity_mul_apply (a : C(K, ℂ)) (T : CompactlySupportedDistribution I G)
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (haarDensity I K a * T) f = ∫ k : K,
      a k * (delta (k : G) * T : CompactlySupportedDistribution I G) f ∂haarProb K := by
  simp

/-- Convolving a distribution on the right with a density averages its right translates:
`(T * (a · dk)) f = ∫ a(k) (T * δ_k) f dk`. -/
theorem mul_haarDensity_apply (T : CompactlySupportedDistribution I G) (a : C(K, ℂ))
    (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    (T * haarDensity I K a) f = ∫ k : K,
      a k * (T * delta (k : G) : CompactlySupportedDistribution I G) f ∂haarProb K := by
  let _ : UniformSpace C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯ := ContMDiffMap.completeSpace_manifoldWeakWhitney
  have hR : Continuous fun g : G ↦ f.comp (𝑹 I g) :=
    ContMDiff.continuous_manifoldWeakWhitney
      (f.contMDiff.comp ((contMDiff_mul I ∞).comp (contMDiff_snd.prodMk contMDiff_fst)))
  -- The right translates `a(k) f(· k)` form a continuous family of smooth functions, whose integral
  -- is `(a · dk) · f`. The functional `T` commutes with the integral.
  let F : C(K, C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :=
    ⟨fun k ↦ a k • f.comp (𝑹 I (k : G)), a.continuous.smul (hR.comp continuous_subtypeVal)⟩
  have hF : convolutionOperator (haarDensity I K a) f = F.compactIntegral (haarProb K) := by
    ext x
    rw [← ContMDiffMap.evalCLM_apply x (F.compactIntegral _),
      ContinuousLinearMap.apply_compactIntegral]
    simp [F]
  rw [mul_apply, hF]
  refine (T.ofConv.apply_compactIntegral F).trans ?_
  simp [F]

/-- **The densities on `K` multiply by convolution on `K`.** -/
theorem haarDensity_mul_haarDensity (a b : C(K, ℂ)) :
    haarDensity I K a * haarDensity I K b =
      haarDensity I K (convolutionCLM a (ContinuousMap.toLp 2 (haarProb K) ℂ b)) := by
  ext f
  simpa using (integral_convolutionCLM_toLp_smul a b
    (f.contMDiff.continuous.comp continuous_subtypeVal)).symm

end Translation

end TauCeti.CompactlySupportedDistribution
