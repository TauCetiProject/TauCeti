/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.Basic
public import TauCeti.RepresentationTheory.Compact.Convolution
public import TauCeti.RepresentationTheory.Continuous.Representative
public import TauCeti.RepresentationTheory.GFinite
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic
import TauCeti.RepresentationTheory.Continuous.GFinite.Representative

/-!
# Densities on a compact subgroup as distributions

Let `K` be a compact subgroup of a real Lie group `G`, with normalized Haar measure `dk`. A
continuous function `a` on `K` defines the distribution `a · dk : f ↦ ∫ a(k) f(k) dk` on `G`. It is
supported on `K`, and its convolution with the point mass at an element of `K` is the density of a
translate of `a`.

A distribution `T` which is finite under right translation by `K` is fixed by such a density:
`T * (a · dk) = T` for a representative function `a` of `K`. The distributions `T * (a · dk)` lie in
the finite-dimensional span of the right translates of `T`, so it is enough that a function `f`
killed by all of them is killed by `T`. The function `F(k) = (T * δ_k) f` on `K` is representative,
and taking `a` to be its complex conjugate gives `∫ |F|² = 0`. The same argument works on the left.

## Main definitions

* `TauCeti.CompactlySupportedDistribution.haarDensity`: the distribution `a · dk`, linearly in `a`.

## Main results

* `TauCeti.CompactlySupportedDistribution.haarDensity_mem_supportedOn`: it is supported on `K`.
* `TauCeti.CompactlySupportedDistribution.delta_mul_haarDensity`,
  `TauCeti.CompactlySupportedDistribution.haarDensity_mul_delta`: its translates by elements of `K`.
* `TauCeti.CompactlySupportedDistribution.haarDensity_mul_apply`,
  `TauCeti.CompactlySupportedDistribution.mul_haarDensity_apply`: convolution with a density
  averages the translates of a distribution.
* `TauCeti.CompactlySupportedDistribution.haarDensity_mul_haarDensity`: densities multiply by
  convolution on `K`.
* `TauCeti.CompactlySupportedDistribution.exists_haarDensity_mul_eq_self`,
  `TauCeti.CompactlySupportedDistribution.exists_mul_haarDensity_eq_self`: a distribution finite
  under left or right translation by `K` is fixed by a representative density on that side.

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

/-- The common step for the two sides. Let the operators `σ k`, for `k ∈ K`, act on distributions
such that `k ↦ (σ k S) f` is continuous, and let the `σ k T` span a finite-dimensional space. If the
functions `F k = (σ k T) f` are representative, then `T` is the average of the `σ k T` against some
representative function: the averages form a finite-dimensional space, and a function `f` killed by
all of them satisfies `∫ |F|² = 0`, so it is killed by `T`. -/
private theorem exists_average_eq_self
    {σ : K → CompactlySupportedDistribution I G →ₗ[ℂ] CompactlySupportedDistribution I G}
    (hσ : ∀ (S : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯),
      Continuous fun k ↦ σ k S f)
    {T : CompactlySupportedDistribution I G} (h1 : σ 1 T = T)
    (hT : (Submodule.span ℂ (range fun k ↦ σ k T)).FG)
    (hrep : ∀ (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (Φ : CompactlySupportedDistribution I G →ₗ[ℂ] C(K, ℂ)),
      (∀ S k, Φ S k = σ k S f) → Φ T ∈ representativeSubmodule ℂ K)
    {A : C(K, ℂ) →ₗ[ℂ] CompactlySupportedDistribution I G}
    (hA : ∀ a f, A a f = ∫ k, a k * σ k T f ∂haarProb K) :
    ∃ a ∈ representativeSubmodule ℂ K, A a = T := by
  have hV : ((representativeSubmodule ℂ K).map A).FG := by
    refine hT.of_le ?_
    rintro _ ⟨a, -, rfl⟩
    refine mem_of_forall_apply_eq_zero hT fun f hf ↦ ?_
    have (k : K) : σ k T f = 0 := hf _ (Submodule.subset_span ⟨k, rfl⟩)
    simp [hA, this]
  refine Submodule.mem_map.1 (mem_of_forall_apply_eq_zero hV fun f hf ↦ ?_)
  let Φ : CompactlySupportedDistribution I G →ₗ[ℂ] C(K, ℂ) :=
    { toFun S := ⟨fun k ↦ σ k S f, hσ S f⟩
      map_add' S S' := by ext k; simp
      map_smul' c S := by ext k; simp }
  have h0 := hf _ (Submodule.mem_map_of_mem
    (star_mem_representativeSubmodule (hrep f Φ fun _ _ ↦ by simp [Φ])))
  rw [hA] at h0
  have h2 := (Φ T).continuous.eq_zero_of_integral_conj_mul_self_eq_zero
    ((Φ T).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) h0
  simpa [Φ, h1] using congrFun h2 1

/-- **A distribution finite under left translation by `K` is fixed by a representative density.**
If the translates `δ_k * T` for `k ∈ K` span a finite-dimensional space, then `(a · dk) * T = T` for
some representative function `a` of `K`. -/
theorem exists_haarDensity_mul_eq_self {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((leftTranslation I G).comp K.subtype) T) :
    ∃ a ∈ representativeSubmodule ℂ K, haarDensity I K a * T = T := by
  let σ (k : K) := LinearMap.mulLeft ℂ (delta (k : G) : CompactlySupportedDistribution I G)
  have hσ (k : K) (S : CompactlySupportedDistribution I G) : σ k S = delta (k : G) * S :=
    LinearMap.mulLeft_apply ℂ _ _
  have hW : (Submodule.span ℂ (range fun k ↦ σ k T)).FG := by
    simp only [hσ]
    simpa using (Submodule.fg_iff_finiteDimensional _).2 ((Representation.isGFinite_iff _ T).1 hT)
  have hrep (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (Φ : CompactlySupportedDistribution I G →ₗ[ℂ] C(K, ℂ))
      (hΦ : ∀ S k, Φ S k = σ k S f) : Φ T ∈ representativeSubmodule ℂ K := by
    -- The right translates of `F = Φ T` are the images of the left translates of `T`.
    have h : (fun k : K ↦ (Φ T).comp (ContinuousMap.mulRight k)) = Φ ∘ fun k ↦ σ k T := by
      ext k x
      simp [hΦ, hσ, mul_assoc, -CompactlySupportedDistribution.mul_apply]
    rw [mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulRight, h, range_comp,
      ← Submodule.map_span]
    exact (Submodule.fg_iff_finiteDimensional _).1 (hW.map Φ)
  have hc (S : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      Continuous fun k ↦ σ k S f := by
    simp only [hσ]
    exact (contMDiff_delta_mul_apply S f).continuous.comp continuous_subtypeVal
  obtain ⟨a, ha, haT⟩ := exists_average_eq_self hc (by simp [hσ]) hW hrep
    (A := LinearMap.mulRight ℂ T ∘ₗ haarDensity I K) fun a f ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulRight_apply, haarDensity_mul_apply]
      simp only [hσ]
  exact ⟨a, ha, by rwa [LinearMap.comp_apply, LinearMap.mulRight_apply] at haT⟩

/-- **A distribution finite under right translation by `K` is fixed by a representative density.**
If the translates `T * δ_k` for `k ∈ K` span a finite-dimensional space, then `T * (a · dk) = T` for
some representative function `a` of `K`. -/
theorem exists_mul_haarDensity_eq_self {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T) :
    ∃ a ∈ representativeSubmodule ℂ K, T * haarDensity I K a = T := by
  let σ (k : K) := LinearMap.mulRight ℂ (delta (k : G) : CompactlySupportedDistribution I G)
  have hσ (k : K) (S : CompactlySupportedDistribution I G) : σ k S = S * delta (k : G) :=
    LinearMap.mulRight_apply ℂ _ _
  have hW : (Submodule.span ℂ (range fun k ↦ σ k T)).FG := by
    simp only [hσ]
    rw [← (Equiv.inv K).surjective.range_comp]
    simpa [Function.comp_def] using
      (Submodule.fg_iff_finiteDimensional _).2 ((Representation.isGFinite_iff _ T).1 hT)
  have hrep (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) (Φ : CompactlySupportedDistribution I G →ₗ[ℂ] C(K, ℂ))
      (hΦ : ∀ S k, Φ S k = σ k S f) : Φ T ∈ representativeSubmodule ℂ K := by
    -- The left translates of `F = Φ T` are the images of the right translates of `T`.
    have h : (fun k : K ↦ (Φ T).comp (ContinuousMap.mulLeft k)) = Φ ∘ fun k ↦ σ k T := by
      ext k x
      simp [hΦ, hσ, mul_assoc, -CompactlySupportedDistribution.mul_apply]
    rw [mem_representativeSubmodule_iff_finiteDimensional_span_range_comp_mulLeft, h, range_comp,
      ← Submodule.map_span]
    exact (Submodule.fg_iff_finiteDimensional _).1 (hW.map Φ)
  have hc (S : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
      Continuous fun k ↦ σ k S f := by
    simp only [hσ]
    exact (contMDiff_mul_delta_apply S f).continuous.comp continuous_subtypeVal
  obtain ⟨a, ha, haT⟩ := exists_average_eq_self hc (by simp [hσ]) hW hrep
    (A := LinearMap.mulLeft ℂ T ∘ₗ haarDensity I K) fun a f ↦ by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_haarDensity_apply]
      simp only [hσ]
  exact ⟨a, ha, by rwa [LinearMap.comp_apply, LinearMap.mulLeft_apply] at haT⟩

end Translation

end TauCeti.CompactlySupportedDistribution
