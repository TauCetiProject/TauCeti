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
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Algebra.StoneWeierstrass
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Separating
import TauCeti.MeasureTheory.Integral.LocallyConvex.Basic
import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Action

/-!
# Densities on a compact subgroup as distributions

Let `K` be a compact subgroup of a real Lie group `G`, with normalized Haar measure `dk`. A
continuous function `a` on `K` defines the distribution `a · dk : f ↦ ∫ a(k) f(k) dk` on `G`. It is
supported on `K`, and its convolution with the point mass at an element of `K` is the density of a
translate of `a`.

A distribution `T` which is finite under right translation by `K` is fixed by such a density:
`T * (a · dk) = T` for a representative function `a` of `K`, and similarly on the left. Indeed `T`
lies in a finite-dimensional space stable under translation by `K`, which has only finitely many
types. So `T` is the average of its translates against the idempotent `e_S` of a finite set `S` of
irreducible types of `K`.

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
* `TauCeti.CompactlySupportedDistribution.exists_haarDensity_mul_eq_self`,
  `TauCeti.CompactlySupportedDistribution.exists_mul_haarDensity_eq_self`: a distribution finite
  under left or right translation by `K` is fixed by a representative density on that side.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.CompactHeckeAlgebra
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

/-- Let `K` act on the distributions through `ρ`, such that `k ↦ (ρ k T) f` is continuous for all
`T` and `f`. Then `K` acts on the `K`-finite distributions by a continuous locally finite
representation. -/
private theorem isContinuousGFinite_gFiniteSubrepresentation [SigmaCompactSpace G]
    {ρ : Representation ℂ K (CompactlySupportedDistribution I G)}
    (hρ : ∀ (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯),
      Continuous fun k ↦ ρ k T f) :
    ρ.gFiniteSubrepresentation.toRepresentation.IsContinuousGFinite := by
  refine .of_separating ρ.isGFinite_gFiniteSubrepresentation
    (S := range fun f ↦ eval f ∘ₗ ρ.gFiniteSubrepresentation.toSubmodule.subtype) ?_ ?_
  · intro T hT
    obtain ⟨f, hf⟩ := exists_eval_ne_zero (Subtype.coe_ne_coe.2 hT)
    exact ⟨_, ⟨f, rfl⟩, hf⟩
  · rintro _ ⟨f, rfl⟩ T
    simpa using hρ T f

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
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ DFunLike.coe_injective ?_
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- The restrictions of smooth functions separate points and are closed under conjugation.
  let S : Submonoid C(K, ℂ) :=
    { carrier := Set.range (restrict (I := I) (K := K))
      one_mem' := ⟨1, by ext; simp [restrict_apply]⟩
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f * g, by ext; simp [restrict_apply]⟩ }
  rw [FunLike.coe_zero]
  refine a.continuous.eq_zero_of_separatesPoints_of_forall_integral_mul_eq_zero
    (μ := haarProb K) S ?_ (fun x y hxy ↦ ?_) ?_
  · rintro _ ⟨f, rfl⟩
    exact ⟨ContMDiffMap.conj f, by ext; simp [restrict_apply]⟩
  · obtain ⟨f, hf⟩ := exists_contMDiffMap_apply_ne (I := I) (Subtype.coe_ne_coe.2 hxy)
    exact ⟨_, ⟨f, rfl⟩, by simpa only [restrict_apply] using hf⟩
  · rintro _ ⟨f, rfl⟩
    simpa [restrict_apply, mul_comm] using congr($ha f)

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

/-- A `K`-finite distribution is the average of its translates against some `e_S`. -/
private theorem exists_finiteTypeIdempotent_integral_eq {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) {ρ : Representation ℂ K (CompactlySupportedDistribution I G)}
    (hρ : ∀ (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯),
      Continuous fun k ↦ ρ k T f)
    {T : CompactlySupportedDistribution I G} (hT : ρ.IsGFinite T) :
    ∃ S, ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ k, finiteTypeIdempotent models S k * ρ k T f ∂haarProb K = T f := by
  have hc := isContinuousGFinite_gFiniteSubrepresentation hρ
  let T' : ρ.gFiniteSubrepresentation.toSubmodule := ⟨T, ρ.mem_gFiniteSubrepresentation.2 hT⟩
  obtain ⟨S, hS⟩ := hc.exists_finiteTypeIdempotent_heckeAction_eq_self h T'
  refine ⟨S, fun f ↦ ?_⟩
  have := hc.dual_heckeAction_apply (finiteTypeIdempotent models S) T'
    (eval f ∘ₗ ρ.gFiniteSubrepresentation.toSubmodule.subtype)
  rw [hS] at this
  simpa [T'] using this.symm

/-- **A distribution finite under left translation by `K` is fixed by a representative density.**
If the translates `δ_k * T` for `k ∈ K` span a finite-dimensional space, then `(a · dk) * T = T` for
some representative function `a` of `K`. -/
theorem exists_haarDensity_mul_eq_self {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((leftTranslation I G).comp K.subtype) T) :
    ∃ a ∈ representativeSubmodule ℂ K, haarDensity I K a * T = T := by
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_integral_eq (isIrrepSkeleton_model ℂ K)
    (fun T f ↦ by
      simpa [Function.comp_def] using
        (contMDiff_delta_mul_apply T f).continuous.comp continuous_subtypeVal) hT
  let e := finiteTypeIdempotent IrrepClass.model S
  refine ⟨toContinuousMap ℂ K e, e.toContinuousMap_mem, ?_⟩
  ext f
  simpa [e, haarDensity_mul_apply] using hS f

/-- **A distribution finite under right translation by `K` is fixed by a representative density.**
If the translates `T * δ_k` for `k ∈ K` span a finite-dimensional space, then `T * (a · dk) = T` for
some representative function `a` of `K`. -/
theorem exists_mul_haarDensity_eq_self {T : CompactlySupportedDistribution I G}
    (hT : Representation.IsGFinite ((rightTranslation I G).comp K.subtype) T) :
    ∃ a ∈ representativeSubmodule ℂ K, T * haarDensity I K a = T := by
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_integral_eq (isIrrepSkeleton_model ℂ K)
    (fun T f ↦ by
      simpa [Function.comp_def] using
        (contMDiff_mul_delta_apply T f).continuous.comp continuous_subtypeVal.inv) hT
  -- Right translation by `k` is convolution with `δ_{k⁻¹}`, and `e_S(k⁻¹)` is the conjugate of
  -- `e_S(k)`. So substituting `k⁻¹` for `k` gives the conjugate of `e_S` as density.
  let e := finiteTypeIdempotent IrrepClass.model S
  refine ⟨star (toContinuousMap ℂ K e), star_mem_representativeSubmodule e.toContinuousMap_mem, ?_⟩
  ext f
  rw [← hS f, ← integral_inv_eq_self, mul_haarDensity_apply]
  simp [e, finiteTypeIdempotent_apply_inv, -finiteTypeIdempotent_apply]

end Translation

end TauCeti.CompactlySupportedDistribution
