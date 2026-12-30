/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Distribution.Basic
public import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Densities on a compact subgroup as distributions

Let `K` be a compact subgroup of a real Lie group `G`, with normalized Haar measure `dk`. A
continuous function `a` on `K` defines the distribution `a · dk : f ↦ ∫ a(k) f(k) dk` on `G`. It is
supported on `K`, and its convolution with the point mass at an element of `K` is the density of a
translate of `a`.

## Main definitions

* `TauCeti.LieDistribution.haarDensity`: the distribution `a · dk`, linearly in `a`.

## Main results

* `TauCeti.LieDistribution.haarDensity_mem_supportedOn`: it is supported on `K`.
* `TauCeti.LieDistribution.delta_mul_haarDensity`,
  `TauCeti.LieDistribution.haarDensity_mul_delta`: its translates by elements of `K`.

## References

* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff LieGroup Manifold TauCeti.ManifoldWeakWhitney

namespace TauCeti.LieDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

omit [LieGroup I ∞ G] in
private theorem integrable_mul (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    Integrable (fun k : K ↦ a k * f k) (haarProb K) :=
  Continuous.integrable_of_hasCompactSupport
    (a.continuous.mul (f.contMDiff.continuous.comp continuous_subtypeVal)) (.of_compactSpace _)

variable [FiniteDimensional ℝ E]

/-- The distribution `f ↦ ∫ a(k) f(k) dk`, for a fixed density `a`. -/
private def density (a : C(K, ℂ)) : LieDistribution I G :=
  .toConv
    { toFun := fun f ↦ ∫ k : K, a k * f k ∂haarProb K
      map_add' := fun f g ↦ by
        simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add]
        exact integral_add (integrable_mul a f) (integrable_mul a g)
      map_smul' := fun c f ↦ by
        simp only [ContMDiffMap.complex_smul_apply, RingHom.id_apply, mul_left_comm,
          integral_const_mul, smul_eq_mul]
      cont := by
        refine continuous_integral_of_compact_support _ isCompact_univ ?_ fun _ _ _ ↦ mem_univ _
        exact (a.continuous.comp continuous_snd).mul
          (ContMDiffMap.continuous_eval_manifoldWeakWhitney.comp
            (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) }

private theorem density_apply (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    density a f = ∫ k : K, a k * f k ∂haarProb K :=
  rfl

variable (I K) in
/-- The distribution `a · dk` of a continuous density `a` on the compact subgroup `K`, with respect
to the normalized Haar measure: `f ↦ ∫ a(k) f(k) dk`. -/
def haarDensity : C(K, ℂ) →ₗ[ℂ] LieDistribution I G where
  toFun := density
  map_add' a b := by
    ext f
    simp only [WithConv.ofConv_add, density_apply, add_apply, add_mul]
    exact integral_add (integrable_mul a f) (integrable_mul b f)
  map_smul' c a := by
    ext f
    simp only [WithConv.ofConv_smul, density_apply, smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, RingHom.id_apply]

/-- The value of the density `a · dk` on `f` is `∫ a(k) f(k) dk`. -/
@[simp]
theorem haarDensity_apply (a : C(K, ℂ)) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯) :
    haarDensity I K a f = ∫ k : K, a k * f k ∂haarProb K :=
  (rfl)

/-- The density `a · dk` is supported on `K`. -/
theorem haarDensity_mem_supportedOn (a : C(K, ℂ)) :
    haarDensity I K a ∈ supportedOn (K : Set G) := by
  refine mem_supportedOn_iff.2 fun f hf ↦ ?_
  have h (k : K) : f k = 0 := image_eq_zero_of_notMem_tsupport (f := f) fun h ↦ hf h k.property
  simp [h]

section Translation

variable [SigmaCompactSpace G]

/-- Left translation of a density translates its argument by the inverse. -/
theorem delta_mul_haarDensity (k : K) (a : C(K, ℂ)) :
    delta (k : G) * haarDensity I K a = haarDensity I K (a.comp (ContinuousMap.mulLeft k⁻¹)) := by
  ext f
  rw [delta_mul_apply, haarDensity_apply, haarDensity_apply,
    ← integral_mul_left_eq_self _ (k⁻¹ : K)]
  simp

/-- Right translation of a density translates its argument by the inverse. -/
theorem haarDensity_mul_delta (a : C(K, ℂ)) (k : K) :
    haarDensity I K a * delta (k : G) = haarDensity I K (a.comp (ContinuousMap.mulRight k⁻¹)) := by
  ext f
  rw [mul_delta_apply, haarDensity_apply, haarDensity_apply,
    ← integral_mul_right_eq_self _ (k⁻¹ : K)]
  simp

end Translation

end TauCeti.LieDistribution
