/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.OnePoint
public import TauCeti.MeasureTheory.VectorMeasure.ZeroAtInfty
import TauCeti.Analysis.Normed.Operator.Extend
import TauCeti.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-!
# Riesz representation for functions vanishing at infinity

Every bounded real or complex linear functional on `C₀(X, 𝕜)`, for a locally compact Hausdorff
space `X`, is integration against a unique scalar measure of regular variation. Its total
variation is exactly the norm of the functional. In particular this represents weak limits of
uniformly bounded measures tested against functions vanishing at infinity.

The compact-space representation is transported through extension by zero to the one-point
compactification. Restricting the representing measure away from infinity removes the atom
which is invisible to these test functions, without increasing total variation.

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., Theorem 6.19.

The compact-space representation used here is `StrongDual.exists_unique_vectorMeasure_regular`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.VectorMeasure ContinuousLinearMap Set
open scoped ZeroAtInfty OnePoint

variable {X 𝕜 : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [RCLike 𝕜]

namespace MeasureTheory.VectorMeasure

omit [LocallyCompactSpace X] in
private theorem exists_measure_from_onePoint [Nonempty X]
    [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
    (ν : VectorMeasure (OnePoint X) 𝕜) [ν.variation.Regular] :
    ∃ μ : VectorMeasure X 𝕜, μ.variation.Regular ∧
      μ.variation.real univ ≤ ν.variation.real univ ∧
      ∀ f : C₀(X, 𝕜), (∫ᵛ x, f x ∂[mul ℝ 𝕜; μ]) =
        ∫ᵛ x, f.toOnePoint x ∂[mul ℝ 𝕜; ν] := by
  let e := (OnePoint.isOpenEmbedding_coe (X := X)).measurableEmbedding
  let S : Set (OnePoint X) := range ((↑) : X → OnePoint X)
  let ρ := ν.restrict S
  let μ := ρ.map e.invFun
  have hS : MeasurableSet S := e.measurableSet_range
  have hmap : ρ.variation.map e.invFun = ν.variation.comap ((↑) : X → OnePoint X) := by
    rw [variation_restrict hS, ← e.map_comap, Measure.map_map e.measurable_invFun e.measurable,
      e.leftInverse_invFun.comp_eq_id, Measure.map_id]
  have hreg : (ρ.variation.map e.invFun).Regular := by
    rw [hmap]
    exact Measure.Regular.comap' ν.variation OnePoint.isOpenEmbedding_coe
  have hle : μ.variation ≤ ρ.variation.map e.invFun := variation_map_le
  have hμreg : μ.variation.Regular := hle.absolutelyContinuous.regular
  refine ⟨μ, hμreg, ?_, ?_⟩
  · apply ENNReal.toReal_mono (measure_ne_top ν.variation univ)
    exact (hle univ).trans (by
      rw [Measure.map_apply e.measurable_invFun MeasurableSet.univ,
        preimage_univ, variation_restrict hS, Measure.restrict_apply_univ]
      exact measure_mono (subset_univ S))
  · intro f
    have hi : ρ.Integrable (fun x ↦ f (e.invFun x)) := by
      apply Integrable.of_bound
        (f.continuous.measurable.comp e.measurable_invFun).aestronglyMeasurable ‖f‖
      exact .of_forall fun x ↦ f.toBCF.norm_coe_le_norm _
    rw [VectorMeasure.integral_map (f := fun x ↦ f x) e.measurable_invFun
      f.continuous.aestronglyMeasurable hi]
    calc
      _ = ∫ᵛ x in S, f.toOnePoint x ∂[mul ℝ 𝕜; ν] := by
        apply setIntegral_congr_fun
        rintro _ ⟨x, rfl⟩
        simp [e.leftInverse_invFun x]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hS fun x hx ↦ by
        induction x using OnePoint.rec with
        | infty => simp
        | coe x => exact (hx (mem_range_self x)).elim

end MeasureTheory.VectorMeasure

namespace StrongDual

private theorem exists_vectorMeasure_zeroAtInfty_le (φ : StrongDual 𝕜 C₀(X, 𝕜)) :
    ∃ μ : VectorMeasure X 𝕜, μ.variation.Regular ∧
      μ.variation.real univ ≤ ‖φ‖ ∧
      ∀ f : C₀(X, 𝕜), (∫ᵛ x, f x ∂[mul ℝ 𝕜; μ]) = φ f := by
  classical
  let : MeasurableSpace (OnePoint X) := borel (OnePoint X)
  have : BorelSpace (OnePoint X) := ⟨rfl⟩
  obtain ⟨L, hL, hnorm⟩ := φ.toLinearMap.exists_comp_eq_of_norm_le
    (ZeroAtInftyContinuousMap.toOnePointLinearMap X 𝕜 𝕜) (norm_nonneg φ)
    (fun f ↦ by simpa using φ.le_opNorm f)
  obtain ⟨ν, ⟨hν, hνL⟩, -⟩ := L.exists_unique_vectorMeasure_regular
  have hνnorm : ν.variation.real univ ≤ ‖φ‖ := by
    rw [← norm_integralContinuousMap ν]
    have heq : ν.integralContinuousMap = L := by
      ext f
      exact (integralContinuousMap_apply ν f).trans (hνL f)
    rwa [heq]
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, inferInstance, ?_, fun f ↦ ?_⟩
    · simpa only [variation_zero, measureReal_zero_apply] using norm_nonneg φ
    · have hf : f = 0 := by
        ext x
        exact (hX.false x).elim
      simp [hf]
  · obtain ⟨μ, hμ, hbound, htest⟩ := exists_measure_from_onePoint ν
    refine ⟨μ, hμ, hbound.trans hνnorm, fun f ↦ ?_⟩
    rw [htest, hνL]
    exact congrArg (fun A : C₀(X, 𝕜) →ₗ[𝕜] 𝕜 ↦ A f) hL

/-- **Riesz representation theorem for `C₀(X, 𝕜)*`.** On a locally compact Hausdorff space,
every bounded real or complex linear functional on functions vanishing at infinity is
integration against a unique scalar measure of regular variation. The total variation equals
the operator norm, including on the empty space. Uniqueness requires only regular variation
and the representation identity, with no norm assumption on the competing measure. -/
theorem exists_unique_vectorMeasure_zeroAtInfty (φ : StrongDual 𝕜 C₀(X, 𝕜)) :
    ∃ μ : VectorMeasure X 𝕜, (μ.variation.Regular ∧
      μ.variation.real univ = ‖φ‖ ∧
      ∀ f : C₀(X, 𝕜), (∫ᵛ x, f x ∂[mul ℝ 𝕜; μ]) = φ f) ∧
      ∀ κ : VectorMeasure X 𝕜, κ.variation.Regular →
        (∀ f : C₀(X, 𝕜), (∫ᵛ x, f x ∂[mul ℝ 𝕜; κ]) = φ f) → κ = μ := by
  obtain ⟨μ, hμ, hbound, htest⟩ := exists_vectorMeasure_zeroAtInfty_le φ
  refine ⟨μ, ⟨hμ, le_antisymm hbound ?_, htest⟩, ?_⟩
  · apply φ.opNorm_le_bound measureReal_nonneg
    intro f
    rw [← htest]
    refine (VectorMeasure.norm_integral_le_of_norm_le_const (f := fun x ↦ f x)
      (.of_forall fun x ↦ f.toBCF.norm_coe_le_norm x)).trans ?_
    rw [mul_comm _ ‖f‖]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg f) (opNorm_mul_le ℝ 𝕜)
  · intro κ hκ hκtest
    apply ext_of_integral_eq_on_compactlySupported
    intro f
    let g : C₀(X, 𝕜) :=
      ⟨⟨fun x ↦ (f x : 𝕜), RCLike.continuous_ofReal.comp f.continuous⟩,
        (f.hasCompactSupport.comp_left RCLike.ofReal_zero).is_zero_at_infty⟩
    exact (hκtest g).trans (htest g).symm

end StrongDual

namespace MeasureTheory.VectorMeasure

/-- On a locally compact Hausdorff space, the norm of integration on `C₀` is the total
variation whenever that variation is regular. -/
theorem norm_integralZeroAtInfty (μ : VectorMeasure X 𝕜) [μ.variation.Regular] :
    ‖μ.integralZeroAtInfty‖ = μ.variation.real univ := by
  obtain ⟨ν, ⟨_, hnorm, _⟩, huniq⟩ :=
    μ.integralZeroAtInfty.exists_unique_vectorMeasure_zeroAtInfty
  have heq : μ = ν := huniq μ inferInstance fun f ↦ (μ.integralZeroAtInfty_apply f).symm
  simpa only [← heq] using hnorm.symm

end MeasureTheory.VectorMeasure
