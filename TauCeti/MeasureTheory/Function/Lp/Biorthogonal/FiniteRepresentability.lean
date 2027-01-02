/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Projection
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Submodule
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite representability and finite coordinate operators

If `E` is finitely representable in `F`, the norm of a finite coordinate operator from
`Lᵖ(μ; E)` to `Lʳ(ν; E)` is at most its norm for `F` when `1 ≤ p < ∞` and `1 ≤ r ≤ ∞`
(`TauCeti.FinitelyRepresentable.enorm_finiteCoordinateOperator_le`).
The coordinates and tests need not be biorthogonal. For finite-dimensional `E` the
comparison also holds at `p = ∞`
(`TauCeti.FinitelyRepresentable.enorm_finiteCoordinateOperator_le_of_finiteDimensional`).

The finite-dimensional case follows by applying continuous linear maps to the values.
For finite `p`, simple functions suffice by density and their values span finite-dimensional
subspaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98, and §7.4, pp. 109–115.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.FinitelyRepresentable

variable {Ω Ω' ι 𝕜 E F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {μ : Measure Ω} {ν : Measure Ω'} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderConjugate q p]

/-- If a finite-dimensional space `E` is finitely representable in `F`, every finite coordinate
operator has norm for `E` at most its norm for `F`, including at the input exponent `p = ∞`. -/
theorem enorm_finiteCoordinateOperator_le_of_finiteDimensional [FiniteDimensional 𝕜 E]
    (hEF : FinitelyRepresentable 𝕜 E F) (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ) :
    ‖(finiteCoordinateOperator a b : Lp E p μ →L[𝕜] Lp E r ν)‖ₑ ≤
      ‖(finiteCoordinateOperator a b : Lp F p μ →L[𝕜] Lp F r ν)‖ₑ := by
  refine ContinuousLinearMap.opENorm_le_bound _ fun f ↦ ?_
  rw [Lp.eNorm_def, Lp.eNorm_def]
  refine hEF.eLpNorm_le_of_forall_comp (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable f) fun T ↦ ?_
  have hmap : finiteCoordinateOperator a b (T.compLp f) =ᵐ[ν]
      T ∘ finiteCoordinateOperator a b f :=
    ae_map_finiteCoordinateOperator_eq (a := a) (b := b) (fun _ ↦ .rfl) (fun _ ↦ .rfl)
      (.id 𝕜 F) T (T.coeFn_compLp f)
  have hT : T.compLp f =ᵐ[μ] T ∘ f := T.coeFn_compLp f
  rw [← eLpNorm_congr_ae hmap, ← eLpNorm_congr_ae hT, ← Lp.eNorm_def, ← Lp.eNorm_def]
  exact ContinuousLinearMap.le_opENorm _ _

/-- Finite representability transfers the operator norm bound for arbitrary finite coordinate
operators with input exponent `1 ≤ p < ∞` and output exponent `1 ≤ r ≤ ∞`. -/
theorem enorm_finiteCoordinateOperator_le (hEF : FinitelyRepresentable 𝕜 E F)
    (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ) (hp : p ≠ ∞) :
    ‖(finiteCoordinateOperator a b : Lp E p μ →L[𝕜] Lp E r ν)‖ₑ ≤
      ‖(finiteCoordinateOperator a b : Lp F p μ →L[𝕜] Lp F r ν)‖ₑ := by
  refine ContinuousLinearMap.opENorm_le_bound _ fun f ↦ ?_
  rw [Lp.eNorm_def, Lp.eNorm_def]
  refine (finiteCoordinateOperator a b).continuous.eLpNorm_apply_le_of_forall_simpleFunc hp
    (fun g hg ↦ ?_) f
  let S := Submodule.span 𝕜 (Set.range g)
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 g.finite_range
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  let : NormedSpace ℝ S := NormedSpace.restrictScalars ℝ 𝕜 S
  have hmem := (S.toLp_mem_lp_iff hg).2 (.of_forall fun ω ↦ Submodule.subset_span ⟨ω, rfl⟩)
  obtain ⟨g', hg'⟩ := (S.lpEquiv p μ).surjective ⟨_, hmem⟩
  have hcomp : S.subtypeₗᵢ.compLpₗᵢ p μ g' = hg.toLp g :=
    (S.coe_lpEquiv_apply g').symm.trans (congrArg Subtype.val hg')
  have hmap : finiteCoordinateOperator a b (hg.toLp g) =ᵐ[ν]
      fun ω ↦ S.subtypeₗᵢ (finiteCoordinateOperator a b g' ω) := by
    rw [← hcomp]
    exact ae_map_finiteCoordinateOperator_eq (a := a) (b := b) (fun _ ↦ .rfl) (fun _ ↦ .rfl)
      (.id 𝕜 E) S.subtypeₗᵢ.toContinuousLinearMap (S.subtypeₗᵢ.coeFn_compLpₗᵢ g')
  rw [eLpNorm_congr_ae hmap, LinearIsometry.eLpNorm_comp, ← Lp.eNorm_def,
    ← Lp.eNorm_toLp hg, ← hcomp, LinearIsometry.eNorm_map]
  exact ContinuousLinearMap.opENorm_le_iff.mp
    ((hEF.submodule S).enorm_finiteCoordinateOperator_le_of_finiteDimensional a b) g'

end TauCeti.FinitelyRepresentable
