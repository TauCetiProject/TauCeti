/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Basic
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.Analysis.Normed.Module.FinitelyRepresentable.Lp
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Finite representability and the norm of a first-order projection

Let `a i ∈ Lᵖ(μ)` be scalar coordinates with biorthogonal tests `b i`, `1 ≤ p < ∞`, and let `t` be a
finite set of indices. The projection `f ↦ ∑ i ∈ t, a i ⊗ ∫ conj (b i) • f` of `Lᵖ(μ; E)` is the
truncation `TauCeti.BiorthogonalAt.truncation`. If `E` is finitely representable in `F`, its norm
for `E` is at most its norm for `F` (`TauCeti.FinitelyRepresentable.enorm_truncation_le`). So a
bound for these projections is a local property of the Banach space: it depends only on the
finite-dimensional subspaces. The coordinates need not be independent.

By density it suffices to consider a simple function. Its values span a finite-dimensional space,
on which an `Lᵖ` comparison can be tested by the continuous linear maps into `F`, and these commute
with the projection.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98, and §7.4, pp. 109–115.
-/

public section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω ι 𝕜 E F : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b : ι → Ω → 𝕜}

/-- Truncation commutes with a continuous linear map `T` applied to the values, so the norm of the
truncation of `T ∘ f` is the norm of `T` applied to the coefficient sum of `f`. -/
private theorem BiorthogonalAt.enorm_truncation_compLp (h : BiorthogonalAt a b p μ) (t : Finset ι)
    (T : E →L[𝕜] F) (f : Lp E p μ) :
    ‖h.truncation F t (T.compLp f)‖ₑ =
      eLpNorm (T ∘ fun ω ↦ ∑ i ∈ t, a i ω • ∫ η, conj (b i η) • f η ∂μ) p μ := by
  rw [h.enorm_truncation_apply_eq_eLpNorm]
  congr 1
  funext ω
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, ← T.integral_comp_comm (h.integrable_conj_smul i (Lp.memLp f))]
  congr 1
  refine integral_congr_ae ((T.coeFn_compLp f).mono fun η hη ↦ ?_)
  simp only [hη, map_smul]

/-- For a finite-dimensional space the comparison holds at each function, by testing against the
continuous linear maps into `F`. The exponent `p = ∞` is allowed. -/
private theorem FinitelyRepresentable.enorm_truncation_apply_le [FiniteDimensional 𝕜 E]
    (hEF : FinitelyRepresentable 𝕜 E F) (h : BiorthogonalAt a b p μ) (t : Finset ι)
    (f : Lp E p μ) : ‖h.truncation E t f‖ₑ ≤ ‖h.truncation F t‖ₑ * ‖f‖ₑ := by
  rw [h.enorm_truncation_apply_eq_eLpNorm, Lp.eNorm_def]
  refine hEF.eLpNorm_le_of_forall_comp
    (Finset.aestronglyMeasurable_fun_sum t fun i _ ↦
      (h.memLp_left i).aestronglyMeasurable.smul_const _) (Lp.aestronglyMeasurable f) fun T ↦ ?_
  have hT : eLpNorm (T ∘ f) p μ = ‖T.compLp f‖ₑ :=
    (eLpNorm_congr_ae (T.coeFn_compLp f)).symm.trans (Lp.eNorm_def _).symm
  rw [← h.enorm_truncation_compLp, hT]
  exact (h.truncation F t).le_opENorm _

/-- **Projection norms are local.** If `E` is finitely representable in `F` and `p < ∞`, the
projection of `Lᵖ(μ; E)` onto the coefficient sums with indices in `t` has at most the norm of the
projection of `Lᵖ(μ; F)` for the same coordinates and tests. -/
theorem FinitelyRepresentable.enorm_truncation_le (hEF : FinitelyRepresentable 𝕜 E F)
    (h : BiorthogonalAt a b p μ) (hp : p ≠ ∞) (t : Finset ι) :
    ‖h.truncation E t‖ₑ ≤ ‖h.truncation F t‖ₑ := by
  refine ContinuousLinearMap.opENorm_le_bound _ fun f ↦ ?_
  have hcont : Continuous fun f : Lp E p μ ↦ (h.truncation E t f : Lp E p μ) :=
    continuous_subtypeVal.comp (h.truncation E t).continuous
  rw [← Submodule.eNorm_coe, Lp.eNorm_def, Lp.eNorm_def]
  refine hcont.eLpNorm_apply_le_of_forall_simpleFunc hp (fun g hg ↦ ?_) f
  -- A simple function takes its values in the finite-dimensional span `S` of its range.
  let S := Submodule.span 𝕜 (Set.range g)
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 g.finite_range
  have : CompleteSpace S := FiniteDimensional.completeSpace 𝕜 S
  let : NormedSpace ℝ S := NormedSpace.restrictScalars ℝ 𝕜 S
  let g' : Ω → S := fun ω ↦ ⟨g ω, Submodule.subset_span ⟨ω, rfl⟩⟩
  have hg' : MemLp g' p μ := hg.of_le
    (S.subtypeₗᵢ.isometry.isEmbedding.aestronglyMeasurable_comp_iff.1 hg.aestronglyMeasurable)
    (.of_forall fun _ ↦ le_rfl)
  have hcomp : S.subtypeL.compLp (hg'.toLp g') = hg.toLp g := Lp.ext <| by
    filter_upwards [S.subtypeL.coeFn_compLp (hg'.toLp g'), hg'.coeFn_toLp, hg.coeFn_toLp]
      with ω h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    rfl
  rw [← Lp.eNorm_def, Submodule.eNorm_coe]
  calc ‖h.truncation E t (hg.toLp g)‖ₑ = ‖h.truncation S t (hg'.toLp g')‖ₑ := by
        rw [← hcomp, h.enorm_truncation_compLp, h.enorm_truncation_apply_eq_eLpNorm]
        exact S.subtypeₗᵢ.eLpNorm_comp _ p μ
    _ ≤ ‖h.truncation F t‖ₑ * ‖hg'.toLp g'‖ₑ :=
        (hEF.submodule S).enorm_truncation_apply_le h t _
    _ = ‖h.truncation F t‖ₑ * eLpNorm g p μ := by
        rw [Lp.eNorm_toLp]
        exact congrArg _ (S.subtypeₗᵢ.eLpNorm_comp g' p μ).symm

end TauCeti
