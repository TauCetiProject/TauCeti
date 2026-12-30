/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.RandomSums.MomentBound.Rademacher
import TauCeti.Probability.RandomSums.Norm.Orthogonal
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# Comparing moments of random sums with the second moment

Let the coefficients `zᵢ` be independent with a centred law of second absolute moment one. In an
inner product space the `L²` norm of the random sum `∑ i, zᵢ • xᵢ` is then
`(∑ i, ‖xᵢ‖ ^ 2) ^ (1 / 2)`, which depends only on the norms of the vectors. Therefore a comparison
between the second and the `p`-th moment that holds for one centred probability law `u` of scalars
of norm one holds with the same multiplier for every unit probability law, in either direction
(`TauCeti.MomentBound.two_left_of_isUnitLaw`, `TauCeti.MomentBound.two_right_of_isUnitLaw`):
multiply the vectors by independent units and apply the comparison for `u` to each fixed value of
these units.

Taking real signs for `u` shows that the universal multipliers `TauCeti.bestSignConstant` for real
signs also hold for uniform complex phases, in inner product spaces and when one of the two moments
is the second (`MeasureTheory.Measure.IsUnitLaw.momentBound_two_left`,
`MeasureTheory.Measure.IsUnitLaw.momentBound_two_right`).

A comparison of the `q`-th with the second moment also shows that a law of second absolute moment
one has a finite `q`-th moment (`TauCeti.MomentBound.memLp_id_of_integral_norm_sq_eq_one`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.1–6.2, pp. 2–26.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

section Moments

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {ν : Measure 𝕜} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [Nontrivial E] {q : ℝ≥0∞} {K : ℝ≥0}

/-- A law of second absolute moment one has a finite `q`-th moment as soon as the `q`-th moments of
its random sums in some nonzero normed space are bounded by a multiple of their second moments. -/
theorem MomentBound.memLp_id_of_integral_norm_sq_eq_one (h : MomentBound ν E q 2 K)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hq : q ≠ 0) : MemLp id q ν := by
  have hL2 : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2
    (Integrable.of_integral_ne_zero (h2.trans_ne one_ne_zero))
  exact (memLp_iff_eLpNorm_of_pos (pos_iff_ne_zero.2 hq)).2
    (h.eLpNorm_id_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hL2.eLpNorm_lt_top))

/-- A multiplier between a moment of positive order and the second moment is nonzero, for a law
of second absolute moment one and a nonzero normed space. -/
theorem MomentBound.ne_zero_of_integral_norm_sq_eq_one (h : MomentBound ν E q 2 K)
    (h2 : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hq : q ≠ 0) : K ≠ 0 := by
  rintro rfl
  have h0 : eLpNorm id q ν = 0 := by simpa using h.eLpNorm_id_le
  have hz : ∫ z, ‖z‖ ^ 2 ∂ν = 0 := integral_eq_zero_of_ae
    (((eLpNorm_eq_zero_iff hq).1 h0).mono fun z hz ↦ by simp [show z = 0 from hz])
  exact one_ne_zero (h2.symm.trans hz)

end Moments

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {g u : Measure 𝕜}
  [IsProbabilityMeasure g] [IsProbabilityMeasure u] {p : ℝ≥0∞} {K : ℝ≥0}

/-- Rescaling the vectors by coefficients with a unit law does not change the second moment of a
random sum, almost surely, and this second moment is the same for all centred unimodular laws. -/
private theorem ae_lawNorm_two_smul_eq (hg : IsUnitLaw g) (hu : ∀ᵐ c ∂u, ‖c‖ = 1)
    (h0 : ∫ z, z ∂u = 0) {ι : Type*} [Fintype ι] (x : ι → H) :
    ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ g), u.lawNorm 2 (fun i ↦ z i • x i) = g.lawNorm 2 x := by
  have h2 : ∫ z, ‖z‖ ^ 2 ∂u = 1 := by
    rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (hu.mono fun z hz ↦ by simp [hz])]
    simp
  filter_upwards [Filter.eventually_all.2 fun i ↦ (measurePreserving_eval (fun _ : ι ↦ g)
    i).quasiMeasurePreserving.ae hg.ae_norm_eq_one] with z hz
  rw [lawNorm_two_eq_ofReal_sqrt h0 h2,
    lawNorm_two_eq_ofReal_sqrt hg.integral_id hg.integral_norm_sq]
  simp [norm_smul, hz]

/-- **Lower moment comparisons pass to unit laws.** Let `u` be a centred probability law of scalars
of norm one. If the second moments of its random sums in an inner product space are at most `K`
times their `p`-th moments, then the same holds for every unit probability law. -/
theorem MomentBound.two_left_of_isUnitLaw (h : MomentBound u H 2 p K) (hg : IsUnitLaw g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (h0 : ∫ z, z ∂u = 0) : MomentBound g H 2 p K := by
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦ ?_
  have hae := ae_lawNorm_two_smul_eq hg hu h0 x
  rcases eq_or_ne p 0 with rfl | hp
  · obtain ⟨z, hz⟩ := hae.exists
    rw [← hz]
    refine (h.lawNorm_le _).trans ?_
    rw [lawNorm_def, eLpNorm_exponent_zero
      (Continuous.aestronglyMeasurable (by fun_prop)), mul_zero]
    exact zero_le
  have hconst : eLpNorm (fun _ : Fin n → 𝕜 ↦ g.lawNorm 2 x) p (Measure.pi fun _ ↦ g) =
      g.lawNorm 2 x := by
    rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero _)]
    simp
  rw [lawNorm_eq_eLpNorm_lawNorm_smul (p := p) hg.symmetricLaw hu x, ← hconst]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p aestronglyMeasurable_const
    (hae.mono fun z hz ↦ by simpa only [eNorm_eq_self, ← hz] using h.lawNorm_le _)

/-- **Upper moment comparisons pass to unit laws.** Let `u` be a centred probability law of scalars
of norm one. If the `p`-th moments of its random sums in an inner product space are at most `K`
times their second moments, then the same holds for every unit probability law. -/
theorem MomentBound.two_right_of_isUnitLaw (h : MomentBound u H p 2 K) (hg : IsUnitLaw g)
    (hu : ∀ᵐ c ∂u, ‖c‖ = 1) (h0 : ∫ z, z ∂u = 0) : MomentBound g H p 2 K := by
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦ ?_
  rw [lawNorm_eq_eLpNorm_lawNorm_smul (p := p) hg.symmetricLaw hu x]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := K * g.lawNorm 2 x)
    (measurable_lawNorm_smul x).aestronglyMeasurable ?_).trans_eq (by simp)
  filter_upwards [ae_lawNorm_two_smul_eq hg hu h0 x] with z hz
  rw [eNorm_eq_self, ← hz]
  exact h.lawNorm_le _

end InnerProduct

end TauCeti

namespace MeasureTheory.Measure.IsUnitLaw

open TauCeti

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ν : Measure 𝕜}
  [IsProbabilityMeasure ν]

private theorem momentBound_map_ofReal {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    MomentBound (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) H (.ofReal q) (.ofReal p)
      (bestSignConstant q p) := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  have : IsScalarTower ℝ 𝕜 H := RestrictScalars.isScalarTower ℝ 𝕜 H
  refine momentBound_iff_forall_lawNorm_le.2 fun n x ↦ ?_
  simpa only [lawNorm_map_ofReal] using
    (momentBound_rademacherMeasure_bestSignConstant hp hq).lawNorm_le x

private theorem integral_id_map_ofReal :
    ∫ z, z ∂(rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) = 0 := by
  rw [integral_map RCLike.continuous_ofReal.measurable.aemeasurable (by fun_prop),
    integral_ofReal, integral_id_rademacherMeasure, RCLike.ofReal_zero]

private instance : IsProbabilityMeasure (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) :=
  (Measure.isProbabilityMeasure_map_iff
    RCLike.continuous_ofReal.measurable.aemeasurable).2 inferInstance

/-- For a unit probability law, in particular for uniform phases, the second moment of a random sum
in an inner product space is at most `bestSignConstant 2 p` times its `p`-th moment, for `0 < p`.
This is the universal constant for real signs. -/
theorem momentBound_two_left (hν : IsUnitLaw ν) {p : ℝ} (hp : 0 < p) :
    MomentBound ν H 2 (.ofReal p) (bestSignConstant 2 p) := by
  have h : MomentBound (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) H 2 (.ofReal p)
      (bestSignConstant 2 p) := by
    simpa using momentBound_map_ofReal (𝕜 := 𝕜) (H := H) hp two_pos
  exact h.two_left_of_isUnitLaw hν ae_norm_eq_one_map_ofReal_rademacherMeasure
    integral_id_map_ofReal

/-- For a unit probability law, in particular for uniform phases, the `q`-th moment of a random sum
in an inner product space is at most `bestSignConstant q 2` times its second moment, for `0 < q`.
This is the universal constant for real signs. -/
theorem momentBound_two_right (hν : IsUnitLaw ν) {q : ℝ} (hq : 0 < q) :
    MomentBound ν H (.ofReal q) 2 (bestSignConstant q 2) := by
  have h : MomentBound (rademacherMeasure.map (RCLike.ofReal : ℝ → 𝕜)) H (.ofReal q) 2
      (bestSignConstant q 2) := by
    simpa using momentBound_map_ofReal (𝕜 := 𝕜) (H := H) two_pos hq
  exact h.two_right_of_isUnitLaw hν ae_norm_eq_one_map_ofReal_rademacherMeasure
    integral_id_map_ofReal

end MeasureTheory.Measure.IsUnitLaw
