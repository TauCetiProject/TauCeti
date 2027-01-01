/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Moment
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.RandomSums.CoefficientLaw.Unit
import TauCeti.Probability.RandomSums.Norm.Semicontinuity
import TauCeti.Probability.RandomSums.UnitRandomization
import TauCeti.Probability.Distributions.Rademacher.ComplexContraction
import TauCeti.Probability.Distributions.Rademacher.Realization

/-!
# Comparing real signs and complex phases

On a complex normed space, the random norms with real signs and with uniform phases
bound each other up to a factor of `π / 2` at every moment from one to infinity.
The comparison uses complex contraction for signs
(`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_smul_le_pi_div_two_mul`). Since a unit probability
law over an `RCLike` field is the law of signs or of phases, the same two bounds hold for each of
them (`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure` and
`MeasureTheory.Measure.IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul`).

At any moment, upper and lower bounds for the sign norm of every coordinatewise
rotation pass to every real or complex unit probability law
(`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_of_forall_rotation` and
`MeasureTheory.Measure.IsUnitLaw.le_mul_lawNorm_of_forall_rotation`).
These estimates also transfer type and cotype tests
without a loss in the constant. For `0 < p < ∞`, in terms of the Rademacher moment
`K_p(x) = (𝔼_ε ‖∑ i, εᵢ xᵢ‖ ^ p) ^ (1 / p)`, an average over the sign cube, the upper bound reads
`MeasureTheory.Measure.IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le`. In this way
estimates that are proved for signs, by an argument over the integers, hold for the unit
probability law of either field.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open TauCeti TauCeti.Probability
open scoped ENNReal Real

namespace MeasureTheory.Measure

variable {ι : Type*} [Fintype ι] {s A C : ℝ≥0∞}

section UnitLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν]

-- Randomize a unit tuple by real signs embedded in the scalar field.
private theorem IsUnitLaw.lawNorm_eq_iterated (hν : IsUnitLaw ν) (x : ι → E) :
    lawNorm ν s x =
      eLpNorm (fun z : ι → 𝕜 ↦ lawNorm rademacherMeasure s (fun i ↦ z i • x i)) s
        (Measure.pi fun _ ↦ ν) := by
  simpa only [lawNorm_map_ofReal] using lawNorm_eq_eLpNorm_lawNorm_smul
    hν.symmetricLaw (ae_norm_eq_one_map_ofReal_rademacherMeasure (𝕜 := 𝕜)) x

/-- A common upper bound on the sign norms of all coordinatewise rotations bounds
the random norm with a unit probability law. -/
theorem IsUnitLaw.lawNorm_le_of_forall_rotation (hν : IsUnitLaw ν) (x : ι → E)
    (h : ∀ z : ι → 𝕜, (∀ i, ‖z i‖ = 1) →
      lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤ C) :
    lawNorm ν s x ≤ C := by
  have hm : Measurable fun z : ι → 𝕜 ↦ lawNorm rademacherMeasure s fun i ↦ z i • x i :=
    measurable_lawNorm_apply fun i ↦
      (by fun_prop : Continuous fun z : ι → 𝕜 ↦ z i • x i).stronglyMeasurable
  rw [hν.lawNorm_eq_iterated]
  refine (eLpNorm_le_of_ae_eNorm_bound (C := C) hm.aestronglyMeasurable ?_).trans_eq (by simp)
  filter_upwards [Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ = 1)
    fun _ ↦ hν.ae_norm_eq_one] with z hz
  simpa only [eNorm_eq_self] using h z hz

/-- A common lower bound on a multiple of the sign norm of every coordinatewise
rotation bounds the same multiple of the random norm with a unit probability law from below,
even for a zero multiplier. -/
theorem IsUnitLaw.le_mul_lawNorm_of_forall_rotation (hν : IsUnitLaw ν) (x : ι → E)
    (h : ∀ z : ι → 𝕜, (∀ i, ‖z i‖ = 1) →
      A ≤ C * lawNorm rademacherMeasure s (fun i ↦ z i • x i)) :
    A ≤ C * lawNorm ν s x := by
  by_cases hs : s = 0
  · subst s
    have h₀ := h (fun _ ↦ 1) (fun _ ↦ norm_one)
    simp only [one_smul, lawNorm_def] at h₀
    rw [eLpNorm_exponent_zero (Continuous.aestronglyMeasurable (by fun_prop)), mul_zero] at h₀
    exact h₀.trans bot_le
  rw [hν.lawNorm_eq_iterated]
  calc
    A = eLpNorm (fun _ : ι → 𝕜 ↦ A) s (Measure.pi fun _ ↦ ν) := by
      simp [eLpNorm_const _ hs (IsProbabilityMeasure.ne_zero _)]
    _ ≤ _ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' s aestronglyMeasurable_const
      filter_upwards [Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ = 1)
        fun _ ↦ hν.ae_norm_eq_one] with z hz
      simpa only [eNorm_eq_self] using h z hz

end UnitLaw

/-- Let `0 < p < ∞`. If the Rademacher `p`-th moments of all tuples `zᵢ • xᵢ` with `|zᵢ| = 1` are
at most `M`, then so is the random norm of `x` of order `p` with a unit probability law. -/
theorem IsUnitLaw.lawNorm_le_ofReal_of_forall_rademacherMoment_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    [DecidableEq ι] (hν : IsUnitLaw ν) {p : ℝ} (hp : 0 < p) {M : ℝ} (x : ι → E)
    (h : ∀ z : ι → 𝕜, (∀ i, ‖z i‖ = 1) → rademacherMoment p (fun i ↦ z i • x i) ≤ M) :
    ν.lawNorm (.ofReal p) x ≤ ENNReal.ofReal M := by
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  refine hν.lawNorm_le_of_forall_rotation x fun z hz ↦ ?_
  rw [lawNorm_rademacherMeasure hp]
  exact ENNReal.ofReal_le_ofReal (h z hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplying the vectors by complex scalars in the closed unit disc increases
the real-sign random norm by at most a factor of `π / 2` for moments at least one. -/
theorem lawNorm_rademacherMeasure_smul_le_pi_div_two_mul (hs : 1 ≤ s) (x : ι → E)
    {z : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) :
    lawNorm rademacherMeasure s (fun i ↦ z i • x i) ≤
      ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x := by
  have hi : iIndepFun (fun i (a : ι → ℝ) ↦ a i)
      (Measure.pi fun _ ↦ rademacherMeasure) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hsymm (i : ι) :
      ((Measure.pi fun _ : ι ↦ rademacherMeasure).map (fun a ↦ a i)).IsNegInvariant := by
    rw [(measurePreserving_eval (fun _ ↦ rademacherMeasure) i).map_eq]
    infer_instance
  simpa only [lawNorm_def, RCLike.real_smul_eq_coe_smul (K := ℂ), Complex.coe_algebraMap,
    mul_smul, smul_comm (z _) (_ : ℂ)] using hi.eLpNorm_sum_mul_smul_le_pi_div_two_mul
      (fun i ↦ (measurable_pi_apply i).aemeasurable) hsymm x hz hs

/-- The phase norm is at most `π / 2` times the real-sign norm for moments at least one. -/
theorem lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure (hs : 1 ≤ s) (x : ι → E) :
    lawNorm phaseLaw s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x :=
  isUnitLaw_phaseLaw.lawNorm_le_of_forall_rotation x fun _ hz ↦
    lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hs x fun i ↦ (hz i).le

/-- The real-sign norm is at most `π / 2` times the phase norm for moments at least one. -/
theorem lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw (hs : 1 ≤ s) (x : ι → E) :
    lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm phaseLaw s x := by
  refine isUnitLaw_phaseLaw.le_mul_lawNorm_of_forall_rotation x fun z hz ↦ ?_
  have hne (i : ι) : z i ≠ 0 := norm_ne_zero_iff.mp (by simp [hz])
  simpa only [inv_smul_smul₀ (hne _)] using
    lawNorm_rademacherMeasure_smul_le_pi_div_two_mul hs (fun i ↦ z i • x i)
      (z := fun i ↦ (z i)⁻¹) (fun i ↦ by simp [norm_inv, hz])

section UnitLaw

universe w

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν]

/-- Both comparisons of a unit probability law with real signs. No compatibility of the two scalar
actions is needed, since the real-sign norm does not depend on the real structure. -/
private theorem IsUnitLaw.lawNorm_le_and_rademacherMeasure_le (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    {κ : Type w} [Fintype κ] (x : κ → F) :
    lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x ∧
      lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x := by
  have hreal (i : NormedSpace ℝ F) : @lawNorm ℝ _ _ κ _ F _ i rademacherMeasure s x =
      eLpNorm (fun ε : κ → ℤˣ ↦ ∑ j, ε j • x j) s (uniformOn Set.univ) :=
    (@eLpNorm_sum_units_smul_eq_lawNorm_rademacherMeasure κ F _ _ i s x).symm
  rw [hreal]
  rcases IsUnitLaw.exists_lawNorm_eq_rademacherMeasure_or_phaseLaw.{w} hν F with ⟨_, h⟩ | ⟨_, h⟩
  · have hπ : 1 ≤ ENNReal.ofReal (π / 2) :=
      ENNReal.one_le_ofReal.2 Real.one_le_pi_div_two
    rw [h, hreal]
    exact ⟨le_mul_of_one_le_left' hπ, le_mul_of_one_le_left' hπ⟩
  · rw [h, ← hreal NormedSpace.complexToReal]
    exact ⟨lawNorm_phaseLaw_le_pi_div_two_mul_rademacherMeasure hs x,
      lawNorm_rademacherMeasure_le_pi_div_two_mul_phaseLaw hs x⟩

/-- The random norm with a unit probability law over an `RCLike` field is at most `π / 2` times the
real-sign norm, for moments at least one. -/
theorem IsUnitLaw.lawNorm_le_pi_div_two_mul_rademacherMeasure (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → F) : lawNorm ν s x ≤ ENNReal.ofReal (π / 2) * lawNorm rademacherMeasure s x :=
  (hν.lawNorm_le_and_rademacherMeasure_le hs x).1

/-- The real-sign norm is at most `π / 2` times the random norm with a unit probability law over an
`RCLike` field, for moments at least one. -/
theorem IsUnitLaw.lawNorm_rademacherMeasure_le_pi_div_two_mul (hν : IsUnitLaw ν) (hs : 1 ≤ s)
    (x : ι → F) : lawNorm rademacherMeasure s x ≤ ENNReal.ofReal (π / 2) * lawNorm ν s x :=
  (hν.lawNorm_le_and_rademacherMeasure_le hs x).2

end UnitLaw

end MeasureTheory.Measure
