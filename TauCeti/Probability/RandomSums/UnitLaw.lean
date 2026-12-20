/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Scalar unit laws

`TauCeti.IsUnitLaw` describes a scalar measure supported on the unit scalars and invariant
under their multiplication. Among probability measures this condition determines a unique
law: real Rademacher signs over `ℝ`, and uniform phases over `ℂ`.

`TauCeti.Probability.phaseLaw` realizes the complex law by pushing Haar probability on the
period-one additive circle through its first Fourier character. Its product-law random
norm agrees with the existing Steinhaus moment. The abstract unit-law API gives finite
moments of every order, normalized scalar moments and zero expectation, so comparisons
can use one interface for signs and phases.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 2–14.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A scalar measure supported on the unit scalars and invariant under multiplication by
every scalar of norm one. Probability normalization is a separate hypothesis. -/
def IsUnitLaw (ν : Measure 𝕜) : Prop :=
  (∀ᵐ z ∂ν, ‖z‖ = 1) ∧ SymmetricLaw 𝕜 id ν

/-- The support and rotation-invariance characterization of a scalar unit law. -/
theorem isUnitLaw_iff (ν : Measure 𝕜) :
    IsUnitLaw ν ↔ (∀ᵐ z ∂ν, ‖z‖ = 1) ∧ SymmetricLaw 𝕜 id ν := Iff.rfl

/-- Unit-law scalars have modulus one almost everywhere. -/
theorem IsUnitLaw.ae_norm_eq_one {ν : Measure 𝕜} (hν : IsUnitLaw ν) :
    ∀ᵐ z ∂ν, ‖z‖ = 1 := hν.1

/-- Multiplication by a scalar unit preserves a unit law. -/
theorem IsUnitLaw.symmetricLaw {ν : Measure 𝕜} (hν : IsUnitLaw ν) :
    SymmetricLaw 𝕜 id ν := hν.2

/-- A scalar unit law has finite moments at every exponent, including infinity. -/
theorem IsUnitLaw.memLp {ν : Measure 𝕜} [IsFiniteMeasure ν] (hν : IsUnitLaw ν)
    (p : ℝ≥0∞) : MemLp id p ν :=
  MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (hν.ae_norm_eq_one.mono fun _ hz ↦ hz.le)

/-- Every nonzero scalar moment of a probability unit law is one. -/
@[simp]
theorem IsUnitLaw.eLpNorm_id {ν : Measure 𝕜} [IsProbabilityMeasure ν]
    (hν : IsUnitLaw ν) {p : ℝ≥0∞} (hp : p ≠ 0) : eLpNorm id p ν = 1 := by
  have heq : eLpNorm id p ν = eLpNorm (fun _ : 𝕜 ↦ (1 : ℝ)) p ν :=
    eLpNorm_congr_norm_ae measurable_id.aestronglyMeasurable aestronglyMeasurable_const
      (hν.ae_norm_eq_one.mono fun _ hz ↦ by simpa using hz)
  rw [heq, eLpNorm_const _ hp (NeZero.ne ν)]
  simp

/-- Scalar unit laws are centered, even without probability normalization. -/
theorem IsUnitLaw.integral_id {ν : Measure 𝕜} (hν : IsUnitLaw ν) :
    ∫ z, z ∂ν = 0 := by
  have heq := (symmetricLaw_iff.mp hν.symmetricLaw (-1) (by simp)).integral_eq
  simp only [id_eq, neg_one_smul] at heq
  rw [integral_neg] at heq
  exact neg_eq_self.mp heq

/-- Two probability unit laws over the same field coincide. -/
theorem IsUnitLaw.eq {μ ν : Measure 𝕜} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : IsUnitLaw μ) (hν : IsUnitLaw ν) : μ = ν := by
  have hmix {ρ σ : Measure 𝕜} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
      (hρ : IsUnitLaw ρ) (hσ : IsUnitLaw σ) :
      (ρ.prod σ).map (fun z ↦ z.1 * z.2) = σ := by
    have hmap := Measure.map_uncurry_prod_eq_bind_map ρ σ
      (f := fun a b ↦ a * b) (by fun_prop)
    simp only [Function.uncurry_def] at hmap
    rw [hmap]
    calc
      _ = ρ.bind (fun _ ↦ σ) := Measure.bind_congr_right <|
        hρ.ae_norm_eq_one.mono fun a ha ↦ by
          simpa only [smul_eq_mul, id_eq, Measure.map_id] using
            (symmetricLaw_iff.mp hσ.symmetricLaw a ha).map_eq
      _ = σ := by simp [Measure.bind_const]
  calc
    μ = (ν.prod μ).map (fun z ↦ z.1 * z.2) := (hmix hν hμ).symm
    _ = (μ.prod ν).map (fun z ↦ z.1 * z.2) := by
      rw [← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
      congr 1
      funext z
      exact mul_comm _ _
    _ = ν := hmix hμ hν

namespace Probability

/-- The scalar law of a uniform complex phase: the first Fourier character of Haar
probability on the period-one circle. -/
def phaseLaw : Measure ℂ :=
  (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1)

/-- The pushforward formula defining the uniform scalar phase law. -/
theorem phaseLaw_def : phaseLaw =
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).map (AddCircle.fourier 1) := (rfl)

/-- The uniform scalar phase law is a probability measure. -/
instance phaseLaw_probability : IsProbabilityMeasure phaseLaw := by
  rw [phaseLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The Rademacher distribution is the real scalar unit law. -/
theorem isUnitLaw_rademacherMeasure : IsUnitLaw rademacherMeasure := by
  refine ⟨?_, symmetricLaw_real_iff.2 ⟨aemeasurable_id, ?_⟩⟩
  · exact (HasLaw.id (μ := rademacherMeasure)).ae_norm_eq_one_of_rademacherMeasure
  · simpa only [Measure.map_id] using (inferInstance : rademacherMeasure.IsNegInvariant)

/-- The uniform scalar phase distribution is the complex scalar unit law. -/
theorem isUnitLaw_phaseLaw : IsUnitLaw phaseLaw := by
  have hm : Measurable (AddCircle.fourier (T := (1 : ℝ)) 1) := by fun_prop
  refine ⟨?_, ?_⟩
  · rw [phaseLaw_def]
    exact (ae_map_iff hm.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)).2 (.of_forall fun t ↦ by
      simp only [AddCircle.fourier_one, Circle.norm_coe])
  · apply symmetricLaw_iff.mpr
    intro a ha
    let u : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha⟩
    let t := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm u
    have ht : (t.toCircle : ℂ) = a := by
      rw [← AddCircle.homeomorphCircle_apply one_ne_zero t]
      exact congrArg (fun z : Circle ↦ (z : ℂ))
        ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply u)
    have heq : (fun z : AddCircle (1 : ℝ) ↦ a * AddCircle.fourier 1 z) =
        (AddCircle.fourier 1) ∘ (t + ·) := by
      funext z
      simp only [Function.comp_apply, AddCircle.fourier_one, AddCircle.toCircle_add,
        Circle.coe_mul, ht]
    refine ⟨by fun_prop, aemeasurable_id, ?_⟩
    rw [phaseLaw_def, Measure.map_map (by fun_prop) hm]
    simp only [Function.comp_def, smul_eq_mul, id_eq]
    rw [heq, ← Measure.map_map hm (measurable_const_add t),
      (measurePreserving_add_left AddCircle.haarAddCircle t).map_eq, Measure.map_id]

end Probability

/-- On probability measures, the real unit-law condition characterizes fair signs. -/
@[simp]
theorem isUnitLaw_real_iff {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    IsUnitLaw ν ↔ ν = Probability.rademacherMeasure := by
  constructor
  · exact fun hν ↦ hν.eq Probability.isUnitLaw_rademacherMeasure
  · rintro rfl
    exact Probability.isUnitLaw_rademacherMeasure

/-- On probability measures, the complex unit-law condition characterizes uniform phases. -/
@[simp]
theorem isUnitLaw_complex_iff {ν : Measure ℂ} [IsProbabilityMeasure ν] :
    IsUnitLaw ν ↔ ν = Probability.phaseLaw := by
  constructor
  · exact fun hν ↦ hν.eq Probability.isUnitLaw_phaseLaw
  · rintro rfl
    exact Probability.isUnitLaw_phaseLaw

end TauCeti

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The product-law phase norm is the norm of the usual Fourier-character sum on the
period-one torus, at every extended moment exponent. -/
theorem lawNorm_phaseLaw {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : ι → E) :
    lawNorm TauCeti.Probability.phaseLaw p x =
      eLpNorm (fun t : ι → AddCircle (1 : ℝ) ↦
        ∑ i, AddCircle.fourier 1 (t i) • x i) p volume := by
  have hm : Measurable (AddCircle.fourier (T := (1 : ℝ)) 1) := by fun_prop
  rw [lawNorm_def, TauCeti.Probability.phaseLaw_def,
    ← Measure.pi_map_pi (fun _ : ι ↦ hm.aemeasurable)]
  have hc : Continuous (fun z : ι → ℂ ↦ ∑ i, z i • x i) := by fun_prop
  have hq : Measurable (fun t : ι → AddCircle (1 : ℝ) ↦ fun i ↦
      AddCircle.fourier 1 (t i)) := .of_eval fun i ↦ hm.comp (measurable_pi_apply i)
  rw [eLpNorm_map_measure hc.aestronglyMeasurable hq.aemeasurable]
  rw [← TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rfl

/-- The scalar phase product law recovers the existing finite Steinhaus moment,
including for exponents below one. -/
theorem lawNorm_phaseLaw_eq_ofReal_steinhausMoment {n : ℕ} (p : ℝ) (x : Fin n → E) :
    lawNorm TauCeti.Probability.phaseLaw (ENNReal.ofReal p) x =
      ENNReal.ofReal (TauCeti.steinhausMoment p x) := by
  rw [TauCeti.steinhausMoment_def, ← lawNorm_phaseLaw]
  exact (ENNReal.ofReal_toReal
    ((TauCeti.Probability.isUnitLaw_phaseLaw.memLp _).lawNorm_ne_top x)).symm

end MeasureTheory.Measure
