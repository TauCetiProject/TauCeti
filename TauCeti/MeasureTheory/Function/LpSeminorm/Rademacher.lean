/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# Randomized Lᵖ seminorms of finite families

`rademacherLpNorm d p μ` is the Lᵖ seminorm of the sum of the functions `d i` after
independent fair real signs have been inserted. It is defined by first taking the Lᵖ
seminorm on the original space and then on the finite sign cube. For a.e. strongly measurable
summands this is exactly the seminorm on the product measure.

Fixed sign changes preserve this quantity. Uniform upper bounds on the signed sums,
and uniform lower bounds in multiplied form, pass to the randomized seminorm. These
facts compare deterministic and randomized martingale transform tests without changing
their one-sided constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  (d : ι → Ω → E) (p : ℝ≥0∞) (μ : Measure Ω)

/-- The Lᵖ seminorm of a finite sum randomized by independent fair real signs, with
uniform probability on the sign cube. -/
def rademacherLpNorm : ℝ≥0∞ :=
  eLpNorm (fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) p
    (uniformOn Set.univ)

/-- The randomized seminorm is the iterated seminorm over the original space and the
uniform sign cube. -/
theorem rademacherLpNorm_def :
    rademacherLpNorm d p μ =
      eLpNorm (fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) p
        (uniformOn Set.univ) := (rfl)

/-- The randomized seminorm at exponent zero vanishes. -/
@[simp]
theorem rademacherLpNorm_exponent_zero : rademacherLpNorm d 0 μ = 0 := by
  rw [rademacherLpNorm_def,
    eLpNorm_exponent_zero StronglyMeasurable.of_discrete.aestronglyMeasurable]

/-- The zero family has randomized seminorm zero. -/
@[simp]
theorem rademacherLpNorm_zero : rademacherLpNorm (0 : ι → Ω → E) p μ = 0 := by
  simp [rademacherLpNorm_def]

/-- An empty randomized sum has seminorm zero. -/
@[simp]
theorem rademacherLpNorm_of_isEmpty [IsEmpty ι] : rademacherLpNorm d p μ = 0 := by
  simp [rademacherLpNorm_def]

/-- Almost-everywhere equality of every summand preserves the randomized seminorm. -/
theorem rademacherLpNorm_congr_ae {d' : ι → Ω → E} (h : ∀ i, d i =ᵐ[μ] d' i) :
    rademacherLpNorm d p μ = rademacherLpNorm d' p μ := by
  rw [rademacherLpNorm_def, rademacherLpNorm_def]
  congr 1
  funext ε
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [hω]

/-- For a.e. strongly measurable summands, randomization is the Lᵖ seminorm on the product
of the uniform sign cube and the original measure space. -/
theorem rademacherLpNorm_eq_eLpNorm_prod [SFinite μ]
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    rademacherLpNorm d p μ =
      eLpNorm (fun z : (ι → ℤˣ) × Ω ↦ ∑ i, z.1 i • d i z.2)
        p ((uniformOn Set.univ).prod μ) := by
  have hsum : AEStronglyMeasurable (fun z : (ι → ℤˣ) × Ω ↦ ∑ i, z.1 i • d i z.2)
      ((uniformOn Set.univ).prod μ) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact (StronglyMeasurable.of_discrete.comp_measurable
      ((measurable_pi_apply i).comp measurable_fst)).aestronglyMeasurable.smul
        ((hd i).comp_measurePreserving measurePreserving_snd)
  rw [rademacherLpNorm_def]
  exact (eLpNorm_prod_eq_eLpNorm_eLpNorm hsum).symm

/-- Deterministic real sign changes leave the randomized Lᵖ seminorm unchanged. -/
@[simp]
theorem rademacherLpNorm_units_smul (δ : ι → ℤˣ) :
    rademacherLpNorm (fun i ω ↦ δ i • d i ω) p μ = rademacherLpNorm d p μ := by
  rw [rademacherLpNorm_def, rademacherLpNorm_def]
  simpa only [Function.comp_def, Equiv.coe_mulRight, Pi.mul_apply, mul_smul] using
    (eLpNorm_comp_measurePreserving
      (StronglyMeasurable.of_discrete.aestronglyMeasurable :
        AEStronglyMeasurable (fun ε : ι → ℤˣ ↦
          eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) (uniformOn Set.univ))
      ((Equiv.mulRight δ).measurePreserving_uniformOn_univ .of_discrete) (p := p))

/-- A common upper bound for all signed sums bounds their randomized seminorm. -/
theorem rademacherLpNorm_le {K : ℝ≥0∞}
    (h : ∀ ε : ι → ℤˣ, eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤ K) :
    rademacherLpNorm d p μ ≤ K := by
  rw [rademacherLpNorm_def]
  calc _ ≤ eLpNorm (fun _ : ι → ℤˣ ↦ K) p (uniformOn Set.univ) :=
          eLpNorm_mono_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable
            (fun ε ↦ by simpa using h ε)
    _ ≤ K := by
      by_cases hp : p = 0
      · simp [hp, eLpNorm_exponent_zero aestronglyMeasurable_const]
      · simp [eLpNorm_const, hp]

/-- A common lower bound in multiplied form passes to randomization. The exponent is
nonzero so the seminorm of a constant on the sign probability space is that constant. -/
theorem le_mul_rademacherLpNorm {K C : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∀ ε : ι → ℤˣ, K ≤ C * eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) :
    K ≤ C * rademacherLpNorm d p μ := by
  calc K = eLpNorm (fun _ : ι → ℤˣ ↦ K) p (uniformOn Set.univ) := by
          simp [eLpNorm_const, hp]
    _ ≤ eLpNorm (fun ε : ι → ℤˣ ↦
          C * eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) p (uniformOn Set.univ) :=
        eLpNorm_mono_eNorm aestronglyMeasurable_const (fun ε ↦ by simpa using h ε)
    _ = C * rademacherLpNorm d p μ := by
        rw [eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable,
          rademacherLpNorm_def]

end TauCeti
