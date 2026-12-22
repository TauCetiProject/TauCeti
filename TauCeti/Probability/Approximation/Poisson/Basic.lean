/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Topology.UnitInterval.NNReal

/-!
# Coupling a Bernoulli law with a Poisson law

The measure `bernoulliPoissonCoupling` transfers mass from the zero atom of
`ProbabilityTheory.poissonMeasure` to `(0, 0)` and pairs the remaining Poisson mass with `1`.
The theorem `isCoupling_bernoulliPoissonCoupling` identifies its marginals, and
`bernoulliPoissonCoupling_setOf_ne` computes the mass of the unequal pairs. Twice this mass,
`2 * p * (1 - exp (-p)) ≤ 2 * p ^ 2`, bounds `tvDist` between the two laws in the
library normalization, giving the one-summand step of Le Cam’s inequality. The subtraction is
justified by `smul_dirac_zero_le_poissonMeasure`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace TauCeti.Probability

/-- The domination needed for the local subtraction follows from
`smul_dirac_zero_le_poissonMeasure` after converting the transferred mass. -/
private theorem toNNReal_symm_smul_dirac_zero_le_poissonMeasure (p : I) :
    unitInterval.toNNReal (σ p) • dirac 0 ≤ poissonMeasure (unitInterval.toNNReal p) := by
  rw [ENNReal.smul_def, unitInterval.coe_toNNReal_symm, ← unitInterval.coe_toNNReal p]
  exact smul_dirac_zero_le_poissonMeasure _

/-- The coupling moves mass `1 - p` from the Poisson zero atom to `(0, 0)` and sends
the remaining mass at each `k` to `(1, k)`. -/
noncomputable def bernoulliPoissonCoupling (p : I) : Measure (ℕ × ℕ) :=
  unitInterval.toNNReal (σ p) • dirac (0, 0) +
    (poissonMeasure (unitInterval.toNNReal p) -
      unitInterval.toNNReal (σ p) • dirac 0).map (fun k ↦ (1, k))

/-- To evaluate `bernoulliPoissonCoupling p`, add the atom at `(0, 0)` to the Poisson mass
in the row with first coordinate `1`, after removing the transferred mass at `(1, 0)`.
Intentionally not `@[simp]`: it expands arbitrary sets into indicators and truncated subtraction,
whereas `bernoulliPoissonCoupling_setOf_ne` simplifies the disagreement event directly. -/
theorem bernoulliPoissonCoupling_apply (p : I) (s : Set (ℕ × ℕ)) :
    bernoulliPoissonCoupling p s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) (0, 0) +
        ((poissonMeasure (unitInterval.toNNReal p)) (Prod.mk 1 ⁻¹' s) -
          s.indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) (1, 0)) := by
  classical
  have hindicator :
      (Prod.mk 1 ⁻¹' s).indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) 0 =
        s.indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) (1, 0) :=
    Set.indicator_comp_right (Prod.mk 1) (g := fun _ ↦ ENNReal.ofReal (1 - (p : ℝ)))
  rw [bernoulliPoissonCoupling, add_apply,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.sub_apply MeasurableSet.of_discrete (toNNReal_symm_smul_dirac_zero_le_poissonMeasure p)]
  simp only [coe_nnreal_smul_apply, ← smul_eq_mul, Measure.dirac_apply,
    unitInterval.coe_toNNReal_symm, Set.smul_indicator_one_apply, hindicator]

/-- The marginals of `bernoulliPoissonCoupling p` are the Bernoulli law on `{0, 1}`
with success probability `p` and the Poisson law with rate `p`, respectively. -/
theorem isCoupling_bernoulliPoissonCoupling (p : I) :
    IsCoupling (bernoulliPoissonCoupling p) (bernoulliMeasure (1 : ℕ) 0 p)
      (poissonMeasure (unitInterval.toNNReal p)) := by
  let ν := poissonMeasure (unitInterval.toNNReal p) - unitInterval.toNNReal (σ p) • dirac 0
  have hle := toNNReal_symm_smul_dirac_zero_le_poissonMeasure p
  have hone : (unitInterval.toNNReal p : ℝ≥0∞) + (unitInterval.toNNReal (σ p) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]
  have hmass : ν univ = (unitInterval.toNNReal p : ℝ≥0∞) := by
    rw [Measure.sub_apply MeasurableSet.univ hle]
    simp only [measure_univ, coe_nnreal_smul_apply, mul_one]
    rw [← hone, ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]
  have hrow : IsCoupling (ν.map fun k ↦ (1, k)) (ν univ • dirac 1) ν :=
    isCoupling_map_prodMk_of_aemeasurable aemeasurable_const aemeasurable_id
      (Measure.map_const _ _) Measure.map_id
  have hfirst : unitInterval.toNNReal (σ p) • dirac 0 + ν univ • dirac 1 =
      bernoulliMeasure (1 : ℕ) 0 p := by
    rw [hmass, bernoulliMeasure_def, add_comm, ENNReal.smul_def (unitInterval.toNNReal p)]
  have hsecond : unitInterval.toNNReal (σ p) • dirac 0 + ν =
      poissonMeasure (unitInterval.toNNReal p) := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hle
  rw [← hfirst, ← hsecond]
  exact ((isCoupling_dirac_dirac (0 : ℕ) (0 : ℕ)).smul (unitInterval.toNNReal (σ p))).add hrow

/-- The Bernoulli–Poisson coupling is a probability measure by its Poisson marginal. -/
instance (p : I) : IsProbabilityMeasure (bernoulliPoissonCoupling p) :=
  (isCoupling_bernoulliPoissonCoupling p).isProbabilityMeasure_of_right

/-- The mass that `bernoulliPoissonCoupling` assigns to pairs with unequal
coordinates is `p * (1 - Real.exp (-p))`. -/
@[simp] theorem bernoulliPoissonCoupling_setOf_ne (p : I) :
    bernoulliPoissonCoupling p {z | z.1 ≠ z.2} =
      ENNReal.ofReal ((p : ℝ) * (1 - Real.exp (-(p : ℝ)))) := by
  have hpre : Prod.mk (1 : ℕ) ⁻¹' {z : ℕ × ℕ | z.1 ≠ z.2} = ({1} : Set ℕ)ᶜ := by
    ext k
    simp [ne_comm]
  have hdiag : (0, 0) ∉ {z : ℕ × ℕ | z.1 ≠ z.2} := by simp
  have hoff : (1, 0) ∈ {z : ℕ × ℕ | z.1 ≠ z.2} := by simp
  rw [bernoulliPoissonCoupling_apply, hpre, indicator_of_notMem hdiag,
    indicator_of_mem hoff, zero_add]
  rw [← ofReal_measureReal, probReal_compl_eq_one_sub (measurableSet_singleton 1),
    poissonMeasure_real_singleton]
  norm_num only [unitInterval.coe_toNNReal, pow_one, Nat.factorial_one, div_one]
  rw [← ENNReal.ofReal_sub _ (sub_nonneg.mpr (unitInterval.le_one p))]
  congr 1
  ring

/-- Real-valued disagreement probability of the Bernoulli–Poisson coupling. -/
@[simp] theorem bernoulliPoissonCoupling_real_setOf_ne (p : I) :
    (bernoulliPoissonCoupling p).real {z | z.1 ≠ z.2} = (p : ℝ) * (1 - Real.exp (-(p : ℝ))) := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (unitInterval.nonneg p))
  rw [measureReal_def, bernoulliPoissonCoupling_setOf_ne,
    ENNReal.toReal_ofReal (mul_nonneg (unitInterval.nonneg p) (sub_nonneg.mpr he))]

/-- The disagreement probability is exactly the excess of the Bernoulli mass at one. -/
theorem bernoulliPoissonCoupling_real_setOf_ne_eq_sub (p : I) :
    (bernoulliPoissonCoupling p).real {z | z.1 ≠ z.2} =
      p - (poissonMeasure (unitInterval.toNNReal p)).real {1} := by
  rw [bernoulliPoissonCoupling_real_setOf_ne, poissonMeasure_real_singleton]
  simp [mul_sub, mul_comm]

end TauCeti.Probability
