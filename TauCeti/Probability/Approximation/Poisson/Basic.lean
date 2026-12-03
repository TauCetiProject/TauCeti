/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Coupling a Bernoulli law with a Poisson law

The measure `bernoulliPoissonCoupling` transfers mass from the zero atom of
`ProbabilityTheory.poissonMeasure` to `(0, 0)` and pairs the remaining Poisson mass with `1`.
The theorem `isCoupling_bernoulliPoissonCoupling` identifies its marginals, and
`measure_ne_bernoulliPoissonCoupling` computes the mass of the unequal pairs.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace NNReal

/-- A point mass of size `max (1 - r) 0` at zero is dominated by the Poisson law of rate `r`. -/
theorem smul_dirac_zero_le_poissonMeasure (r : NNReal) :
    ENNReal.ofReal (1 - (r : ℝ)) • dirac 0 ≤ poissonMeasure r := by
  calc
    _ ≤ (Po(r) {0}) • dirac 0 := by
      have hexp : 1 - (r : ℝ) ≤ Real.exp (-(r : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(r : ℝ))]
      apply Measure.le_iff'.2
      intro s
      norm_num only [smul_apply, smul_eq_mul, poissonMeasure_singleton, pow_zero,
        mul_one, Nat.factorial_zero, div_one]
      gcongr
    _ = (poissonMeasure r).restrict {0} := by
      rw [Measure.restrict_singleton]
    _ ≤ _ := Measure.restrict_le_self

end NNReal

namespace TauCeti.Probability

/-- The coupling moves mass `1 - p` from the Poisson zero atom to `(0, 0)` and sends
the remaining mass at each `k` to `(1, k)`. -/
noncomputable def bernoulliPoissonCoupling (p : I) : Measure (ℕ × ℕ) :=
  ENNReal.ofReal (1 - (p : ℝ)) • dirac (0, 0) +
    (poissonMeasure (unitInterval.toNNReal p) -
      ENNReal.ofReal (1 - (p : ℝ)) • dirac 0).map (fun k ↦ (1, k))

/-- To evaluate `bernoulliPoissonCoupling p`, add the atom at `(0, 0)` to the Poisson mass
in the row with first coordinate `1`, after removing the transferred mass at `(1, 0)`. -/
@[simp] theorem bernoulliPoissonCoupling_apply (p : I) (s : Set (ℕ × ℕ)) :
    bernoulliPoissonCoupling p s =
      s.indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) (0, 0) +
        ((poissonMeasure (unitInterval.toNNReal p)) (Prod.mk 1 ⁻¹' s) -
          s.indicator (fun _ ↦ ENNReal.ofReal (1 - (p : ℝ))) (1, 0)) := by
  classical
  have hle : ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 ≤
      poissonMeasure (unitInterval.toNNReal p) :=
    (unitInterval.toNNReal p).smul_dirac_zero_le_poissonMeasure
  have : IsFiniteMeasure (ENNReal.ofReal (1 - (p : ℝ)) • dirac (0 : ℕ)) :=
    (dirac (0 : ℕ)).smul_finite ENNReal.ofReal_ne_top
  rw [bernoulliPoissonCoupling, add_apply,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.sub_apply MeasurableSet.of_discrete hle]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply, indicator_apply, mem_preimage,
    Pi.one_apply]
  split_ifs <;> simp only [mul_zero, mul_one]

/-- The marginals of `bernoulliPoissonCoupling p` are the Bernoulli law on `{0, 1}`
with success probability `p` and the Poisson law with rate `p`, respectively. -/
theorem isCoupling_bernoulliPoissonCoupling (p : I) :
    IsCoupling (bernoulliPoissonCoupling p) (bernoulliMeasure (1 : ℕ) 0 p)
      (poissonMeasure (unitInterval.toNNReal p)) := by
  have : IsFiniteMeasure (ENNReal.ofReal (1 - (p : ℝ)) • dirac (0 : ℕ)) :=
    (dirac (0 : ℕ)).smul_finite ENNReal.ofReal_ne_top
  have hle : ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 ≤ Po(unitInterval.toNNReal p) :=
    (unitInterval.toNNReal p).smul_dirac_zero_le_poissonMeasure
  have hzero : ENNReal.ofReal (1 - (p : ℝ)) = ↑(unitInterval.toNNReal (σ p)) := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hconst : Measurable (fun _ : ℕ ↦ (1 : ℕ)) := measurable_const
  have hid : Measurable (fun k : ℕ ↦ k) := measurable_id
  have hdirac : (ENNReal.ofReal (1 - (p : ℝ)) • dirac (0, 0) : Measure (ℕ × ℕ)).fst =
      ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 := by
    rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac]
  constructor
  · have hmass : (poissonMeasure (unitInterval.toNNReal p) -
        ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 : Measure ℕ) univ =
        (unitInterval.toNNReal p : ℝ≥0∞) := by
      have hone : (unitInterval.toNNReal p : ℝ≥0∞) + (unitInterval.toNNReal (σ p) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]
      rw [Measure.sub_apply MeasurableSet.univ hle]
      simp only [measure_univ, smul_apply, smul_eq_mul, mul_one, hzero]
      rw [← hone, ENNReal.add_sub_cancel_right ENNReal.coe_ne_top]
    have hfirst : (bernoulliPoissonCoupling p).fst =
        (ENNReal.ofReal (1 - (p : ℝ)) • dirac 0) +
          ((poissonMeasure (unitInterval.toNNReal p) -
            ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 : Measure ℕ).map (fun _ ↦ (1 : ℕ))) := by
      rw [bernoulliPoissonCoupling, Measure.fst_add, fst_map_prodMk hconst hid,
        Measure.map_const, hdirac]
    rw [hfirst, Measure.map_const, hmass]
    rw [bernoulliMeasure_def, add_comm, hzero]
    rfl
  · have hsecond : (bernoulliPoissonCoupling p).snd =
        ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 +
          (poissonMeasure (unitInterval.toNNReal p) -
            ENNReal.ofReal (1 - (p : ℝ)) • dirac 0 : Measure ℕ) := by
      rw [bernoulliPoissonCoupling, Measure.snd_add, snd_map_prodMk hconst hid, Measure.map_id']
      rw [Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac, add_comm]
    rw [hsecond, add_comm]
    exact Measure.sub_add_cancel_of_le hle

/-- The mass that `bernoulliPoissonCoupling` assigns to pairs with unequal
coordinates is `p * (1 - Real.exp (-p))`. -/
theorem measure_ne_bernoulliPoissonCoupling (p : I) :
    bernoulliPoissonCoupling p {z | z.1 ≠ z.2} =
      ENNReal.ofReal ((p : ℝ) * (1 - Real.exp (-(p : ℝ)))) := by
  have hpre : Prod.mk (1 : ℕ) ⁻¹' {z : ℕ × ℕ | z.1 ≠ z.2} = ({1} : Set ℕ)ᶜ := by
    ext k
    simp [ne_comm]
  have hdiag : (0, 0) ∉ {z : ℕ × ℕ | z.1 ≠ z.2} := by simp
  have hoff : (1, 0) ∈ {z : ℕ × ℕ | z.1 ≠ z.2} := by simp
  rw [bernoulliPoissonCoupling_apply, hpre, indicator_of_notMem hdiag,
    indicator_of_mem hoff, zero_add]
  rw [measure_compl (measurableSet_singleton 1) (measure_ne_top _ _),
    measure_univ, poissonMeasure_singleton]
  have hnonneg : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
  norm_num only [unitInterval.coe_toNNReal, pow_one, Nat.factorial_one, div_one]
  have hpois : 0 ≤ Real.exp (-(p : ℝ)) * (p : ℝ) :=
    mul_nonneg (Real.exp_nonneg _) (unitInterval.nonneg p)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpois, ← ENNReal.ofReal_sub _ hnonneg]
  congr 1
  ring

end TauCeti.Probability
