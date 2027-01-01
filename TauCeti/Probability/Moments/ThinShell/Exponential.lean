/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.ThinShell.Basic
public import TauCeti.MeasureTheory.Measure.LogConcave
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.NormNum.NatFactorial
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.LogConcave
import TauCeti.Probability.Moments.ThinShell.Product

/-!
# Thin-shell quantities of independent centred exponential coordinates

Let `E_i` be independent standard exponential variables. The law of `(E_i - 1)_i` on
`EuclideanSpace ℝ ι` is an isotropic log-concave probability measure. The coordinates have third
moment `2` and fourth moment `9`, so in dimension `n` the thin-shell variance is `8 n` and the
directional thin-shell width is `2` for `n ≥ 1`. So, over all isotropic log-concave probability
measures in a given positive dimension `n`, an upper bound for `thinShellVar μ / n` is at least `8`
and an upper bound for `directionalThinShellWidth μ` is at least `2`.

## Main definitions

* `TauCeti.centeredExpProduct ι`: the law of independent centred standard exponential coordinates.

## Main results

* `TauCeti.hasLogConcaveDensity_centeredExpProduct`,
  `TauCeti.isCenteredWithCovariance_centeredExpProduct`: it is log-concave and isotropic.
* `TauCeti.thinShellVar_centeredExpProduct`: its thin-shell variance is `8 n`.
* `TauCeti.directionalThinShellWidth_centeredExpProduct`: its directional width is `2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module

namespace TauCeti

/-- The centred standard exponential law on `ℝ`: the law of `E - 1` for `E` standard
exponential. -/
private def centeredExp : Measure ℝ := (expMeasure 1).map (· + (-1))

private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

private instance : IsProbabilityMeasure centeredExp := by
  rw [centeredExp]
  infer_instance

/-- The moments of the centred standard exponential law, by the binomial formula. -/
private theorem integral_pow_centeredExp (k : ℕ) :
    ∫ x, x ^ k ∂centeredExp =
      ∑ m ∈ Finset.range (k + 1), (m.factorial : ℝ) * (-1) ^ (k - m) * k.choose m := by
  rw [centeredExp, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [add_pow]
  rw [integral_finsetSum _ fun m _ ↦
    ((Probability.integrable_pow_expMeasure m).mul_const _).mul_const _]
  simp [integral_mul_const, Probability.integral_pow_expMeasure one_pos]

private theorem integral_id_centeredExp : ∫ x, x ∂centeredExp = 0 := by
  simpa [Finset.sum_range_succ] using integral_pow_centeredExp 1

private theorem integral_sq_centeredExp : ∫ x, x ^ 2 ∂centeredExp = 1 := by
  rw [integral_pow_centeredExp]
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

private theorem integral_pow_three_centeredExp : ∫ x, x ^ 3 ∂centeredExp = 2 := by
  rw [integral_pow_centeredExp]
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

private theorem integral_pow_four_centeredExp : ∫ x, x ^ 4 ∂centeredExp = 9 := by
  rw [integral_pow_centeredExp]
  norm_num [Finset.sum_range_succ, Nat.factorial, Nat.choose]

private theorem integrable_pow_centeredExp (k : ℕ) :
    Integrable (fun x ↦ x ^ k) centeredExp :=
  ((((Probability.hasLogConcaveDensity_expMeasure 1).map_add_right (-1)).memLp_id k
    (by simp)).integrable_norm_pow').mono (by fun_prop) (.of_forall fun x ↦ by simp)

variable (ι : Type*) [Fintype ι]

/-- The law on `EuclideanSpace ℝ ι` of a vector `(E_i - 1)_i`, for independent standard exponential
variables `E_i`. -/
def centeredExpProduct : Measure (EuclideanSpace ℝ ι) :=
  (Measure.pi fun _ : ι ↦ (expMeasure 1).map (· + (-1))).map (WithLp.toLp 2)

theorem centeredExpProduct_def :
    centeredExpProduct ι =
      (Measure.pi fun _ : ι ↦ (expMeasure 1).map (· + (-1))).map (WithLp.toLp 2) := (rfl)

private theorem centeredExpProduct_eq :
    centeredExpProduct ι = (Measure.pi fun _ : ι ↦ centeredExp).map (WithLp.toLp 2) := (rfl)

instance : IsProbabilityMeasure (centeredExpProduct ι) := by
  rw [centeredExpProduct_eq]
  infer_instance

/-- The law of independent centred exponential coordinates is log-concave. -/
theorem hasLogConcaveDensity_centeredExpProduct :
    (centeredExpProduct ι).HasLogConcaveDensity volume :=
  centeredExpProduct_eq ι ▸ hasLogConcaveDensity_map_toLp_pi fun _ ↦
    (Probability.hasLogConcaveDensity_expMeasure 1).map_add_right (-1)

/-- The law of independent centred exponential coordinates is isotropic. -/
theorem isCenteredWithCovariance_centeredExpProduct :
    IsCenteredWithCovariance id LinearMap.id (centeredExpProduct ι) :=
  centeredExpProduct_eq ι ▸ isCenteredWithCovariance_map_toLp_pi (fun _ ↦ integral_id_centeredExp)
    fun _ ↦ integral_sq_centeredExp

/-- The thin-shell variance of `n` independent centred exponential coordinates is `8 n`. -/
@[simp] theorem thinShellVar_centeredExpProduct :
    (centeredExpProduct ι).thinShellVar = 8 * Fintype.card ι := by
  rw [centeredExpProduct_eq, thinShellVar_map_toLp_pi (fun _ ↦ integral_sq_centeredExp)
    fun _ ↦ integrable_pow_centeredExp 4]
  norm_num [integral_pow_four_centeredExp, mul_comm]

/-- The directional thin-shell width of independent centred exponential coordinates is `2` in every
positive dimension. -/
@[simp] theorem directionalThinShellWidth_centeredExpProduct [Nonempty ι] :
    (centeredExpProduct ι).directionalThinShellWidth = 2 := by
  rw [centeredExpProduct_eq, directionalThinShellWidth_map_toLp_pi_const integral_id_centeredExp
    (integrable_pow_centeredExp 3), integral_pow_three_centeredExp]
  norm_num

end TauCeti
