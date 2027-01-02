/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Measure.Dirac

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The Gibbs law of an energy on a finite set

For an energy `U : S → ℝ` on a finite set `S` and an inverse temperature `β : ℝ`, the Gibbs law
`TauCeti.gibbs U β`, written `π_β`, gives each point `x` the mass
`exp (-β U x) / ∑ y, exp (-β U y)`, and each set the sum of the masses of its points
(`TauCeti.gibbs_apply`). It is the finite Boltzmann measure
(`TauCeti.finiteBoltzmannMeasure`) of the weight `exp (-β U)` on the whole of `S`, and it is
Mathlib's exponential tilt of the counting measure by `-β U` (`TauCeti.gibbs_eq_tilted`). It is a
probability measure as soon as `S` is nonempty, and every point has positive mass
(`TauCeti.gibbs_real_singleton_pos`); for every σ-algebra, each set that contains a point has
positive mass (`TauCeti.gibbs_pos_of_mem`). At `β = 0` it is the uniform law
(`TauCeti.gibbs_zero_right`), it does not change when a constant is added to the energy
(`TauCeti.gibbs_add_const`), and changing the sign of `β` amounts to changing the sign of `U`
(`TauCeti.gibbs_neg_right`). Relabelling the points along a measurable bijection `e` carries the
Gibbs law of `U ∘ e` to the Gibbs law of `U` (`TauCeti.map_gibbs_comp`).

As a function of `β`, the mass of a point `x` is differentiable, with derivative
`π_β{x} (∑ y, π_β{y} U y - U x)`: the mass grows with `β` exactly when `U x` lies below the mean
energy (`TauCeti.hasDerivAt_gibbs_real_singleton`). When `U` takes values in `[a, b]`, the
derivative is at most `b - a` in absolute value (`TauCeti.abs_deriv_gibbs_real_singleton_le`), so
the mass is `(b - a)`-Lipschitz in `β` (`TauCeti.lipschitzWith_gibbs_real_singleton`).

Gibbs laws are the stationary laws of the Metropolis and Glauber dynamics, and the target laws of
simulated annealing: as `β → ∞` the law `π_β` concentrates on the minimisers of `U`. The
Curie–Weiss model is the Gibbs law of a mean-field Ising energy.

## References

* D. Mitra, F. Romeo and A. Sangiovanni-Vincentelli, *Convergence and finite-time behavior of
  simulated annealing*, Advances in Applied Probability 18 (1986), 747–771, Section 3, where the
  derivative is equation (3.8), written in the temperature `T = 1 / β`.
-/

public section

open MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [MeasurableSpace S]

/-! ### Definition and point masses -/

section Finite

variable [Finite S]

/-- The Gibbs law `π_β` of an energy `U` on a finite set `S` at inverse temperature `β`: the
measure giving each point `x` the mass `exp (-β U x) / ∑ y, exp (-β U y)`
(`TauCeti.gibbs_singleton`). It is the finite Boltzmann measure of the weight `exp (-β U)` on
`Set.univ`, and the exponential tilt of the counting measure by `-β U`
(`TauCeti.gibbs_eq_tilted`). It is a probability measure when `S` is nonempty, and the zero
measure when `S` is empty. -/
noncomputable def gibbs (U : S → ℝ) (β : ℝ) : Measure S :=
  finiteBoltzmannMeasure Set.finite_univ fun x ↦ exp (-(β * U x))

theorem gibbs_def (U : S → ℝ) (β : ℝ) :
    gibbs U β = finiteBoltzmannMeasure Set.finite_univ fun x ↦ exp (-(β * U x)) :=
  (rfl)

instance isProbabilityMeasure_gibbs [Nonempty S] (U : S → ℝ) (β : ℝ) :
    IsProbabilityMeasure (gibbs U β) :=
  isProbabilityMeasure_finiteBoltzmannMeasure _ (fun _ _ ↦ (exp_pos _).le)
    (Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨Classical.arbitrary S, by simp⟩)

/-- **The Gibbs law does not change when a constant is added to the energy**: the factor
`exp (-β c)` cancels between the weights and their sum. -/
theorem gibbs_add_const (U : S → ℝ) (c β : ℝ) : gibbs (fun x ↦ U x + c) β = gibbs U β := by
  have h (x : S) : exp (-(β * (U x + c))) = exp (-(β * c)) * exp (-(β * U x)) := by
    rw [← exp_add]
    ring_nf
  simp_rw [gibbs_def, h]
  exact finiteBoltzmannMeasure_const_mul _ _ (exp_pos _).ne'

/-- **The Gibbs law is transported along measurable bijections.** Relabelling the points of `S` by
a measurable bijection `e : S ≃ S'` carries the Gibbs law of the energy `U ∘ e` to the Gibbs law of
`U`. The inverse of `e` need not be measurable. -/
theorem map_gibbs_comp {S' : Type*} [MeasurableSpace S'] [Finite S'] {e : S ≃ S'}
    (he : Measurable e) (U : S' → ℝ) (β : ℝ) : (gibbs (U ∘ e) β).map e = gibbs U β := by
  rw [gibbs_def, gibbs_def]
  exact map_finiteBoltzmannMeasure_of_bijOn _ _ he (Set.bijOn_univ.2 e.bijective) fun _ _ ↦ (rfl)

/-- **Reversing the sign of the inverse temperature reverses the sign of the energy**: the Gibbs
law of `U` at `-β` is the Gibbs law of `-U` at `β`. -/
theorem gibbs_neg_right (U : S → ℝ) (β : ℝ) : gibbs U (-β) = gibbs (fun x ↦ -U x) β := by
  simp_rw [gibbs_def, neg_mul, mul_neg]

end Finite

section Fintype

variable [Fintype S]

/-- The Gibbs law is the weighted sum of the point masses, with weights
`exp (-β U x) / ∑ y, exp (-β U y)`. -/
theorem gibbs_eq_sum_smul_dirac (U : S → ℝ) (β : ℝ) :
    gibbs U β =
      ∑ x, ENNReal.ofReal (exp (-(β * U x)) / ∑ y, exp (-(β * U y))) • Measure.dirac x := by
  rw [gibbs_def, finiteBoltzmannMeasure_def, Set.Finite.toFinset_univ]

omit [MeasurableSpace S] in
private theorem sum_exp_neg_mul_pos (U : S → ℝ) (β : ℝ) (x : S) :
    0 < ∑ y, exp (-(β * U y)) :=
  Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨x, Finset.mem_univ x⟩

variable [MeasurableSingletonClass S]

/-- The mass of a point under the Gibbs law. -/
theorem gibbs_singleton (U : S → ℝ) (β : ℝ) (x : S) :
    gibbs U β {x} = ENNReal.ofReal (exp (-(β * U x)) / ∑ y, exp (-(β * U y))) := by
  rw [gibbs_def, finiteBoltzmannMeasure_singleton _ _ (Set.mem_univ x), Set.Finite.toFinset_univ]

/-- The mass of a set under the Gibbs law is the sum of the masses of its points. -/
theorem gibbs_apply (U : S → ℝ) (β : ℝ) (A : Set S) :
    gibbs U β A =
      ∑ x, A.indicator (fun x ↦ ENNReal.ofReal (exp (-(β * U x)) / ∑ y, exp (-(β * U y)))) x := by
  rw [gibbs_def, finiteBoltzmannMeasure_apply, Set.Finite.toFinset_univ]

/-- The mass of a point under the Gibbs law, as a real number. -/
theorem gibbs_real_singleton (U : S → ℝ) (β : ℝ) (x : S) :
    (gibbs U β).real {x} = exp (-(β * U x)) / ∑ y, exp (-(β * U y)) := by
  rw [measureReal_def, gibbs_singleton, ENNReal.toReal_ofReal
    (div_nonneg (exp_pos _).le (sum_exp_neg_mul_pos U β x).le)]

/-! ### Dependence on the inverse temperature -/

/-- **The derivative of a point mass in the inverse temperature**: the mass of `x` has derivative
`π_β{x} (∑ y, π_β{y} U y - U x)`, the mass times the excess of the mean energy over `U x`. -/
theorem hasDerivAt_gibbs_real_singleton (U : S → ℝ) (β : ℝ) (x : S) :
    HasDerivAt (fun β ↦ (gibbs U β).real {x})
      ((gibbs U β).real {x} * (∑ y, (gibbs U β).real {y} * U y - U x)) β := by
  have he (y : S) : HasDerivAt (fun β ↦ exp (-(β * U y))) (exp (-(β * U y)) * -U y) β := by
    simpa using ((hasDerivAt_mul_const (U y)).neg).exp
  have hZ := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ he y
  have hZ₀ := (sum_exp_neg_mul_pos U β x).ne'
  simp_rw [gibbs_real_singleton]
  convert (he x).div hZ hZ₀ using 1
  have hmean : ∑ y, exp (-(β * U y)) / (∑ z, exp (-(β * U z))) * U y =
      (∑ y, exp (-(β * U y)) * U y) / ∑ z, exp (-(β * U z)) := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  simp_rw [hmean, mul_neg, Finset.sum_neg_distrib]
  field_simp
  ring

end Fintype

section Finite

variable [Finite S]

/-- The Gibbs law is a measurable function of the energies. -/
@[fun_prop]
theorem measurable_gibbs (β : ℝ) : Measurable fun U : S → ℝ ↦ gibbs U β := by
  have := Fintype.ofFinite S
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  simp only [gibbs_eq_sum_smul_dirac, sum_apply, smul_apply, smul_eq_mul]
  fun_prop

/-- The Gibbs law gives positive mass to every set that contains a point, for every σ-algebra:
the atom at the point alone has positive mass. -/
theorem gibbs_pos_of_mem (U : S → ℝ) (β : ℝ) {s : Set S} {x : S} (hx : x ∈ s) :
    0 < gibbs U β s := by
  cases nonempty_fintype S
  rw [gibbs_eq_sum_smul_dirac, FunLike.coe_sum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ x))
  rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem hx, mul_one]
  exact ENNReal.ofReal_pos.2 (div_pos (exp_pos _) (sum_exp_neg_mul_pos U β x))

/-- Every point has positive mass under the Gibbs law. -/
theorem gibbs_singleton_pos (U : S → ℝ) (β : ℝ) (x : S) : 0 < gibbs U β {x} :=
  gibbs_pos_of_mem U β (Set.mem_singleton x)

end Finite

section FiniteSingleton

variable [Finite S] [MeasurableSingletonClass S]

/-- Every point has positive mass under the Gibbs law. -/
theorem gibbs_real_singleton_pos (U : S → ℝ) (β : ℝ) (x : S) : 0 < (gibbs U β).real {x} := by
  cases nonempty_fintype S
  rw [gibbs_real_singleton]
  exact div_pos (exp_pos _) (sum_exp_neg_mul_pos U β x)

/-- **The Gibbs law is an exponential tilt of the counting measure**, by the potential `-β U`. -/
theorem gibbs_eq_tilted (U : S → ℝ) (β : ℝ) :
    gibbs U β = Measure.count.tilted fun x ↦ -(β * U x) := by
  cases nonempty_fintype S
  refine Measure.ext_iff_singleton.2 fun x ↦ ?_
  rw [gibbs_singleton, tilted_singleton, integral_count, Measure.count_singleton, mul_one]

/-- **At infinite temperature the Gibbs law is uniform.** -/
@[simp]
theorem gibbs_zero_right (U : S → ℝ) : gibbs U 0 = uniformOn Set.univ := by
  simp only [gibbs_def, zero_mul, neg_zero, exp_zero]
  exact finiteBoltzmannMeasure_const_eq_uniformOn _ one_ne_zero

/-! ### Lipschitz dependence on the inverse temperature -/

/-- **The point masses of the Gibbs law vary slowly with the inverse temperature.** If the
energy takes values in `[a, b]`, then the derivative in `β` of each point mass is at most
`b - a` in absolute value. -/
theorem abs_deriv_gibbs_real_singleton_le {U : S → ℝ} {a b : ℝ} (ha : ∀ y, a ≤ U y)
    (hb : ∀ y, U y ≤ b) (β : ℝ) (x : S) :
    |deriv (fun β ↦ (gibbs U β).real {x}) β| ≤ b - a := by
  cases nonempty_fintype S
  rw [(hasDerivAt_gibbs_real_singleton U β x).deriv]
  have : Nonempty S := ⟨x⟩
  set μ := gibbs U β
  have hμ (y : S) : 0 ≤ μ.real {y} := (gibbs_real_singleton_pos U β y).le
  -- The mean energy is a convex combination of values in `[a, b]`.
  obtain ⟨hlo, hhi⟩ : ∑ y, μ.real {y} * U y ∈ Set.Icc a b :=
    (convex_Icc a b).sum_mem (fun y _ ↦ hμ y) (by simp [μ]) fun y _ ↦ ⟨ha y, hb y⟩
  have hdiff : |∑ y, μ.real {y} * U y - U x| ≤ b - a :=
    abs_sub_le_iff.2 ⟨by linarith [ha x], by linarith [hb x]⟩
  rw [abs_mul, abs_of_nonneg (hμ x)]
  calc μ.real {x} * |∑ y, μ.real {y} * U y - U x| ≤ 1 * (b - a) :=
        mul_le_mul measureReal_le_one hdiff (abs_nonneg _) zero_le_one
    _ = b - a := one_mul _

/-- **The point masses of the Gibbs law are Lipschitz in the inverse temperature.** If the energy
takes values in `[a, b]`, then `β ↦ π_β{x}` is `(b - a)`-Lipschitz. -/
theorem lipschitzWith_gibbs_real_singleton {U : S → ℝ} {a b : ℝ} (ha : ∀ y, a ≤ U y)
    (hb : ∀ y, U y ≤ b) (x : S) :
    LipschitzWith (b - a).toNNReal fun β ↦ (gibbs U β).real {x} := by
  cases nonempty_fintype S
  exact lipschitzWith_of_nnNorm_deriv_le
    (fun β ↦ (hasDerivAt_gibbs_real_singleton U β x).differentiableAt) fun β ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_toNNReal']
      exact (abs_deriv_gibbs_real_singleton_le ha hb β x).trans (le_max_left _ _)

end FiniteSingleton

end TauCeti
