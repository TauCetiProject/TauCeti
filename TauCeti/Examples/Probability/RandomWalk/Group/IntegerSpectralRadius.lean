/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.GroupTheory.Amenable.Int
public import TauCeti.Probability.RandomWalk.Group.AvezEntropy
public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Examples.Probability.RandomWalk.Group.FundamentalInequality
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.RandomWalk.Group.NearestNeighbor

/-!
# Avez's lower bound and Kesten's criterion on the integers

The simple random walk on `ℤ` has spectral radius `ρ = 1` and Avez entropy `h = 0`, so Avez's lower
bound `2 log (1 / ρ) ≤ h`
(`MeasureTheory.Measure.two_mul_log_inv_walkSpectralRadius_le_avezEntropy`) is the equality `0 = 0`.

Two further walks test the hypotheses of Kesten's criterion
(`TauCeti.walkSpectralRadius_eq_iff_hasFoelnerSets`): for a nonnegative symmetric step function
with finite total mass whose support generates the group, `ρ` is the total mass exactly when the
group has Følner sets.

* The walk that always steps to the right has `ρ = 0`, although its step generates `ℤ`, has total
  mass one, and `ℤ` has Følner sets. So the symmetry of the step function cannot be dropped.
* The walk with weight `1` at each of `1` and `-1` has total mass `2` and `ρ = 2`.

The group `ℤ` is written multiplicatively, as `Multiplicative ℤ`, since random walks are defined on
multiplicative monoids.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.6, p. 473, and Notes §6.10, p. 224.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval

namespace TauCeti.Examples.RandomWalk

/-- The simple random walk on `ℤ` has spectral radius `1`. -/
theorem walkSpectralRadius_bernoulliMeasure_half :
    walkSpectralRadius (fun g ↦ (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1)) half).real {g}) = 1 := by
  rw [← mul_one_div_cancel (two_ne_zero (α := ℝ)),
    ← walkSpectralRadius_single_add_single_inv (Multiplicative.ofAdd (1 : ℤ)) one_half_pos.le]
  congr 1 with g
  rw [Probability.measureReal_bernoulliMeasure_singleton, MonoidAlgebra.coeff_add,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, ofAdd_neg, coe_half, sub_half]

/-- For the simple random walk on `ℤ`, Avez's lower bound is an equality: both sides are `0`. -/
example :
    ENNReal.ofReal (2 * Real.log (walkSpectralRadius fun g ↦
      (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) half).real
        {g})⁻¹) =
    (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1))
      half).avezEntropy := by
  rw [walkSpectralRadius_bernoulliMeasure_half,
    avezEntropy_eq_zero_of_integrable_abs _ (integrable_bernoulliMeasure _ _ _ _)]
  simp

/-- **Kesten's criterion needs symmetry.** The step function of the walk on `ℤ` that always steps to
the right is nonnegative, has sum `1`, and has generating support, and `ℤ` has Følner sets, but the
walk never returns and its spectral radius is `0`. -/
example :
    let μ : Multiplicative ℤ → ℝ := ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1).coeff
    (∀ g, 0 ≤ μ g) ∧ HasSum μ 1 ∧ Subgroup.closure (Function.support μ) = ⊤ ∧
      HasFoelnerSets (Multiplicative ℤ) ∧ walkSpectralRadius μ = 0 := by
  intro μ
  have h0 (g) : 0 ≤ μ g := by
    simp only [μ, MonoidAlgebra.coeff_single]
    exact Finsupp.single_nonneg.2 zero_le_one g
  refine ⟨h0, ?_, ?_, hasFoelnerSets_multiplicative_int, le_antisymm
    (walkSpectralRadius_le_of_returnProb_le_mul_pow (K := 1) h0 le_rfl
      ((Filter.eventually_ne_atTop 0).mono fun n hn ↦ ?_)) (walkSpectralRadius_nonneg h0)⟩
  · simpa only [μ, MonoidAlgebra.coeff_single, Finsupp.coe_single] using hasSum_pi_single _ _
  · simp only [μ, MonoidAlgebra.coeff_single, Finsupp.coe_single]
    rw [Pi.support_single_of_ne one_ne_zero, Int.closure_ofAdd_one]
  · -- after `n ≠ 0` steps the walk is at `n ≠ 0`
    have hne : Multiplicative.ofAdd (1 : ℤ) ^ n ≠ 1 := fun h ↦
      Int.not_isOfFinOrder_ofAdd_one (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩)
    rw [MonoidAlgebra.returnProb_coeff, MonoidAlgebra.single_pow, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne hne.symm, zero_pow hn, mul_zero]

/-- The total mass matters: the walk on `ℤ` with weight `1` at each of `1` and `-1` has total mass
`2` and spectral radius `2`. -/
example :
    walkSpectralRadius ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℝ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ))⁻¹ (1 : ℝ)).coeff = 2 := by
  rw [walkSpectralRadius_single_add_single_inv _ zero_le_one, mul_one]

end TauCeti.Examples.RandomWalk
