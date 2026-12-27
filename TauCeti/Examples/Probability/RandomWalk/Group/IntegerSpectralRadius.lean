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
import TauCeti.Probability.RandomWalk.Group.EntropyLowerBound
import TauCeti.Probability.RandomWalk.Group.NearestNeighbour

/-!
# Avez's lower bound and Kesten's criterion on the integers

The nearest-neighbour walk on `ℤ` that steps to the right with probability `p` and to the left with
probability `1 - p` has spectral radius `ρ = 2 √(p (1 - p))`, and Avez entropy `h = 0`.

* For `p = 1 / 2` the walk is symmetric, `ρ = 1`, and Avez's lower bound `2 log (1 / ρ) ≤ h`
  (`MeasureTheory.Measure.two_mul_log_inv_walkSpectralRadius_le_avezEntropy`) is the equality
  `0 = 0`.
* For `0 < p < 1` with `p ≠ 1 / 2`, `2 log (1 / ρ) > 0 = h`, so Avez's lower bound fails: its
  symmetry hypothesis cannot be dropped.
* The walk that always steps to the right has `ρ = 0`, although its step generates `ℤ`, has total
  mass one, and `ℤ` has Følner sets. So symmetry cannot be dropped from Kesten's criterion
  (`TauCeti.walkSpectralRadius_eq_iff_hasFoelnerSets`) either.

The group `ℤ` is written multiplicatively, as `Multiplicative ℤ`, since random walks are defined on
multiplicative monoids.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 14.6, p. 473, and Notes §6.10, p. 224.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval

namespace TauCeti.Examples.RandomWalk

private theorem not_isOfFinOrder_ofAdd_one : ¬IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) :=
  not_isOfFinOrder_of_isMulTorsionFree (by decide)

/-- The masses of the nearest-neighbour step law, as an element of the group algebra. -/
private theorem measureReal_bernoulliMeasure_ofAdd_one (p : I) :
    (fun g ↦ (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p).real
      {g}) = ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (p : ℝ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ))⁻¹ (1 - p : ℝ)).coeff := by
  classical
  funext g
  rw [bernoulliMeasure_real_apply p (measurableSet_singleton g), MonoidAlgebra.coeff_add,
    add_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  simp only [Set.mem_singleton_iff, ofAdd_neg, eq_comm (a := g)]
  split_ifs <;> simp

/-- **The spectral radius of the nearest-neighbour walk on `ℤ`** that steps to the right with
probability `p` is `2 √(p (1 - p))`. -/
theorem walkSpectralRadius_bernoulliMeasure_ofAdd_one (p : I) :
    walkSpectralRadius (fun g ↦ (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1)) p).real {g}) = 2 * √(p * (1 - p)) := by
  rw [measureReal_bernoulliMeasure_ofAdd_one, walkSpectralRadius_single_add_single_inv
    not_isOfFinOrder_ofAdd_one p.property.1 (sub_nonneg.2 p.property.2)]

/-- The simple random walk on `ℤ` has spectral radius `1`. -/
theorem walkSpectralRadius_bernoulliMeasure_half :
    walkSpectralRadius (fun g ↦ (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ))
      (Multiplicative.ofAdd (-1)) half).real {g}) = 1 := by
  rw [walkSpectralRadius_bernoulliMeasure_ofAdd_one, coe_half,
    show (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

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

/-- **Avez's lower bound needs symmetry.** For the walk on `ℤ` that steps to the right with
probability `p ≠ 1 / 2`, `0 < p < 1`, the Avez entropy is `0`, less than `2 log (1 / ρ)`. -/
theorem avezEntropy_lt_two_mul_log_inv_walkSpectralRadius {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (hp : (p : ℝ) ≠ 1 / 2) :
    (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p).avezEntropy <
      ENNReal.ofReal (2 * Real.log (walkSpectralRadius fun g ↦
        (bernoulliMeasure (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1)) p).real
          {g})⁻¹) := by
  rw [avezEntropy_eq_zero_of_integrable_abs _ (integrable_bernoulliMeasure _ _ _ _),
    walkSpectralRadius_bernoulliMeasure_ofAdd_one, ENNReal.ofReal_pos]
  have hpos : 0 < (p : ℝ) * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  -- `4 p (1 - p) = 1 - (2 p - 1)² < 1`
  have hlt : 2 * √((p : ℝ) * (1 - p)) < 1 := by
    have : √((p : ℝ) * (1 - p)) < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hp)]
    linarith
  have hρ : 0 < 2 * √((p : ℝ) * (1 - p)) := mul_pos two_pos (Real.sqrt_pos.2 hpos)
  exact mul_pos two_pos (Real.log_pos ((one_lt_inv₀ hρ).2 hlt))

/-- **Kesten's criterion needs symmetry.** The step function of the walk on `ℤ` that always steps to
the right is nonnegative, has sum `1`, and has generating support, and `ℤ` has Følner sets, but the
walk never returns and its spectral radius is `0`. -/
example :
    let μ : Multiplicative ℤ → ℝ := ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1).coeff
    (∀ g, 0 ≤ μ g) ∧ HasSum μ 1 ∧ Subgroup.closure (Function.support μ) = ⊤ ∧
      HasFoelnerSets (Multiplicative ℤ) ∧ walkSpectralRadius μ = 0 := by
  classical
  intro μ
  refine ⟨fun g ↦ ?_, ?_, ?_, hasFoelnerSets_multiplicative_int, ?_⟩
  · simp only [μ, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  · simpa [μ] using hasSum_single (f := μ) (Multiplicative.ofAdd 1) fun g hg ↦ by
      simp [μ, MonoidAlgebra.coeff_single, hg.symm]
  · rw [← Int.closure_ofAdd_one]
    congr 1
    ext g
    simp [μ, MonoidAlgebra.coeff_single, eq_comm]
  · have hμ : μ = ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℝ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ))⁻¹ (0 : ℝ)).coeff := by simp [μ]
    rw [hμ, walkSpectralRadius_single_add_single_inv not_isOfFinOrder_ofAdd_one zero_le_one le_rfl]
    simp

/-- The total mass matters: the walk on `ℤ` with weight `1` at each of `1` and `-1` has total mass
`2` and spectral radius `2`. -/
example :
    walkSpectralRadius ⇑(MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℝ) +
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ))⁻¹ (1 : ℝ)).coeff = 2 := by
  rw [walkSpectralRadius_single_add_single_inv not_isOfFinOrder_ofAdd_one zero_le_one zero_le_one]
  simp

end TauCeti.Examples.RandomWalk
