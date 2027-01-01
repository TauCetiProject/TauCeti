/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.LogSobolev.Comparison
public import TauCeti.Examples.Probability.MarkovChain.PeriodicPath
public import TauCeti.Probability.MarkovChain.HeatSemigroup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.MarkovChain.LogSobolev.Mixing
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw

/-!
# Examples: hypercontractivity and mixing in continuous time

Worked cases of Gross's theorem
`ProbabilityTheory.Kernel.IsReversible.forall_lpNorm_heatSemigroup_mulVec_le_iff` and of the mixing
bound `ProbabilityTheory.Kernel.IsReversible.sum_abs_heatSemigroup_sub_div_two_le`. The latter says
that a reversible chain with logarithmic Sobolev constant `α > 0` and spectral gap `γ`, started at a
state `x` with `0 < π(x) ≤ e⁻¹`, is within total variation `e ^ (1 - c) / 2` of `π` at every time
`t ≥ log (log (1 / π(x))) / (4 α) + c / γ`, if `c ≥ 0`.

* *Two states.* The chain moving from `false` to `true` with probability `3/10` and back with
  probability `1/10`, started at `false`, is within `e ^ (1 - c) / 2` of its stationary law at time
  `(5 log 3 / 4) log (log 4) + 5 c / 2`.
* *`π(x) ≤ e⁻¹` is needed.* Redraw from `(99/100, 1/100)` and start at the heavy state. Since
  `log (log (100/99))` is very negative, the time `t = 0` is allowed for some `c > 5`, but the
  distance at that time is `1/100 > e⁻⁴ / 2`.
* *`c ≥ 0` is needed.* For the walk on the path `0 — 1 — 2`, started at `0` and with `c = -2`, the
  bound allows a time `t < -3/2`. There `H_t(0, 1) = (1 - e⁻²ᵗ) / 2` is so negative that the
  distance is more than `e³ / 2`.
* *Gross's theorem for a point mass.* If `a` is absorbing, then under the point mass at `a` the
  hypercontractive bound holds for every exponent, whatever the constant, while `α = 0`. So the
  theorem needs a law that is not a point mass.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, 2002,
  Chapter 8, Theorems 24 and 26.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open TauCeti.Examples.Dobrushin TauCeti.Examples.EigenvalueComparison
open TauCeti.Examples.LogSobolevComparison TauCeti.Examples.PeriodicPath
open TauCeti.Examples.ElectricalNetworkCommuteTime (unitPath weight_unitPath totalWeight_unitPath)
open scoped ENNReal Matrix

namespace TauCeti.Examples.LogSobolevMixing

/-! ### The two-state chain -/

/-- `e⁻¹` is at least `1/4`. -/
private theorem one_div_four_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by norm_num))

/-- The two-state chain with switching probabilities `3/10` and `1/10` has `α = 1 / (5 log 3)`,
`γ = 2/5` and `π(false) = 1/4`, so started at `false` it is within `e ^ (1 - c) / 2` of its
stationary law at time `(5 log 3 / 4) log (log 4) + 5 c / 2`. -/
example {c : ℝ} (hc : 0 ≤ c) :
    (∑ y, |(twoStateChain threeTenths oneTenth).heatSemigroup
        (5 * Real.log 3 / 4 * Real.log (Real.log 4) + 5 * c / 2) false y -
          (twoStateEquilibrium threeTenths oneTenth).real {y}|) / 2 ≤ Real.exp (1 - c) / 2 := by
  refine (twoStateChain_isReversible_twoStateEquilibrium _ _).sum_abs_heatSemigroup_sub_div_two_le
    ?_ ?_ ?_ hc (le_of_eq ?_)
  · rw [logSobolevConstant_twoStateChain_threeTenths_oneTenth]
    positivity
  · rw [twoStateEquilibrium_threeTenths_oneTenth_real_false]
    norm_num
  · rw [twoStateEquilibrium_threeTenths_oneTenth_real_false]
    exact one_div_four_le_exp_neg_one
  · rw [logSobolevConstant_twoStateChain_threeTenths_oneTenth,
      spectralGap_twoStateChain_threeTenths_oneTenth,
      twoStateEquilibrium_threeTenths_oneTenth_real_false, one_div_one_div]
    field

/-! ### The starting state must have mass at most `e⁻¹` -/

/-- The law `(99/100, 1/100)` on two points. -/
def heavyLaw : Measure Bool := bernoulliMeasure true false ⟨1 / 100, by norm_num, by norm_num⟩

instance : IsProbabilityMeasure heavyLaw := by
  unfold heavyLaw; infer_instance

/-- The heavy state has mass `99/100`. -/
theorem heavyLaw_real_false : heavyLaw.real {false} = 99 / 100 := by
  rw [heavyLaw, bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
  norm_num

/-- The light state has mass `1/100`. -/
theorem heavyLaw_real_true : heavyLaw.real {true} = 1 / 100 := by
  rw [probReal_singleton_true_eq_one_sub, heavyLaw_real_false]
  norm_num

/-- The chain redrawing from `(99/100, 1/100)` has logarithmic Sobolev constant
`c(1/100) = (49/50) / log 99`. -/
theorem logSobolevConstant_const_heavyLaw :
    (Kernel.const Bool heavyLaw).logSobolevConstant heavyLaw = 49 / 50 / Real.log 99 := by
  rw [Kernel.logSobolevConstant_bool, Kernel.const_apply, Kernel.const_apply, heavyLaw_real_false,
    heavyLaw_real_true, ← Real.twoPointConstant_one_sub, Real.twoPointConstant_of_ne (by norm_num)]
  norm_num

/-- The mixing bound needs `π(x) ≤ e⁻¹`. For the chain redrawing from `(99/100, 1/100)`, started at
the heavy state, every other hypothesis holds at the time `t = 0` for some `c ≥ 0`, but the distance
at that time is `1/100`, more than `e ^ (1 - c) / 2`. -/
example : 0 < (Kernel.const Bool heavyLaw).logSobolevConstant heavyLaw ∧ ∃ c : ℝ, 0 ≤ c ∧
    Real.log (Real.log (1 / heavyLaw.real {false})) /
        (4 * (Kernel.const Bool heavyLaw).logSobolevConstant heavyLaw) +
      c / (Kernel.const Bool heavyLaw).spectralGap heavyLaw ≤ 0 ∧
    Real.exp (1 - c) / 2 <
      (∑ y, |(Kernel.const Bool heavyLaw).heatSemigroup 0 false y - heavyLaw.real {y}|) / 2 := by
  have hγ : (Kernel.const Bool heavyLaw).spectralGap heavyLaw = 1 :=
    Kernel.spectralGap_const _ (Bool.forall_bool.2
      ⟨by norm_num [heavyLaw_real_false], by norm_num [heavyLaw_real_true]⟩)
  -- `log 99 > 9/2`, as `e ^ 9 < 99 ^ 2`.
  have hL : 9 / 2 < Real.log 99 := by
    have h : (9 : ℝ) < Real.log (99 ^ 2) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num), ← mul_one (9 : ℝ), ← Nat.cast_ofNat (n := 9),
        Real.exp_natCast_mul]
      refine (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans ?_
      norm_num
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  -- `log (log (100/99)) ≤ log (1/99)`, as `log (100/99) ≤ 1/99`.
  have hlog : Real.log (Real.log (100 / 99)) ≤ -Real.log 99 := by
    rw [← Real.log_inv]
    refine Real.log_le_log (Real.log_pos (by norm_num)) ?_
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  refine ⟨by rw [logSobolevConstant_const_heavyLaw]; positivity,
    -(Real.log (Real.log (100 / 99)) / (4 * (49 / 50 / Real.log 99))), ?_⟩
  have hc : 5 < -(Real.log (Real.log (100 / 99)) / (4 * (49 / 50 / Real.log 99))) := by
    rw [← neg_div, lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_le ?_ (le_neg_of_le_neg hlog)
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hγ, logSobolevConstant_const_heavyLaw, heavyLaw_real_false]
    norm_num
  · rw [Kernel.sum_abs_heatSemigroup_const_sub_div_two, heavyLaw_real_false]
    have h4 : Real.exp (1 - -(Real.log (Real.log (100 / 99)) / (4 * (49 / 50 / Real.log 99)))) <
        1 / 50 := by
      refine (Real.exp_lt_exp.2 (by linarith : _ < (-(4 : ℕ) * 1 : ℝ))).trans ?_
      rw [neg_mul, Real.exp_neg, Real.exp_natCast_mul, one_div]
      refine inv_strictAnti₀ (by norm_num) (lt_of_lt_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4))
    norm_num at h4 ⊢
    linarith

/-! ### The parameter `c` must be nonnegative -/

/-- The walk on the path has spectral gap `1`. -/
theorem spectralGap_walk_unitPath :
    unitPath.walk.spectralGap unitPath.stationaryMeasure = 1 := by
  have hE (f : Fin 3 → ℝ) : unitPath.walk.dirichletForm unitPath.stationaryMeasure f =
      ((f 0 - f 1) ^ 2 + (f 2 - f 1) ^ 2) / 4 := by
    simp [Kernel.dirichletForm_def, Fin.sum_univ_three, weight_unitPath, totalWeight_unitPath]
    ring
  have hV (f : Fin 3 → ℝ) : Var[f; unitPath.stationaryMeasure] =
      ((f 0 - f 1) ^ 2 + (f 2 - f 1) ^ 2) / 4 - (f 0 - 2 * f 1 + f 2) ^ 2 / 16 := by
    rw [variance_eq_sub .of_discrete, integral_stationaryMeasure_unitPath,
      integral_stationaryMeasure_unitPath]
    simp only [Pi.pow_apply]
    ring
  have hv : Var[![1, 0, -1]; unitPath.stationaryMeasure] = 1 / 2 := by
    rw [hV]
    norm_num
  refine le_antisymm ?_ (Kernel.le_spectralGap ⟨![1, 0, -1], by norm_num [hv]⟩ fun f hf ↦ ?_)
  · refine (Kernel.spectralGap_le_dirichletForm_div_variance (f := ![1, 0, -1])
      (by norm_num [hv])).trans_eq ?_
    rw [hv, hE]
    norm_num
  · rw [one_le_div ((variance_nonneg _ _).lt_of_ne' hf), hE, hV]
    linarith [sq_nonneg (f 0 - 2 * f 1 + f 2)]

/-- The logarithmic Sobolev constant of the walk on the path is at least
`c(1/4) = 1 / (2 log 3)`. -/
theorem one_div_two_mul_log_three_le_logSobolevConstant_walk_unitPath :
    1 / (2 * Real.log 3) ≤ unitPath.walk.logSobolevConstant unitPath.stationaryMeasure := by
  have h := unitPath.walk.twoPointConstant_mul_spectralGap_le_of_forall_le
    unitPath.stationaryMeasure (p := 1 / 4) (by norm_num) fun x _ ↦ by
      fin_cases x <;> norm_num [weight_unitPath, totalWeight_unitPath]
  rw [spectralGap_walk_unitPath, mul_one, Real.twoPointConstant_of_ne (by norm_num)] at h
  refine le_of_eq_of_le ?_ h
  norm_num
  field

/-- On the path, `H_t(0, 1) = (1 - e⁻²ᵗ) / 2` at every real time `t`. -/
theorem heatSemigroup_walk_unitPath_zero_one (t : ℝ) :
    unitPath.walk.heatSemigroup t 0 1 = (1 - Real.exp (-2 * t)) / 2 := by
  -- The function `(1, -1, 1)` is an eigenvector of `P` for the eigenvalue `-1`.
  have h := Matrix.exp_mulVec_of_mulVec_eq_smul (μ := -2 * t) (v := ![1, -1, 1])
    (M := t • (unitPath.walk.transitionMatrix - 1)) <| by
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.sub_apply] <;> ring
  rw [← Kernel.heatSemigroup_def, ← Real.exp_eq_exp_ℝ] at h
  have h0 := congrFun h 0
  have h1 := unitPath.walk.sum_heatSemigroup_apply t 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
  rw [neg_mul]
  linarith

/-- The mixing bound needs `c ≥ 0`. For the walk on the path `0 — 1 — 2`, started at `0`, every
other hypothesis holds for `c = -2` at the time `t = log (log 4) / (4 α) - 2`, but the distance at
that time is more than `e ^ (1 - c) / 2 = e³ / 2`. -/
example :
    let t := Real.log (Real.log (1 / unitPath.stationaryMeasure.real {0})) /
        (4 * unitPath.walk.logSobolevConstant unitPath.stationaryMeasure) +
      -2 / unitPath.walk.spectralGap unitPath.stationaryMeasure
    0 < unitPath.walk.logSobolevConstant unitPath.stationaryMeasure ∧
      0 < unitPath.stationaryMeasure.real {0} ∧
      unitPath.stationaryMeasure.real {0} ≤ Real.exp (-1) ∧
      Real.exp (1 - -2) / 2 <
        (∑ y, |unitPath.walk.heatSemigroup t 0 y - unitPath.stationaryMeasure.real {y}|) / 2 := by
  intro t
  have hπ : unitPath.stationaryMeasure.real {0} = 1 / 4 := by
    simp [weight_unitPath, totalWeight_unitPath]
  set α := unitPath.walk.logSobolevConstant unitPath.stationaryMeasure
  have hα : 1 / 4 < α := by
    have := half_lt_one_div_log_three
    have h := one_div_two_mul_log_three_le_logSobolevConstant_walk_unitPath
    rw [one_div, mul_inv, ← one_div (Real.log 3)] at h
    linarith
  refine ⟨by linarith, by norm_num [hπ], hπ.trans_le one_div_four_le_exp_neg_one, ?_⟩
  -- The time is less than `-3/2`, since `log (log 4) ≤ log 4 - 1 < 1/2 < 2 α`.
  have ht : t < -3 / 2 := by
    have h4 : Real.log 4 < 3 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hlog := Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4))
    have : Real.log (Real.log 4) / (4 * α) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    simp only [t, hπ, spectralGap_walk_unitPath, one_div_one_div]
    linarith
  have hexp : Real.exp (1 - -2) < Real.exp (-2 * t) := Real.exp_lt_exp.2 (by linarith)
  -- The distance is at least the deviation at the single state `1`, as the deviations sum to `0`.
  have hsum := unitPath.walk.sum_heatSemigroup_apply t 0
  rw [Fin.sum_univ_three, heatSemigroup_walk_unitPath_zero_one] at hsum
  have h1 : unitPath.stationaryMeasure.real {1} = 1 / 2 := by
    norm_num [weight_unitPath, totalWeight_unitPath]
  have h2 : unitPath.stationaryMeasure.real {2} = 1 / 4 := by
    simp [weight_unitPath, totalWeight_unitPath]
  rw [Fin.sum_univ_three, heatSemigroup_walk_unitPath_zero_one, hπ, h1, h2]
  have h₀ := le_abs_self (unitPath.walk.heatSemigroup t 0 0 - 1 / 4)
  have h₁ := neg_le_abs ((1 - Real.exp (-2 * t)) / 2 - 1 / 2)
  have h₂ := le_abs_self (unitPath.walk.heatSemigroup t 0 2 - 1 / 4)
  refine (div_lt_div_of_pos_right hexp two_pos).trans_le ?_
  linarith

/-! ### Gross's theorem for a point mass -/

/-- Let `a` be an absorbing state. Under the point mass at `a` the chain is reversible and has
logarithmic Sobolev constant `0`, while `‖H_t f‖_p ≤ ‖f‖₂` holds for all `t`, all exponents `p` and
all `f`. So the bound holds for every constant `c` in Gross's theorem, and the theorem needs a law
that is not a point mass. -/
example {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (κ : Kernel S S) {a : S} (ha : κ a = Measure.dirac a) :
    κ.IsReversible (Measure.dirac a) ∧ κ.logSobolevConstant (Measure.dirac a) = 0 ∧
      ∀ (t : ℝ) (p : ℝ≥0∞) (f : S → ℝ),
        lpNorm (κ.heatSemigroup t *ᵥ f) p (Measure.dirac a) ≤ lpNorm f 2 (Measure.dirac a) := by
  refine ⟨Kernel.isReversible_iff_singleton.2 fun x y ↦ ?_, κ.logSobolevConstant_dirac a,
    fun t p f ↦ ?_⟩
  · by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy, ha, Ne.symm]
  have hnorm (g : S → ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) : lpNorm g p (Measure.dirac a) = |g a| := by
    rw [← toReal_eLpNorm, eLpNorm_dirac _ _ hp, toReal_eNorm, Real.norm_eq_abs]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  -- The row of `P - 1` at `a` vanishes, so `H_t f = f` at `a`.
  have hrow : Pi.single a 1 ᵥ* (κ.transitionMatrix - 1) = 0 := by
    ext y
    by_cases hy : a = y
    · subst hy
      simp [ha]
    · simp [ha, hy]
  have h : (κ.heatSemigroup t *ᵥ f) a = f a := by
    rw [← single_one_dotProduct a (κ.heatSemigroup t *ᵥ f), Matrix.dotProduct_mulVec,
      Kernel.heatSemigroup_def, Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hrow,
      single_one_dotProduct]
  rw [hnorm _ hp, hnorm _ two_ne_zero, h]

end TauCeti.Examples.LogSobolevMixing
