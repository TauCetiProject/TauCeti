/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.KemenyConstant.Lumping
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.Kernel.OfFunOfCountable
import TauCeti.Probability.MarkovChain.Examples.TwoState.KemenyConstant
import TauCeti.Probability.MarkovChain.Examples.TwoState.SpectralGap
import TauCeti.Probability.MarkovChain.Examples.TwoState.TransitionMatrix
import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.UnitInterval.Quarter

/-!
# Examples: hypotheses of the theorems on lumped chains and Kemeny's constant

If an irreducible chain on `n` states lumps along a surjective map onto `m` blocks, the lumped chain
is irreducible, its characteristic polynomial divides that of the original chain, and its Kemeny
constant is smaller by at least `(n - m) / 2`. Two examples show what fails without surjectivity or
irreducibility.

* The fair coin on `{0, 1}` lumps along the inclusion into `{0, 1, 2}` onto every chain that
  restricts to the fair coin on `{0, 1}`. Let it move from `2` to `0` with probability `q` and
  otherwise stay at `2`. Its characteristic polynomial is `X (X - 1) (X - (1 - q))`, which has
  larger degree than the polynomial `X (X - 1)` of the coin. For `q ≠ 0` its Kemeny constant is
  `1 + 1 / q`. This exceeds the constant `1` of the coin, and for `q = 1 / 4` it is `5`.
* For the identity on two states, `1` is a double root of the characteristic polynomial, the matrix
  `1 - P + Π` is singular, and the trace of the fundamental matrix is `-1`. This is less than
  Hunter's lower bound `1 / 2` and differs from the sum `∑ (1 - λ)⁻¹ = 0` over the remaining root.
  Lumping the two states into one point raises the trace from `-1` to `0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval Polynomial

namespace TauCeti.Examples.LumpingHypotheses

/-! ### Surjectivity is needed -/

/-- The inclusion of two states into three, sending `false` to `0` and `true` to `1`. -/
def inclusion (x : Bool) : Fin 3 := bif x then 1 else 0

/-- The inclusion sends `false` to `0`. -/
@[simp] theorem inclusion_false : inclusion false = 0 := (rfl)

/-- The inclusion sends `true` to `1`. -/
@[simp] theorem inclusion_true : inclusion true = 1 := (rfl)

/-- The chain on `{0, 1, 2}` that tosses a fair coin on `{0, 1}`, and from `2` moves to `0` with
probability `q` and otherwise stays. -/
def extendedCoin (q : I) : Kernel (Fin 3) (Fin 3) :=
  Kernel.ofFunOfCountable
    ![bernoulliMeasure 1 0 half, bernoulliMeasure 0 1 half, bernoulliMeasure 0 2 q]

variable (q : I)

/-- The rows of `extendedCoin`. -/
theorem extendedCoin_apply (x : Fin 3) :
    extendedCoin q x =
      ![bernoulliMeasure 1 0 half, bernoulliMeasure 0 1 half, bernoulliMeasure 0 2 q] x :=
  Kernel.ofFunOfCountable_apply _ _

instance : IsMarkovKernel (extendedCoin q) :=
  ⟨fun x ↦ by
    rw [extendedCoin_apply]
    fin_cases x <;> exact inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure _ _ _))⟩

/-- The fair coin lumps along the inclusion of its two states into three. -/
theorem isLumping_extendedCoin :
    (twoStateChain half half).IsLumping inclusion (extendedCoin q) := by
  refine Kernel.isLumping_def.2 fun x t ↦ ?_
  rw [← Measure.map_apply .of_discrete (measurableSet_singleton t), extendedCoin_apply]
  cases x <;> simp [map_bernoulliMeasure' _ _ .of_discrete]

-- The coin is irreducible, but the chain it lumps onto is not, since the inclusion is not
-- surjective.
example : (twoStateChain half half).IsIrreducible Measure.count ∧
    ¬(extendedCoin q).IsIrreducible Measure.count := by
  refine ⟨(twoStateChain_isIrreducible_iff _ _).2 ⟨half_ne_zero, half_ne_zero⟩, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := (isLumping_extendedCoin q).surjective_of_isIrreducible h 2
  cases x <;> simp at hx

/-- The transition matrix of `extendedCoin`. -/
theorem transitionMatrix_extendedCoin :
    (extendedCoin q).transitionMatrix =
      !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; (q : ℝ), 0, 1 - q] := by
  ext x y
  rw [Kernel.transitionMatrix_apply, extendedCoin_apply]
  fin_cases x <;> fin_cases y <;>
    norm_num [bernoulliMeasure_real_apply _ (measurableSet_singleton _)]

/-- The characteristic polynomial of `extendedCoin` is `X (X - 1) (X - (1 - q))`. -/
theorem charpoly_transitionMatrix_extendedCoin :
    (extendedCoin q).transitionMatrix.charpoly = X * (X - C 1) * (X - C (1 - q : ℝ)) := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, transitionMatrix_extendedCoin, Matrix.det_fin_three]
  simp [Matrix.scalar_apply]
  ring

-- The characteristic polynomial of the lumped chain does not divide that `X (X - 1)` of the coin.
example : (twoStateChain half half).transitionMatrix.charpoly = X * (X - C 1) ∧
    ¬(extendedCoin q).transitionMatrix.charpoly ∣
      (twoStateChain half half).transitionMatrix.charpoly := by
  constructor
  · rw [twoStateChain_transitionMatrix_charpoly, coe_half]
    norm_num [mul_comm]
  · intro h
    have hle := natDegree_le_of_dvd h (Matrix.charpoly_monic _).ne_zero
    simp at hle

/-- For `q ≠ 0`, Kemeny's constant of `extendedCoin` is `1 + 1 / q`. -/
theorem trace_fundamentalMatrix_extendedCoin (hq : q ≠ 0) (π : Measure (Fin 3))
    [IsProbabilityMeasure π] : ((extendedCoin q).fundamentalMatrix π).trace = 1 + 1 / q := by
  have hq' : (1 : ℝ) ≠ 1 - q := by simpa [eq_comm (a := (1 : ℝ))] using hq
  have hne : X * (X - C 1) * (X - C (1 - q : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  have hu : IsUnit (1 - (extendedCoin q).transitionMatrix + π.stationaryMatrix) := by
    rw [Kernel.isUnit_one_sub_transitionMatrix_add_stationaryMatrix_iff,
      charpoly_transitionMatrix_extendedCoin, rootMultiplicity_mul hne,
      rootMultiplicity_mul (left_ne_zero_of_mul hne)]
    simp only [rootMultiplicity_X_sub_C]
    simp [rootMultiplicity_eq_zero, hq']
  have hroots : (extendedCoin q).transitionMatrix.charpoly.aroots ℂ =
      {1, 0, ((1 - q : ℝ) : ℂ)} := by
    rw [charpoly_transitionMatrix_extendedCoin, aroots_mul hne,
      aroots_mul (left_ne_zero_of_mul hne)]
    simp only [aroots_X, aroots_X_sub_C]
    simp [Multiset.cons_swap (0 : ℂ) 1]
  have h := Kernel.trace_fundamentalMatrix_eq_sum_roots_of_isUnit hu
  rw [hroots, Multiset.insert_eq_cons, Multiset.erase_cons_head] at h
  have h' : (((extendedCoin q).fundamentalMatrix π).trace : ℂ) = 1 + (q : ℂ)⁻¹ := by simpa using h
  rw [one_div]
  exact_mod_cast h'

-- Kemeny's constant rises from `1` for the coin to `5` for `q = 1 / 4`, so the inequality
-- `trace Z' + (n - m) / 2 ≤ trace Z` of
-- `ProbabilityTheory.Kernel.IsLumping.trace_fundamentalMatrix_add_le` fails.
example (π : Measure Bool) [IsProbabilityMeasure π] (π' : Measure (Fin 3))
    [IsProbabilityMeasure π'] :
    ((twoStateChain half half).fundamentalMatrix π).trace = 1 ∧
      ((extendedCoin quarter).fundamentalMatrix π').trace = 5 ∧
      ((twoStateChain half half).fundamentalMatrix π).trace <
        ((extendedCoin quarter).fundamentalMatrix π').trace +
          ((Fintype.card Bool : ℝ) - Fintype.card (Fin 3)) / 2 := by
  rw [twoStateChain_trace_fundamentalMatrix _ _ (by norm_num),
    trace_fundamentalMatrix_extendedCoin _ quarter_ne_zero, coe_half, coe_quarter]
  norm_num

/-! ### Irreducibility is needed -/

-- For the identity on two states, `1` is a double root of the characteristic polynomial, so the sum
-- `∑ (1 - λ)⁻¹` over the other root is `0`.
example : ((Kernel.id : Kernel Bool Bool).transitionMatrix.charpoly.aroots ℂ) = {1, 1} ∧
    ((((Kernel.id : Kernel Bool Bool).transitionMatrix.charpoly.aroots ℂ).erase 1).map
      fun z ↦ (1 - z)⁻¹).sum = 0 := by
  have h : (Kernel.id : Kernel Bool Bool).transitionMatrix.charpoly.aroots ℂ = {1, 1} := by
    rw [← twoStateChain_zero_zero, twoStateChain_aroots_charpoly_transitionMatrix]
    simp
  refine ⟨h, ?_⟩
  rw [h]
  simp

/-- For the identity on two states, the trace of the fundamental matrix is `-1`. -/
theorem trace_fundamentalMatrix_id_bool (π : Measure Bool) [IsProbabilityMeasure π] :
    ((Kernel.id : Kernel Bool Bool).fundamentalMatrix π).trace = -1 := by
  rw [← twoStateChain_zero_zero, Kernel.fundamentalMatrix_of_not_isUnit (by
    rw [isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff]; simp)]
  have hπ : π.stationaryMatrix.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Measure.stationaryMatrix_apply,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [Matrix.trace_neg, hπ]

-- So Hunter's lower bound `(2 - 1) / 2` fails for it.
example (π : Measure Bool) [IsProbabilityMeasure π] :
    ((Kernel.id : Kernel Bool Bool).fundamentalMatrix π).trace <
      ((Fintype.card Bool : ℝ) - 1) / 2 := by
  rw [trace_fundamentalMatrix_id_bool]
  norm_num

-- The identity lumps onto the one-point chain, which has Kemeny constant `0`, so lumping raises the
-- trace of the fundamental matrix from `-1` to `0`.
example (π : Measure Bool) [IsProbabilityMeasure π] (π' : Measure Unit) [IsProbabilityMeasure π'] :
    (Kernel.id : Kernel Bool Bool).IsLumping (fun _ ↦ ()) (Kernel.id : Kernel Unit Unit) ∧
      ((Kernel.id : Kernel Unit Unit).fundamentalMatrix π').trace = 0 ∧
      ((Kernel.id : Kernel Bool Bool).fundamentalMatrix π).trace <
        ((Kernel.id : Kernel Unit Unit).fundamentalMatrix π').trace +
          ((Fintype.card Bool : ℝ) - Fintype.card Unit) / 2 := by
  have : (Kernel.id : Kernel Unit Unit).IsIrreducible Measure.count :=
    Kernel.isIrreducible_count_iff_forall_reaches.2 fun x _ ↦ Kernel.Reaches.refl x
  have h : ((Kernel.id : Kernel Unit Unit).fundamentalMatrix π').trace = 0 := by
    rw [(Kernel.trace_fundamentalMatrix_eq_card_sub_one_div_two_iff (π := π')).2
      ⟨Equiv.refl _, fun x ↦ by simp [Kernel.id_apply]⟩]
    simp
  refine ⟨Kernel.isLumping_def.2 fun x t ↦ by simp [Kernel.id_apply], h, ?_⟩
  rw [h, trace_fundamentalMatrix_id_bool]
  norm_num

end TauCeti.Examples.LumpingHypotheses
