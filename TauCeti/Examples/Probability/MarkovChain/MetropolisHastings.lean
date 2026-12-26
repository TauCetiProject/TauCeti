/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Examples.TwoState.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.MetropolisHastings
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Moments.Variance
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: the acceptances of Metropolis and of Barker on two states

* Two states of masses `1/3` and `2/3`, with the proposal that always moves. The
  Metropolis–Hastings chain leaves the light state with probability `1` and the heavy one with
  probability `1/2`. With Barker's acceptance `r / (1 + r)` these probabilities are `2/3` and `1/3`.
  For the indicator of the light state the asymptotic variances are `2/27` and `2/9`.
* The chain that never moves satisfies all hypotheses of the optimality theorem except that
  `1 - P + Π` is invertible. For the uniform law and the same proposal, the
  Metropolis–Hastings chain has asymptotic variance `0`, more than the value `-1/4` which the
  definition gives for the chain that never moves. The variance of the sums along that chain grows
  quadratically (`TauCeti.Examples.AsymptoticVariance.variance_sum_id`).
* The bound of the moves of the chain by the proposal is needed. The chain that always moves is
  reversible for the uniform law and has asymptotic variance `0`; the Metropolis–Hastings chain
  for the proposal that moves with probability `1/2` has asymptotic variance `1/4`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval
open TauCeti.Examples.AsymptoticVariance (third coe_third)

namespace TauCeti.Examples.MetropolisHastings

/-- The proposal on two states that moves with probability `p`. -/
def move (p : ℝ) : Matrix Bool Bool ℝ := fun x y ↦ if x = y then 1 - p else p

/-- The entries of `move p`. -/
theorem move_apply (p : ℝ) (x y : Bool) : move p x y = if x = y then 1 - p else p := (rfl)

/-- **Barker's acceptance** `r / (1 + r)` for `r = π y q y x / (π x q x y)`. -/
def barkerAcceptance (π : Bool → ℝ) (q : Matrix Bool Bool ℝ) (x y : Bool) : ℝ :=
  π y * q y x / (π x * q x y + π y * q y x)

/-- The defining formula of Barker's acceptance. -/
theorem barkerAcceptance_def (π : Bool → ℝ) (q : Matrix Bool Bool ℝ) (x y : Bool) :
    barkerAcceptance π q x y = π y * q y x / (π x * q x y + π y * q y x) := (rfl)

/-- An accept–reject kernel on two states is the two-state chain with its probabilities of
moving. -/
theorem acceptRejectKernel_eq_twoStateChain {q : Matrix Bool Bool ℝ} {acc : Bool → Bool → ℝ}
    {a b : unitInterval} (ha : q false true * acc false true = a)
    (hb : q true false * acc true false = b) :
    acceptRejectKernel q acc = twoStateChain a b := by
  rw [← Kernel.toMatrix_inj]
  ext x y
  rw [toMatrix_acceptRejectKernel_apply, Kernel.toMatrix_apply,
    ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def]
  have ha' := unitInterval.nonneg a
  have hb' := unitInterval.nonneg b
  have ha₁ := unitInterval.le_one a
  have hb₁ := unitInterval.le_one b
  cases x <;> cases y <;>
    simp only [acceptRejectMatrix_apply, Fintype.sum_bool, ha, hb, ite_true, Real.coe_toNNReal',
      twoStateChain_false_real_false, twoStateChain_true_real_true]
  · rw [max_eq_left (by linarith)]
    ring
  · simp [ha']
  · simp [hb']
  · rw [max_eq_left (by linarith)]
    ring

/-! ### Masses `1/3` and `2/3` -/

/-- The law with masses `1/3` at `false` and `2/3` at `true`. -/
def law : Measure Bool := twoStateEquilibrium 1 half

instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem law_real_false : law.real {false} = 1 / 3 := by
  rw [law, twoStateEquilibrium_real_false, coe_half]; norm_num

theorem law_real_true : law.real {true} = 2 / 3 := by
  rw [law, twoStateEquilibrium_real_true, coe_half]; norm_num

/-- The law `law` is also the equilibrium of the chain with probabilities `2/3` and `1/3`. -/
theorem law_eq : law = twoStateEquilibrium (σ third) third := by
  refine Measure.ext_of_measureReal_singleton fun x ↦ ?_
  cases x
  · rw [law_real_false, twoStateEquilibrium_real_false, coe_symm_eq, coe_third]; norm_num
  · rw [law_real_true, twoStateEquilibrium_real_true, coe_symm_eq, coe_third]; norm_num

/-- The Metropolis–Hastings chain moves with probabilities `1` and `1/2`. -/
theorem metropolisHastingsKernel_law :
    metropolisHastingsKernel (fun x ↦ law.real {x}) (move 1) = twoStateChain 1 half := by
  apply acceptRejectKernel_eq_twoStateChain
  · simp [metropolisAcceptance_def, move_apply, law_real_false, law_real_true]
  · simp [metropolisAcceptance_def, move_apply, law_real_false, law_real_true, coe_half]
    norm_num

/-- With Barker's acceptance the chain moves with probabilities `2/3` and `1/3`. -/
theorem acceptRejectKernel_barkerAcceptance_law :
    acceptRejectKernel (move 1) (barkerAcceptance (fun x ↦ law.real {x}) (move 1)) =
      twoStateChain (σ third) third := by
  apply acceptRejectKernel_eq_twoStateChain <;>
    simp [barkerAcceptance_def, move_apply, law_real_false, law_real_true, coe_third] <;>
    norm_num

-- For the indicator of `false`, the Metropolis–Hastings chain has asymptotic variance `2/27`.
example : (metropolisHastingsKernel (fun x ↦ law.real {x}) (move 1)).asymptoticVariance law
    (fun x ↦ bif x then 0 else 1) = 2 / 27 := by
  rw [metropolisHastingsKernel_law, law, twoStateChain_asymptoticVariance, coe_half]
  norm_num

-- With Barker's acceptance it is `2/9`.
example : (acceptRejectKernel (move 1)
      (barkerAcceptance (fun x ↦ law.real {x}) (move 1))).asymptoticVariance law
    (fun x ↦ bif x then 0 else 1) = 2 / 9 := by
  rw [acceptRejectKernel_barkerAcceptance_law, law_eq, twoStateChain_asymptoticVariance,
    coe_symm_eq, coe_third]
  norm_num

-- The optimality theorem applies to Barker's chain and every function.
example (f : Bool → ℝ) :
    (metropolisHastingsKernel (fun x ↦ law.real {x}) (move 1)).asymptoticVariance law f ≤
      (acceptRejectKernel (move 1)
        (barkerAcceptance (fun x ↦ law.real {x}) (move 1))).asymptoticVariance law f := by
  refine asymptoticVariance_metropolisHastingsKernel_le_acceptRejectKernel ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro x y; cases x <;> cases y <;> simp [move_apply]
  · intro x; cases x <;> simp [move_apply]
  · intro x y; cases x <;> cases y <;>
      simp [barkerAcceptance_def, move_apply, law_real_false, law_real_true] <;> norm_num
  · intro x y; cases x <;> cases y <;>
      simp [barkerAcceptance_def, move_apply, law_real_false, law_real_true] <;> norm_num
  · rw [acceptRejectKernel_barkerAcceptance_law, law_eq]
    exact twoStateChain_isReversible_twoStateEquilibrium _ _
  · rw [acceptRejectKernel_barkerAcceptance_law, law_eq,
      isUnit_one_sub_transitionMatrix_twoStateChain_add_stationaryMatrix_iff, coe_symm_eq]
    norm_num

/-! ### The hypotheses -/

/-- For the uniform law, the Metropolis–Hastings chain moves as often as its proposal. -/
theorem metropolisHastingsKernel_uniform (p : unitInterval) :
    metropolisHastingsKernel (fun x ↦ (twoStateEquilibrium 1 1).real {x}) (move p) =
      twoStateChain p p := by
  have h (x : Bool) : (twoStateEquilibrium 1 1).real {x} = 1 / 2 := by
    cases x <;> norm_num
  have hacc (x y : Bool) (hxy : x ≠ y) : (p : ℝ) * metropolisAcceptance
      (fun x ↦ (twoStateEquilibrium 1 1).real {x}) (move p) x y = p := by
    by_cases hp : (p : ℝ) = 0
    · simp [hp]
    · rw [metropolisAcceptance_of_eq] <;> simp [move_apply, h, hxy, hxy.symm, hp]
  apply acceptRejectKernel_eq_twoStateChain
  · simpa [move_apply] using hacc false true (by decide)
  · simpa [move_apply] using hacc true false (by decide)

-- The chain that never moves is reversible and moves less often than the proposal, but for it
-- `1 - P + Π` is singular, and the definition gives it a smaller value.
example : (Kernel.id : Kernel Bool Bool).IsReversible (twoStateEquilibrium 1 1) ∧
    (∀ x y, x ≠ y → ((Kernel.id : Kernel Bool Bool) x).real {y} ≤ move 1 x y) ∧
    (Kernel.id : Kernel Bool Bool).asymptoticVariance (twoStateEquilibrium 1 1)
      (fun x ↦ bif x then 0 else 1) = -1 / 4 ∧
    (metropolisHastingsKernel (fun x ↦ (twoStateEquilibrium 1 1).real {x})
      (move 1)).asymptoticVariance (twoStateEquilibrium 1 1) (fun x ↦ bif x then 0 else 1) = 0 := by
  refine ⟨Kernel.isReversible_id _, ?_, ?_, ?_⟩
  · intro x y hxy
    simp [Kernel.id_apply, move_apply, hxy, measureReal_def]
  · have hsing : ¬IsUnit (1 - (Kernel.id : Kernel Bool Bool).transitionMatrix +
        (twoStateEquilibrium 1 1).stationaryMatrix) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self finTwoEquiv.symm,
        Matrix.det_fin_two]
      simp [finTwoEquiv]
      ring
    rw [Kernel.asymptoticVariance_def, Kernel.fundamentalMatrix_mulVec_of_not_isUnit hsing,
      TauCeti.variance_fintype]
    simp [integral_fintype Integrable.of_finite]
    norm_num
  · have := metropolisHastingsKernel_uniform 1
    rw [Set.Icc.coe_one] at this
    rw [this, twoStateChain_asymptoticVariance]
    norm_num

-- The chain that always moves does so more often than the proposal `move (1/2)`, and its
-- asymptotic variance is smaller than that of the Metropolis–Hastings chain.
example : (twoStateChain 1 1).asymptoticVariance (twoStateEquilibrium 1 1)
      (fun x ↦ bif x then 0 else 1) = 0 ∧
    (metropolisHastingsKernel (fun x ↦ (twoStateEquilibrium 1 1).real {x})
      (move half)).asymptoticVariance (twoStateEquilibrium 1 1)
      (fun x ↦ bif x then 0 else 1) = 1 / 4 := by
  have heq : twoStateEquilibrium 1 1 = twoStateEquilibrium half half := by
    refine Measure.ext_of_measureReal_singleton fun x ↦ ?_
    cases x <;> simp [coe_half] <;> norm_num
  refine ⟨by rw [twoStateChain_asymptoticVariance]; norm_num, ?_⟩
  rw [metropolisHastingsKernel_uniform, heq, twoStateChain_asymptoticVariance, coe_half]
  norm_num

end TauCeti.Examples.MetropolisHastings
