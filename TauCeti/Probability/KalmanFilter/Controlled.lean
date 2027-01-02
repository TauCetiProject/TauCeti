/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.KalmanFilter.Innovation
public import TauCeti.Probability.KalmanFilter.ConditionalLaw
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.Conditional
import all TauCeti.Probability.KalmanFilter.Recursion

/-!
# The Kalman filter with inputs chosen from observations

A causal policy chooses the input at time `k` after observing the system through `k`. The
state then acquires the extra term `B k (u k)` at time `k + 1`. We couple this system to the
uncontrolled one by using the same initial state and noises.

* `StateSpaceModel.ctrlFiltError_eq` shows pathwise that accounting for the known inputs in
  the predictor preserves both the filtering error and the innovation, even for nonlinear
  policies.
* `StateSpaceModel.comap_ctrlObsWindow_eq` shows that a measurable policy preserves the
  information in each observation window.
* `StateSpaceModel.IsLinearGaussianModel.condDistrib_ctrlState` identifies the conditional
  law of the controlled state. Its covariance is independent of the policy, although its
  mean need no longer be affine in the observations.

The proof uses the uncontrolled filter's `indepFun_filtError_obsWindow` and
`hasLaw_filtError`. As in `HasGaussianLaw.condDistrib_ae_eq_multivariateGaussian`, we add
an independent residual to a function of the window. Here only that residual must be
Gaussian.

For the role of these identities in the separation principle, see J. Le Ny,
*Dynamic Programming and Stochastic Control* (2009),
§5.2, Lemma 5.2.1 and equations (5.21).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω ι κ ν : Type*}

/-- A causal observation policy chooses an input from each window of observations,
including the current observation. -/
abbrev ObservationPolicy (κ ν : Type*) :=
  (k : ℕ) → (Fin (k + 1) → EuclideanSpace ℝ κ) → EuclideanSpace ℝ ν

/-- The input sequence obtained by applying a policy to successive observation windows. -/
def policyInputs (π : ObservationPolicy κ ν) (ys : ℕ → EuclideanSpace ℝ κ) (k : ℕ) :
    EuclideanSpace ℝ ν :=
  π k fun j ↦ ys j

@[simp]
theorem policyInputs_apply (π : ObservationPolicy κ ν) (ys : ℕ → EuclideanSpace ℝ κ) (k : ℕ) :
    policyInputs π ys k = π k fun j ↦ ys j := (rfl)

/-- An observation policy is admissible if each decision is measurable in its window. -/
def IsAdmissiblePolicy (π : ObservationPolicy κ ν) : Prop :=
  ∀ k, Measurable (π k)

theorem isAdmissiblePolicy_iff {π : ObservationPolicy κ ν} :
    IsAdmissiblePolicy π ↔ ∀ k, Measurable (π k) := by rfl

namespace StateSpaceModel

variable [Fintype ν] [Fintype ι] [DecidableEq ι] [DecidableEq ν]
  (M : StateSpaceModel ι κ) (B : ℕ → Matrix ι ν ℝ) (π : ObservationPolicy κ ν)

/-! ## The controlled trajectory -/

section Prefix

variable (x₀ : EuclideanSpace ℝ ι) (ws : ℕ → EuclideanSpace ℝ ι) (vs : ℕ → EuclideanSpace ℝ κ)

/-- The state history through time `k`. Each update writes just the new state, using the
observations of the preceding history to compute the input. Entries beyond `k` are unused. -/
def ctrlPrefix : ℕ → ℕ → EuclideanSpace ℝ ι
  | 0 => fun _ ↦ x₀
  | k + 1 =>
    let z := ctrlPrefix k
    Function.update z (k + 1) ((M.A k).toEuclideanLin (z k) +
      (B k).toEuclideanLin (π k fun j ↦ (M.C j).toEuclideanLin (z j) + vs j) + ws k)

@[simp]
theorem ctrlPrefix_zero (j : ℕ) : M.ctrlPrefix B π x₀ ws vs 0 j = x₀ := (rfl)

theorem ctrlPrefix_succ (k : ℕ) :
    M.ctrlPrefix B π x₀ ws vs (k + 1) =
      let z := M.ctrlPrefix B π x₀ ws vs k
      Function.update z (k + 1) ((M.A k).toEuclideanLin (z k) +
        (B k).toEuclideanLin (π k fun j ↦ (M.C j).toEuclideanLin (z j) + vs j) + ws k) :=
  (rfl)

/-- Extending a history preserves every state already computed. -/
theorem ctrlPrefix_eq_of_le {j k n : ℕ} (hjk : j ≤ k) (hkn : k ≤ n) :
    M.ctrlPrefix B π x₀ ws vs n j = M.ctrlPrefix B π x₀ ws vs k j := by
  induction hkn with
  | refl => rfl
  | @step n hn ih =>
    have hj := Nat.lt_succ_of_le (hjk.trans hn)
    rw [ctrlPrefix_succ, Function.update_of_ne hj.ne, ih]

end Prefix

variable (x w : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ)

/-- The state driven by `π`, starting from `x 0` with process and observation noises `w`, `v`. -/
def ctrlState (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  M.ctrlPrefix B π (x 0 ω) (fun j ↦ w j ω) (fun j ↦ v j ω) k k

/-- The observation of the controlled state, including the observation noise. -/
def ctrlObs (k : ℕ) (ω : Ω) : EuclideanSpace ℝ κ :=
  (M.C k).toEuclideanLin (M.ctrlState B π x w v k ω) + v k ω

/-- The input chosen from the controlled observations up to and including time `k`. -/
def ctrlInput (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ν :=
  π k (obsWindow (M.ctrlObs B π x w v) k ω)

theorem ctrlState_def (k : ℕ) (ω : Ω) :
    M.ctrlState B π x w v k ω =
      M.ctrlPrefix B π (x 0 ω) (fun j ↦ w j ω) (fun j ↦ v j ω) k k := (rfl)

theorem ctrlObs_def (k : ℕ) (ω : Ω) :
    M.ctrlObs B π x w v k ω = (M.C k).toEuclideanLin (M.ctrlState B π x w v k ω) + v k ω :=
  (rfl)

theorem ctrlInput_def (k : ℕ) (ω : Ω) :
    M.ctrlInput B π x w v k ω = π k (obsWindow (M.ctrlObs B π x w v) k ω) := (rfl)

/-- The realized input sequence is the policy evaluated along the realized observations. -/
theorem ctrlInput_eq_policyInputs (ω : Ω) :
    (fun j ↦ M.ctrlInput B π x w v j ω) =
      policyInputs π (fun j ↦ M.ctrlObs B π x w v j ω) := by
  funext k
  rw [ctrlInput_def, policyInputs_apply]
  exact congrArg (π k) (funext fun j ↦ obsWindow_apply _ _ _ j)

@[simp]
theorem ctrlState_zero (ω : Ω) : M.ctrlState B π x w v 0 ω = x 0 ω := (rfl)

/-- The controlled state evolves by the plant equation with the actual policy input. -/
@[simp]
theorem ctrlState_succ (k : ℕ) (ω : Ω) :
    M.ctrlState B π x w v (k + 1) ω =
      (M.A k).toEuclideanLin (M.ctrlState B π x w v k ω) +
        (B k).toEuclideanLin (M.ctrlInput B π x w v k ω) + w k ω := by
  rw [ctrlState_def, ctrlPrefix_succ, Function.update_self, ctrlState_def, ctrlInput_def]
  congr 4
  funext j
  rw [obsWindow_apply, ctrlObs_def, ctrlState_def,
    ctrlPrefix_eq_of_le _ _ _ _ _ _ le_rfl (Nat.le_of_lt_succ j.isLt)]

/-! ## Prediction and correction with known inputs -/

variable [Fintype κ] [DecidableEq κ] (ys : ℕ → EuclideanSpace ℝ κ) (us : ℕ → EuclideanSpace ℝ ν)

/-- The predicted mean with known inputs. Each transition adds the input effect to the
transition of the corrected estimate. -/
def inputPredMean : ℕ → EuclideanSpace ℝ ι
  | 0 => M.m₀
  | k + 1 =>
    (M.A k).toEuclideanLin (M.correct k (ys k) (inputPredMean k)) +
      (B k).toEuclideanLin (us k)

/-- The filtered mean with known inputs, using the same gain as the uncontrolled filter. -/
def inputFiltMean (k : ℕ) : EuclideanSpace ℝ ι :=
  M.correct k (ys k) (M.inputPredMean B ys us k)

@[simp]
theorem inputPredMean_zero : M.inputPredMean B ys us 0 = M.m₀ := (rfl)

@[simp]
theorem inputPredMean_succ (k : ℕ) :
    M.inputPredMean B ys us (k + 1) =
      (M.A k).toEuclideanLin (M.inputFiltMean B ys us k) + (B k).toEuclideanLin (us k) := (rfl)

theorem inputFiltMean_def (k : ℕ) :
    M.inputFiltMean B ys us k = M.inputPredMean B ys us k + (M.gain k).toEuclideanLin
      (ys k - (M.C k).toEuclideanLin (M.inputPredMean B ys us k)) := (rfl)

/-- A zero input matrix recovers the uncontrolled predictor. -/
@[simp]
theorem inputPredMean_zero_inputMatrix : M.inputPredMean 0 ys us = M.predMean ys := by
  funext k
  induction k with
  | zero => simp
  | succ k ih => simp [inputFiltMean_def, filtMean_def, ih]

/-- A zero input matrix recovers the uncontrolled filtered mean. -/
@[simp]
theorem inputFiltMean_zero_inputMatrix : M.inputFiltMean 0 ys us = M.filtMean ys := by
  funext k
  simp [inputFiltMean_def, filtMean_def]

variable {x w v} {y : ℕ → Ω → EuclideanSpace ℝ κ}

/-! ## Pathwise cancellation of the input -/

omit [Fintype κ] [DecidableEq κ] in
/-- When the input matrix vanishes, the policy leaves the state unchanged. -/
theorem ctrlState_zero_inputMatrix
    (hx : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω) :
    M.ctrlState 0 π x w v = x := by
  funext k ω
  induction k with
  | zero => simp
  | succ k ih => simp [hx, ih]

omit [Fintype κ] [DecidableEq κ] in
/-- The difference of the states follows the noiseless dynamics with the realized input. -/
theorem ctrlState_sub_succ (k : ℕ) (ω : Ω)
    (hx : x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω) :
    M.ctrlState B π x w v (k + 1) ω - x (k + 1) ω =
      (M.A k).toEuclideanLin (M.ctrlState B π x w v k ω - x k ω) +
        (B k).toEuclideanLin (M.ctrlInput B π x w v k ω) := by
  rw [ctrlState_succ, hx, map_sub]
  abel

omit [Fintype κ] [DecidableEq κ] in
/-- The difference of the observations is the observed difference of the states. -/
theorem ctrlObs_sub (k : ℕ) (ω : Ω)
    (hy : y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω) :
    M.ctrlObs B π x w v k ω - y k ω =
      (M.C k).toEuclideanLin (M.ctrlState B π x w v k ω - x k ω) := by
  rw [ctrlObs_def, hy, add_sub_add_right_eq_sub, map_sub]

/-- The controlled and uncontrolled systems have identical filtering errors and innovations
on every path. Neither measurability of the policy nor invertibility of any matrix is needed. -/
theorem ctrlFiltError_eq
    (hx : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω)
    (hy : ∀ k ω, y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω) (k : ℕ) (ω : Ω) :
    M.ctrlState B π x w v k ω - M.inputFiltMean B (fun j ↦ M.ctrlObs B π x w v j ω)
        (fun j ↦ M.ctrlInput B π x w v j ω) k = x k ω - M.filtMean (fun j ↦ y j ω) k ∧
      M.ctrlObs B π x w v k ω - (M.C k).toEuclideanLin
        (M.inputPredMean B (fun j ↦ M.ctrlObs B π x w v j ω)
          (fun j ↦ M.ctrlInput B π x w v j ω) k) = M.innovation y k ω := by
  let z := fun j ↦ M.ctrlObs B π x w v j ω
  let u := fun j ↦ M.ctrlInput B π x w v j ω
  let ys := fun j ↦ y j ω
  -- Equal prediction errors give equal innovations, hence equal corrected errors.
  have correct (j : ℕ) (hp : M.ctrlState B π x w v j ω - x j ω =
      M.inputPredMean B z u j - M.predMean ys j) :
      M.ctrlState B π x w v j ω - M.inputFiltMean B z u j = x j ω - M.filtMean ys j ∧
        z j - (M.C j).toEuclideanLin (M.inputPredMean B z u j) = M.innovation y j ω := by
    have hi : z j - (M.C j).toEuclideanLin (M.inputPredMean B z u j) =
        ys j - (M.C j).toEuclideanLin (M.predMean ys j) := by
      rw [sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← hp]
      exact M.ctrlObs_sub B π j ω (hy j ω)
    refine ⟨?_, hi.trans (M.innovation_def y j ω).symm⟩
    rw [sub_eq_sub_iff_sub_eq_sub, inputFiltMean_def, filtMean_def, hi,
      add_sub_add_right_eq_sub, hp]
  apply correct
  induction k with
  | zero => simp
  | succ k ih =>
    rw [M.ctrlState_sub_succ B π k ω (hx k ω),
      sub_eq_sub_iff_sub_eq_sub.mp (correct k ih).1,
      inputPredMean_succ, predMean_succ, map_sub, add_sub_right_comm]

/-! ## The information in the observations -/

section Information

variable {π}

omit [Fintype κ] [DecidableEq κ] in
/-- A measurable decision applied to a measurable controlled window gives a measurable input. -/
theorem measurable_ctrlInput [MeasurableSpace Ω] {k : ℕ} (hπ : Measurable (π k))
    (hz : Measurable (obsWindow (M.ctrlObs B π x w v) k)) :
    Measurable (M.ctrlInput B π x w v k) := by
  rw [funext (M.ctrlInput_def B π x w v k)]
  exact hπ.comp hz

omit [Fintype κ] [DecidableEq κ] in
/-- The effect of past inputs on the current state is measurable whenever the preceding
controlled observations and policy decisions are measurable. -/
theorem measurable_ctrlState_sub [MeasurableSpace Ω]
    (hx : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω)
    {k : ℕ} (hπ : ∀ j < k, Measurable (π j))
    (hz : ∀ j < k, Measurable (M.ctrlObs B π x w v j)) :
    Measurable (fun ω ↦ M.ctrlState B π x w v k ω - x k ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu := M.measurable_ctrlInput B (hπ k k.lt_succ_self)
      (measurable_obsWindow fun j hj ↦ hz j (by omega))
    rw [funext fun ω ↦ M.ctrlState_sub_succ B π (v := v) k ω (hx k ω)]
    exact ((M.A k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (ih (fun j hj ↦ hπ j (by omega)) (fun j hj ↦ hz j (by omega)))).add
      ((B k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hu)

omit [Fintype κ] [DecidableEq κ] in
/-- A causal measurable policy preserves the σ-algebra generated by the observations.
Only decisions strictly before the end of the window matter. -/
theorem comap_ctrlObsWindow_eq [Finite κ]
    (hx : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω)
    (hy : ∀ k ω, y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω)
    {k : ℕ} (hπ : ∀ j < k, Measurable (π j)) :
    MeasurableSpace.comap (obsWindow (M.ctrlObs B π x w v) k) inferInstance =
      MeasurableSpace.comap (obsWindow y k) inferInstance := by
  let := Fintype.ofFinite κ
  -- Test both windows against an arbitrary σ-algebra on the sample space.
  refine eq_of_forall_ge_iff fun m ↦ ?_
  rw [← measurable_iff_comap_le, ← measurable_iff_comap_le]
  have coord {z : ℕ → Ω → EuclideanSpace ℝ κ} (hz : Measurable (obsWindow z k))
      (j : ℕ) (hj : j ≤ k) : Measurable (z j) := by
    simpa only [Function.comp_def, obsWindow_apply] using
      (measurable_pi_apply (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (k + 1))).comp hz
  have diff (j : ℕ) (hj : j ≤ k) (hz : ∀ i < j, Measurable (M.ctrlObs B π x w v i)) :
      Measurable (fun ω ↦ M.ctrlObs B π x w v j ω - y j ω) := by
    rw [funext fun ω ↦ M.ctrlObs_sub B π (w := w) j ω (hy j ω)]
    exact (M.C j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (M.measurable_ctrlState_sub B hx (fun i hi ↦ hπ i (hi.trans_le hj)) hz)
  constructor
  · intro hz
    refine measurable_obsWindow fun j hj ↦ ?_
    have hd := diff j hj fun i hi ↦ coord hz i (hi.le.trans hj)
    simpa only [← Pi.sub_def, sub_sub_cancel] using (coord hz j hj).sub hd
  · intro h
    refine measurable_obsWindow fun j hj ↦ ?_
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hd := diff j hj fun i hi ↦ ih i hi (hi.le.trans hj)
      simpa only [← Pi.sub_def, sub_add_cancel] using hd.add (coord h j hj)

omit [Fintype κ] [DecidableEq κ] in
/-- Measurability of the uncontrolled window transfers to the controlled window when the
preceding policy decisions are measurable. -/
theorem measurable_ctrlObsWindow [MeasurableSpace Ω] [Finite κ]
    (hx : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω)
    (hy : ∀ k ω, y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω)
    {k : ℕ} (hπ : ∀ j < k, Measurable (π j)) (hyW : Measurable (obsWindow y k)) :
    Measurable (obsWindow (M.ctrlObs B π x w v) k) := by
  rw [measurable_iff_comap_le, M.comap_ctrlObsWindow_eq B hx hy hπ]
  exact hyW.comap_le

end Information

/-! ## Filtering on finite windows -/

section Windows

variable {ys us} {ys' : ℕ → EuclideanSpace ℝ κ} {us' : ℕ → EuclideanSpace ℝ ν}

/-- Prediction at time `k` uses only observations and inputs strictly before `k`. -/
theorem inputPredMean_congr {k : ℕ} (hy : ∀ j < k, ys j = ys' j)
    (hu : ∀ j < k, us j = us' j) :
    M.inputPredMean B ys us k = M.inputPredMean B ys' us' k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun j hj ↦ hy j (by omega)) (fun j hj ↦ hu j (by omega))
    simp only [inputPredMean_succ, inputFiltMean_def, hp, hy k k.lt_succ_self, hu k k.lt_succ_self]

/-- Correction additionally uses the current observation, but not the current input. -/
theorem inputFiltMean_congr {k : ℕ} (hy : ∀ j ≤ k, ys j = ys' j)
    (hu : ∀ j < k, us j = us' j) :
    M.inputFiltMean B ys us k = M.inputFiltMean B ys' us' k := by
  have hp := M.inputPredMean_congr B (fun j hj ↦ hy j hj.le) hu
  rw [inputFiltMean_def, inputFiltMean_def, hp, hy k le_rfl]

/-- Feeding the filter the observed window and replaying the policy on it gives the same
estimate as using the observation sequence and the realized inputs. -/
@[simp]
theorem inputFiltMean_obsWindow (z : ℕ → Ω → EuclideanSpace ℝ κ) (k : ℕ) (ω : Ω) :
    M.inputFiltMean B (Function.extend Fin.val (obsWindow z k ω) 0)
        (policyInputs π (Function.extend Fin.val (obsWindow z k ω) 0)) k =
      M.inputFiltMean B (fun j ↦ z j ω) (policyInputs π (fun j ↦ z j ω)) k := by
  have hz (j : ℕ) (hj : j ≤ k) : Function.extend Fin.val (obsWindow z k ω) 0 j = z j ω :=
    (Fin.val_injective.extend_apply (obsWindow z k ω) 0 ⟨j, Nat.lt_succ_of_le hj⟩).trans
      (obsWindow_apply _ _ _ _)
  refine M.inputFiltMean_congr B hz fun j hj ↦ ?_
  rw [policyInputs_apply, policyInputs_apply]
  exact congrArg (π j) (funext fun i ↦ hz i (by omega))

/-- The filtered estimate is measurable in the observations through `k` and inputs before `k`. -/
theorem measurable_inputFiltMean [MeasurableSpace Ω] {u : ℕ → Ω → EuclideanSpace ℝ ν}
    {k : ℕ} (hy : ∀ j ≤ k, Measurable (y j)) (hu : ∀ j < k, Measurable (u j)) :
    Measurable (fun ω ↦ M.inputFiltMean B (fun j ↦ y j ω) (fun j ↦ u j ω) k) := by
  have correct (j : ℕ) (hj : Measurable (y j))
      (hp : Measurable (fun ω ↦ M.inputPredMean B (fun i ↦ y i ω) (fun i ↦ u i ω) j)) :
      Measurable (fun ω ↦ M.inputFiltMean B (fun i ↦ y i ω) (fun i ↦ u i ω) j) := by
    simp_rw [inputFiltMean_def]
    exact hp.add ((M.gain j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (hj.sub ((M.C j).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hp)))
  apply correct k (hy k le_rfl)
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (fun j hj ↦ hy j (by omega)) (fun j hj ↦ hu j (by omega))
    simp_rw [inputPredMean_succ]
    exact ((M.A k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (correct k (hy k (by omega)) hp)).add
      ((B k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (hu k k.lt_succ_self))

/-- The estimate as a measurable function of the window supplied to the policy. -/
theorem measurable_inputFiltMean_policyInputs {π : ObservationPolicy κ ν} {k : ℕ}
    (hπ : ∀ j < k, Measurable (π j)) :
    Measurable (fun t : Fin (k + 1) → EuclideanSpace ℝ κ ↦
      M.inputFiltMean B (Function.extend Fin.val t 0)
        (policyInputs π (Function.extend Fin.val t 0)) k) := by
  let z := fun j (t : Fin (k + 1) → EuclideanSpace ℝ κ) ↦ Function.extend Fin.val t 0 j
  have hz (j : ℕ) (hj : j ≤ k) : Measurable (z j) := by
    have he : z j = fun t ↦ t ⟨j, Nat.lt_succ_of_le hj⟩ :=
      funext fun t ↦ Fin.val_injective.extend_apply t 0 ⟨j, Nat.lt_succ_of_le hj⟩
    rw [he]
    exact measurable_pi_apply _
  refine M.measurable_inputFiltMean B (y := z)
    (u := fun j t ↦ policyInputs π (Function.extend Fin.val t 0) j) hz fun j hj ↦ ?_
  simp_rw [policyInputs_apply]
  exact (hπ j hj).comp (Measurable.of_eval fun i ↦ hz i (by omega))

end Windows

/-! ## The conditional law with output feedback -/

namespace IsLinearGaussianModel

variable [MeasurableSpace Ω] {P : Measure Ω} {M π}

/-- The controlled observations through time `k` are measurable when the policy is measurable
at the preceding times. -/
theorem measurable_ctrlObsWindow (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hπ : ∀ j < k, Measurable (π j)) :
    Measurable (obsWindow (M.ctrlObs B π x w v) k) :=
  M.measurable_ctrlObsWindow B h.state_succ h.obs hπ (h.measurable_obsWindow k)

/-- The current observation is measurable if the decisions strictly before it are measurable. -/
theorem measurable_ctrlObs (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hπ : ∀ j < k, Measurable (π j)) :
    Measurable (M.ctrlObs B π x w v k) := by
  simpa only [Function.comp_def, obsWindow_apply, Fin.val_last] using
    (measurable_pi_apply (Fin.last k)).comp (h.measurable_ctrlObsWindow B hπ)

/-- The controlled state at time `k` is measurable if the decisions before `k` are measurable. -/
theorem measurable_ctrlState (h : M.IsLinearGaussianModel P x y w v) {k : ℕ}
    (hπ : ∀ j < k, Measurable (π j)) :
    Measurable (M.ctrlState B π x w v k) := by
  have hd := M.measurable_ctrlState_sub B h.state_succ hπ fun j hj ↦
    h.measurable_ctrlObs B fun i hi ↦ hπ i (hi.trans hj)
  simpa only [← Pi.sub_def, sub_add_cancel] using hd.add (h.measurable_state k)

/-- Decisions measurable through time `k` give a measurable realized input at `k`. -/
theorem measurable_ctrlInput (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hπ : ∀ j ≤ k, Measurable (π j)) :
    Measurable (M.ctrlInput B π x w v k) :=
  M.measurable_ctrlInput B (hπ k le_rfl) (h.measurable_ctrlObsWindow B fun j hj ↦ hπ j hj.le)

/-- **The Kalman filter with known inputs.** Given the controlled observations through
time `k`, the controlled state has a Gaussian law with the estimate obtained by replaying
the policy on the window and the original filtered covariance. Only the observation-noise
covariances through `k` need be positive definite. -/
theorem condDistrib_ctrlState [IsFiniteMeasure P] (h : M.IsLinearGaussianModel P x y w v)
    {k : ℕ} (hπ : ∀ j < k, Measurable (π j)) (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∀ᵐ t ∂P.map (obsWindow (M.ctrlObs B π x w v) k),
      condDistrib (M.ctrlState B π x w v k) (obsWindow (M.ctrlObs B π x w v) k) P t =
        multivariateGaussian (M.inputFiltMean B (Function.extend Fin.val t 0)
          (policyInputs π (Function.extend Fin.val t 0)) k) (M.filtCov k) := by
  let Y := obsWindow (M.ctrlObs B π x w v) k
  let g := fun t : Fin (k + 1) → EuclideanSpace ℝ κ ↦
    M.inputFiltMean B (Function.extend Fin.val t 0)
      (policyInputs π (Function.extend Fin.val t 0)) k
  let e := fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k
  -- Independence transfers because the two windows generate the same σ-algebra.
  have hi : IndepFun e Y P := by
    rw [IndepFun_iff_Indep, M.comap_ctrlObsWindow_eq B h.state_succ h.obs hπ,
      ← IndepFun_iff_Indep]
    exact h.indepFun_filtError_obsWindow hR
  have he : M.ctrlState B π x w v k = fun ω ↦ g (Y ω) + e ω := by
    funext ω
    have herr := (M.ctrlFiltError_eq B π h.state_succ h.obs k ω).1
    rw [M.ctrlInput_eq_policyInputs B π x w v ω] at herr
    dsimp only [g, Y]
    rw [inputFiltMean_obsWindow, add_comm]
    exact sub_eq_iff_eq_add.mp herr
  have hg : Measurable g := M.measurable_inputFiltMean_policyInputs B hπ
  filter_upwards [condDistrib_comp_prodMk_ae_eq_of_indepFun
    (h.measurable_ctrlObsWindow B hπ).aemeasurable (h.hasLaw_filtError hR) hi
    (f := fun p ↦ g p.1 + p.2) ((hg.comp measurable_fst).add measurable_snd)] with t ht
  rw [he, ht, Probability.map_const_add_multivariateGaussian, add_zero]

end IsLinearGaussianModel

/-! ## A nonlinear scalar policy

For unit coefficients and covariances and zero initial mean, take the first input to be
the square of the first observation. The estimate at time one has a quadratic term with
coefficient `2/5`, even though the conditional law remains Gaussian.
-/

private def squarePolicy : ObservationPolicy (Fin 1) (Fin 1) :=
  fun _ t ↦ t 0 0 • t 0

example : IsAdmissiblePolicy squarePolicy := by
  rw [isAdmissiblePolicy_iff]
  intro k
  exact Continuous.measurable (by unfold squarePolicy; fun_prop)

example (x w v : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (ω : Ω)
    (hx : x 0 ω 0 = 1) (hw : w 0 ω 0 = 1) (hv : v 0 ω 0 = 0) (hv' : v 1 ω 0 = -1) :
    let B := fun _ : ℕ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    scalarModel.ctrlObs B squarePolicy x w v 0 ω 0 = 1 ∧
      scalarModel.ctrlInput B squarePolicy x w v 0 ω 0 = 1 ∧
      scalarModel.ctrlState B squarePolicy x w v 1 ω 0 = 3 ∧
      scalarModel.ctrlObs B squarePolicy x w v 1 ω 0 = 2 := by
  norm_num [ctrlObs_def, ctrlInput_def, scalarModel, squarePolicy, hx, hw, hv, hv']

open Matrix in
example (z : ℕ → EuclideanSpace ℝ (Fin 1)) :
    scalarModel.inputFiltMean (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) z
      (policyInputs squarePolicy z) 1 0 =
        z 0 0 / 5 + 2 * (z 0 0) ^ 2 / 5 + 3 * z 1 0 / 5 := by
  rw [inputFiltMean_def, gain_def, scalarModel_predCov_one]
  norm_num [inputFiltMean_def, gain_def, scalarModel, squarePolicy, kalmanGain_def,
    innovationCov_def, one_add_one_eq_two, ofNat_apply, mulVec_diagonal]
  ring

end StateSpaceModel

end TauCeti
