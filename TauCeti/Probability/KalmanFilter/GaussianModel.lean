/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.KalmanFilter.Recursion

/-!
# The linear Gaussian state-space model

The linear Gaussian state-space model is a sequence of random states `x k` in
`EuclideanSpace ℝ ι` and random observations `y k` in `EuclideanSpace ℝ κ` with

  `x (k + 1) = A(k) x(k) + w(k)`, `y(k) = C(k) x(k) + v(k)`,

where the initial state `x 0` has law `N(m₀, P₀)`, the process noise `w k` has law `N(0, Q(k))`,
the observation noise `v k` has law `N(0, R(k))`, and the initial state and all the noises are
mutually independent. The coefficients are those of a `TauCeti.StateSpaceModel`, so that the
Kalman filter of `TauCeti/Probability/KalmanFilter/Recursion.lean` is the filter of this model.

Every state and every observation is a linear function of the initial state and the noises up to
its time, which are independent Gaussian vectors. So any finitely many states and observations
are jointly Gaussian. This is what makes the conditional law of a state given the observations
Gaussian, and the filtering and prediction errors independent of the observations once they are
uncorrelated with them.

## Main definitions

* `TauCeti.obsWindow y k`: the observations `(y 0, …, y k)` up to time `k`, as one random vector
  indexed by `Fin (k + 1)`.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel M P x y w v`: the random sequences `x`, `y`, `w`,
  `v` on `(Ω, P)` form the linear Gaussian model with the coefficients of `M`.

## Main results

* `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasGaussianLaw_states_obsWindow`: the states and
  the observations up to time `n` are jointly Gaussian.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasGaussianLaw_state_state_succ_obsWindow`: the
  states at times `k` and `k + 1` and the observations up to time `N` are jointly Gaussian, for
  all `k` and `N`.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979, §3.1, p. 38
  (the model, with `G = 1`).
* Simo Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press, 2013,
  equation (4.17).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω E : Type*}

/-- The observations `(y 0 ω, …, y k ω)` of a random sequence `y` up to time `k`, as a vector
indexed by `Fin (k + 1)`. -/
def obsWindow (y : ℕ → Ω → E) (k : ℕ) (ω : Ω) : Fin (k + 1) → E :=
  fun j ↦ y j ω

@[simp]
theorem obsWindow_apply (y : ℕ → Ω → E) (k : ℕ) (ω : Ω) (j : Fin (k + 1)) :
    obsWindow y k ω j = y j ω := (rfl)

/-- The observations up to time `k` form a measurable random vector when each of them is
measurable. -/
theorem measurable_obsWindow [MeasurableSpace Ω] [MeasurableSpace E] {y : ℕ → Ω → E} {k : ℕ}
    (hy : ∀ j ≤ k, Measurable (y j)) : Measurable (obsWindow y k) :=
  Measurable.of_eval fun j : Fin (k + 1) ↦ hy j (Nat.lt_succ_iff.mp j.isLt)

variable [MeasurableSpace Ω]

namespace StateSpaceModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The random sequences `x`, `y`, `w`, `v` on `(Ω, P)` form the linear Gaussian state-space model
with the coefficients of `M`: `x (k + 1) = A k (x k) + w k` and `y k = C k (x k) + v k`
everywhere, `x 0` has law `N(m₀, P₀)`, `w k` has law `N(0, Q k)` and `v k` has law `N(0, R k)`,
with `P₀` and every `Q k` positive semidefinite, and the initial state, the process noises and the
observation noises are mutually independent. Mutual independence is stated as independence of
the pairs `(w k, v k)` over `k`, independence of `w k` and `v k` for each `k`, and independence
of `x 0` from the whole sequence of pairs. The initial state and the noises are measurable. -/
structure IsLinearGaussianModel (M : StateSpaceModel ι κ) (P : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι) (y : ℕ → Ω → EuclideanSpace ℝ κ)
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ) : Prop where
  /-- The state equation `x (k + 1) = A k (x k) + w k`. -/
  state_succ : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω
  /-- The observation equation `y k = C k (x k) + v k`. -/
  obs : ∀ k ω, y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω
  /-- The initial state is measurable. -/
  measurable_init : Measurable (x 0)
  /-- The process noises are measurable. -/
  measurable_w : ∀ k, Measurable (w k)
  /-- The observation noises are measurable. -/
  measurable_v : ∀ k, Measurable (v k)
  /-- The covariance of the initial state is positive semidefinite. -/
  posSemidef_P₀ : M.P₀.PosSemidef
  /-- The process-noise covariances are positive semidefinite. -/
  posSemidef_Q : ∀ k, (M.Q k).PosSemidef
  /-- The initial state has law `N(m₀, P₀)`. -/
  hasLaw_init : HasLaw (x 0) (multivariateGaussian M.m₀ M.P₀) P
  /-- The process noise at time `k` has law `N(0, Q k)`. -/
  hasLaw_w : ∀ k, HasLaw (w k) (multivariateGaussian 0 (M.Q k)) P
  /-- The observation noise at time `k` has law `N(0, R k)`. -/
  hasLaw_v : ∀ k, HasLaw (v k) (multivariateGaussian 0 (M.R k)) P
  /-- The noise pairs `(w k, v k)` are independent over `k`. -/
  iIndepFun_noise : iIndepFun (fun k ω ↦ (w k ω, v k ω)) P
  /-- The process and observation noises at the same time are independent. -/
  indepFun_noise : ∀ k, IndepFun (w k) (v k) P
  /-- The initial state is independent of the whole sequence of noise pairs. -/
  indepFun_init : IndepFun (x 0) (fun ω k ↦ (w k ω, v k ω)) P

namespace IsLinearGaussianModel

variable {M : StateSpaceModel ι κ} {P : Measure Ω} {x w : ℕ → Ω → EuclideanSpace ℝ ι}
  {y v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- The measure of a linear Gaussian model is a probability measure. -/
theorem isProbabilityMeasure (h : M.IsLinearGaussianModel P x y w v) : IsProbabilityMeasure P :=
  h.iIndepFun_noise.isProbabilityMeasure

/-- Every state of a linear Gaussian model is measurable. -/
theorem measurable_state (h : M.IsLinearGaussianModel P x y w v) (k : ℕ) : Measurable (x k) := by
  induction k with
  | zero => exact h.measurable_init
  | succ k ih =>
    rw [show x (k + 1) = _ from funext (h.state_succ k)]
    exact ((M.A k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp ih).add
      (h.measurable_w k)

/-- Every observation of a linear Gaussian model is measurable. -/
theorem measurable_obs (h : M.IsLinearGaussianModel P x y w v) (k : ℕ) : Measurable (y k) := by
  rw [show y k = _ from funext (h.obs k)]
  exact ((M.C k).toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
    (h.measurable_state k)).add (h.measurable_v k)

/-- The observations of a linear Gaussian model up to time `k` form a measurable random
vector. -/
theorem measurable_obsWindow (h : M.IsLinearGaussianModel P x y w v) (k : ℕ) :
    Measurable (obsWindow y k) :=
  TauCeti.measurable_obsWindow fun j _ ↦ h.measurable_obs j

/-! ### Independence of the primitive variables -/

/-- The initial state is independent of every process noise. -/
theorem indepFun_init_w (h : M.IsLinearGaussianModel P x y w v) (k : ℕ) :
    IndepFun (x 0) (w k) P :=
  h.indepFun_init.comp measurable_id
    (by fun_prop : Measurable fun s : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (s k).1)

/-- The initial state is independent of every observation noise. -/
theorem indepFun_init_v (h : M.IsLinearGaussianModel P x y w v) (k : ℕ) :
    IndepFun (x 0) (v k) P :=
  h.indepFun_init.comp measurable_id
    (by fun_prop : Measurable fun s : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ (s k).2)

/-- Process noises at distinct times are independent. -/
theorem indepFun_w_w (h : M.IsLinearGaussianModel P x y w v) {j k : ℕ} (hjk : j ≠ k) :
    IndepFun (w j) (w k) P :=
  (h.iIndepFun_noise.indepFun hjk).comp measurable_fst measurable_fst

/-- Observation noises at distinct times are independent. -/
theorem indepFun_v_v (h : M.IsLinearGaussianModel P x y w v) {j k : ℕ} (hjk : j ≠ k) :
    IndepFun (v j) (v k) P :=
  (h.iIndepFun_noise.indepFun hjk).comp measurable_snd measurable_snd

/-- Every process noise is independent of every observation noise, including at the same time. -/
theorem indepFun_w_v (h : M.IsLinearGaussianModel P x y w v) (j k : ℕ) :
    IndepFun (w j) (v k) P := by
  by_cases hjk : j = k
  · subst k
    exact h.indepFun_noise j
  · exact (h.iIndepFun_noise.indepFun hjk).comp measurable_fst measurable_snd

/-! ### Joint Gaussianity -/

/-- The initial state and the first `n` noise pairs of a linear Gaussian model are jointly
Gaussian. -/
private theorem hasGaussianLaw_init_noise (h : M.IsLinearGaussianModel P x y w v) (n : ℕ) :
    HasGaussianLaw (fun ω ↦ (x 0 ω, fun j : Fin n ↦ (w j ω, v j ω))) P := by
  have hpair (j : ℕ) : HasGaussianLaw (fun ω ↦ (w j ω, v j ω)) P :=
    IndepFun.hasGaussianLaw (h.hasLaw_w j).hasGaussianLaw (h.hasLaw_v j).hasGaussianLaw
      (h.indepFun_noise j)
  have hnoise : HasGaussianLaw (fun ω (j : Fin n) ↦ (w j ω, v j ω)) P :=
    iIndepFun.hasGaussianLaw (X := fun (j : Fin n) ω ↦ (w j ω, v j ω)) (fun j ↦ hpair j)
      (h.iIndepFun_noise.precomp Fin.val_injective)
  refine IndepFun.hasGaussianLaw h.hasLaw_init.hasGaussianLaw hnoise ?_
  exact h.indepFun_init.comp measurable_id
    (by fun_prop : Measurable fun (s : ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (j : Fin n) ↦
      s j)

/-- A state at a time `k ≤ n` is a linear function of the initial state and the first `n` noise
pairs. -/
private theorem exists_linearMap_state (h : M.IsLinearGaussianModel P x y w v) {n k : ℕ}
    (hk : k ≤ n) :
    ∃ L : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) →ₗ[ℝ]
      EuclideanSpace ℝ ι, ∀ ω, x k ω = L (x 0 ω, fun j : Fin n ↦ (w j ω, v j ω)) := by
  induction k with
  | zero => exact ⟨LinearMap.fst ℝ _ _, fun ω ↦ rfl⟩
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih (by omega)
    refine ⟨(M.A k).toEuclideanLin ∘ₗ L + LinearMap.fst ℝ _ _ ∘ₗ
      LinearMap.proj (R := ℝ) (⟨k, by omega⟩ : Fin n) ∘ₗ LinearMap.snd ℝ _ _, fun ω ↦ ?_⟩
    simp [h.state_succ, hL]

/-- An observation at a time `k < n` is a linear function of the initial state and the first `n`
noise pairs. -/
private theorem exists_linearMap_obs (h : M.IsLinearGaussianModel P x y w v) {n k : ℕ}
    (hk : k < n) :
    ∃ L : (EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) →ₗ[ℝ]
      EuclideanSpace ℝ κ, ∀ ω, y k ω = L (x 0 ω, fun j : Fin n ↦ (w j ω, v j ω)) := by
  obtain ⟨L, hL⟩ := h.exists_linearMap_state hk.le
  refine ⟨(M.C k).toEuclideanLin ∘ₗ L + LinearMap.snd ℝ _ _ ∘ₗ
    LinearMap.proj (R := ℝ) (⟨k, hk⟩ : Fin n) ∘ₗ LinearMap.snd ℝ _ _, fun ω ↦ ?_⟩
  simp [h.obs, hL]

/-- In a linear Gaussian model, the states and the observations up to time `n` are jointly
Gaussian. -/
theorem hasGaussianLaw_states_obsWindow (h : M.IsLinearGaussianModel P x y w v) (n : ℕ) :
    HasGaussianLaw (fun ω ↦ ((fun j : Fin (n + 1) ↦ x j ω), obsWindow y n ω)) P := by
  -- Both are linear in the initial state and the first `n + 1` noise pairs.
  choose Lx hLx using fun j : Fin (n + 1) ↦ h.exists_linearMap_state (n := n + 1) j.isLt.le
  choose Ly hLy using fun j : Fin (n + 1) ↦ h.exists_linearMap_obs (n := n + 1) j.isLt
  have hrepr : (fun ω ↦ ((fun j : Fin (n + 1) ↦ x j ω), obsWindow y n ω)) = fun ω ↦
      (LinearMap.prod (LinearMap.pi Lx) (LinearMap.pi Ly)).toContinuousLinearMap
        (x 0 ω, fun j : Fin (n + 1) ↦ (w j ω, v j ω)) := by
    funext ω
    ext j : 2 <;> simp [hLx, hLy]
  rw [hrepr]
  exact (h.hasGaussianLaw_init_noise (n + 1)).map_fun _

/-- In a linear Gaussian model, the states at times `k` and `k + 1` and the observations up to
time `N` are jointly Gaussian. -/
theorem hasGaussianLaw_state_state_succ_obsWindow (h : M.IsLinearGaussianModel P x y w v)
    (k N : ℕ) : HasGaussianLaw (fun ω ↦ (x k ω, x (k + 1) ω, obsWindow y N ω)) P := by
  -- Read the three components off the states and observations up to time `k + 1 + N`.
  let n := k + 1 + N
  let L : ((Fin (n + 1) → EuclideanSpace ℝ ι) × (Fin (n + 1) → EuclideanSpace ℝ κ)) →ₗ[ℝ]
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × (Fin (N + 1) → EuclideanSpace ℝ κ) :=
    LinearMap.prod (LinearMap.proj (⟨k, by omega⟩ : Fin (n + 1)) ∘ₗ LinearMap.fst ℝ _ _)
      (LinearMap.prod (LinearMap.proj (⟨k + 1, by omega⟩ : Fin (n + 1)) ∘ₗ LinearMap.fst ℝ _ _)
        (LinearMap.pi fun j : Fin (N + 1) ↦
          LinearMap.proj (Fin.castLE (by omega) j) ∘ₗ LinearMap.snd ℝ _ _))
  have hrepr : (fun ω ↦ (x k ω, x (k + 1) ω, obsWindow y N ω)) = fun ω ↦
      L.toContinuousLinearMap ((fun j : Fin (n + 1) ↦ x j ω), obsWindow y n ω) := by
    funext ω
    ext j : 3 <;> simp [L]
  rw [hrepr]
  exact (h.hasGaussianLaw_states_obsWindow n).map_fun _

end IsLinearGaussianModel

end StateSpaceModel

end TauCeti
