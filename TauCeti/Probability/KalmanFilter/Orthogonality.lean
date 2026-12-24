/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.KalmanFilter.Recursion
public import TauCeti.Probability.Moments.CrossCovariance

/-!
# The orthogonality principle of the Kalman filter

The second-order linear state-space model is the model `x(k+1) = A(k) x(k) + w(k)`,
`y(k) = C(k) x(k) + v(k)` in which the initial state `x 0`, the process noises `w k` and the
observation noises `v k` are square integrable, with the means `m₀`, `0`, `0` and the covariances
`P₀`, `Q k`, `R k` of a `TauCeti.StateSpaceModel`, and are pairwise uncorrelated. No
distributional assumption is made. Covariances of random vectors are stated through the scalar
covariances `cov[⟪a, X⟫, ⟪b, Y⟫]` of their inner products with fixed vectors.

In this model, with positive definite observation-noise covariances, the Kalman filter computes
the linear least-squares estimates of the state: the filtering error `x k - x̂(k|k)` has mean
zero, is uncorrelated with every observation `y i`, `i ≤ k`, and has covariance `P(k|k)`, and
the prediction error `x (k + 1) - x̂(k+1|k)` has mean zero, is uncorrelated with the same
observations and has covariance `P(k+1|k)`. This orthogonality principle is what the optimality
of the filtered mean among affine estimators and, in the Gaussian model, the conditional laws of
the state rest on.

## Main definitions

* `TauCeti.StateSpaceModel.IsSecondOrderModel M P x y w v`: the random sequences `x`, `y`, `w`,
  `v` on `(Ω, P)` form a second-order model with the data of `M`.

## Main results

* `TauCeti.StateSpaceModel.IsSecondOrderModel.posSemidef_P₀`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.posSemidef_Q` and
  `TauCeti.StateSpaceModel.IsSecondOrderModel.posSemidef_R`: the covariances of a second-order
  model are positive semidefinite (in particular symmetric).
* `TauCeti.StateSpaceModel.IsSecondOrderModel.filtError_orthogonal`: the filtering error has mean
  zero, is uncorrelated with the observations up to time `k`, and has covariance `P(k|k)`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.predError_orthogonal`: the same for the prediction
  error `x (k + 1) - x̂(k+1|k)`, with covariance `P(k+1|k)`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.integral_predError`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_predError_self` and
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_predError_obs`: the same for the
  prediction error `x k - x̂(k|k-1)` at every time `k`, including `k = 0`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_filtError_predError_succ`: the filtering
  error at time `k` and the next prediction error have cross-covariance `P(k|k) A(k)ᵀ`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.memLp_state`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_state_w`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_obs_v` and their companions: the state
  and the observations are square integrable and uncorrelated with the later noises.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_filtError_w`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_predError_v` and their companions: the
  filtering and prediction errors are uncorrelated with the later noises.

## Implementation notes

The proof never looks at how the means depend on the observations. The errors themselves follow
a recursion driven by the noises: if `ε` is the prediction error at time `k` and `K` the Kalman
gain, the filtering error is `(1 - K C) ε - K v k` and the next prediction error is
`A (x k - x̂(k|k)) + w k`. Carrying along the cross-covariances of the error with the state, the
past observations and the future noises, the identity `K S = P Cᵀ`, valid when the innovation
covariance `S` is invertible, makes every cross-covariance with an observation vanish, and the
covariance of the filtering error is the Joseph form of the Kalman gain.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §3.2 for the
  second-order model, and §5.4 for the derivation of the filter as a linear minimum variance
  estimator, which is the projection theorem of §5.2, Theorem 2.5, applied recursively.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace StateSpaceModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The random sequences `x`, `y`, `w`, `v` on `(Ω, P)` form a **second-order linear
state-space model** with the data of `M`: the state follows `x (k + 1) = A k (x k) + w k` and is
observed as `y k = C k (x k) + v k` at every outcome; the initial state `x 0`, the process noises
`w k` and the observation noises `v k` are square integrable with means `m₀`, `0`, `0` and
covariances `P₀`, `Q k`, `R k`; and these primitive variables are pairwise uncorrelated (the
noises with themselves at distinct times). Covariances are stated through the inner products
with fixed vectors. No distributional assumption is made. -/
structure IsSecondOrderModel (M : StateSpaceModel ι κ) (P : Measure Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ ι) (y : ℕ → Ω → EuclideanSpace ℝ κ)
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (v : ℕ → Ω → EuclideanSpace ℝ κ) : Prop where
  state_succ : ∀ k ω, x (k + 1) ω = (M.A k).toEuclideanLin (x k ω) + w k ω
  obs : ∀ k ω, y k ω = (M.C k).toEuclideanLin (x k ω) + v k ω
  memLp_init : MemLp (x 0) 2 P
  memLp_w : ∀ k, MemLp (w k) 2 P
  memLp_v : ∀ k, MemLp (v k) 2 P
  integral_init : ∫ ω, x 0 ω ∂P = M.m₀
  integral_w : ∀ k, ∫ ω, w k ω ∂P = 0
  integral_v : ∀ k, ∫ ω, v k ω ∂P = 0
  cov_init : ∀ a b : EuclideanSpace ℝ ι,
    cov[fun ω ↦ ⟪a, x 0 ω⟫, fun ω ↦ ⟪b, x 0 ω⟫; P] = ⟪a, M.P₀.toEuclideanLin b⟫
  cov_w : ∀ k (a b : EuclideanSpace ℝ ι),
    cov[fun ω ↦ ⟪a, w k ω⟫, fun ω ↦ ⟪b, w k ω⟫; P] = ⟪a, (M.Q k).toEuclideanLin b⟫
  cov_v : ∀ k (a b : EuclideanSpace ℝ κ),
    cov[fun ω ↦ ⟪a, v k ω⟫, fun ω ↦ ⟪b, v k ω⟫; P] = ⟪a, (M.R k).toEuclideanLin b⟫
  cov_init_w : ∀ k (a b : EuclideanSpace ℝ ι),
    cov[fun ω ↦ ⟪a, x 0 ω⟫, fun ω ↦ ⟪b, w k ω⟫; P] = 0
  cov_init_v : ∀ k (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
    cov[fun ω ↦ ⟪a, x 0 ω⟫, fun ω ↦ ⟪b, v k ω⟫; P] = 0
  cov_w_w : ∀ j k, j ≠ k → ∀ a b : EuclideanSpace ℝ ι,
    cov[fun ω ↦ ⟪a, w j ω⟫, fun ω ↦ ⟪b, w k ω⟫; P] = 0
  cov_v_v : ∀ j k, j ≠ k → ∀ a b : EuclideanSpace ℝ κ,
    cov[fun ω ↦ ⟪a, v j ω⟫, fun ω ↦ ⟪b, v k ω⟫; P] = 0
  cov_w_v : ∀ j k (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
    cov[fun ω ↦ ⟪a, w j ω⟫, fun ω ↦ ⟪b, v k ω⟫; P] = 0

namespace IsSecondOrderModel

variable {M : StateSpaceModel ι κ} {x : ℕ → Ω → EuclideanSpace ℝ ι}
  {y : ℕ → Ω → EuclideanSpace ℝ κ} {w : ℕ → Ω → EuclideanSpace ℝ ι}
  {v : ℕ → Ω → EuclideanSpace ℝ κ}

/-! ### The covariances of the model are positive semidefinite -/

/-- The initial covariance `P₀` of a second-order model is positive semidefinite. -/
theorem posSemidef_P₀ (h : M.IsSecondOrderModel P x y w v) :
    M.P₀.PosSemidef :=
  (hasCrossCov_iff.mpr h.cov_init).posSemidef

/-- The process-noise covariances `Q k` of a second-order model are positive semidefinite. -/
theorem posSemidef_Q (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    (M.Q k).PosSemidef :=
  (hasCrossCov_iff.mpr (h.cov_w k)).posSemidef

/-- The observation-noise covariances `R k` of a second-order model are positive semidefinite. -/
theorem posSemidef_R (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    (M.R k).PosSemidef :=
  (hasCrossCov_iff.mpr (h.cov_v k)).posSemidef

/-! ### The state and the observations against the noises -/

variable (h : M.IsSecondOrderModel P x y w v)
include h

/-- The state of a second-order model is square integrable. -/
theorem memLp_state (k : ℕ) : MemLp (x k) 2 P := by
  induction k with
  | zero => exact h.memLp_init
  | succ k ih =>
    rw [funext (h.state_succ k)]
    exact (memLp_toEuclideanLin _ ih).add (h.memLp_w k)

/-- The observations of a second-order model are square integrable. -/
theorem memLp_obs (k : ℕ) : MemLp (y k) 2 P := by
  rw [funext (h.obs k)]
  exact (memLp_toEuclideanLin _ (h.memLp_state k)).add (h.memLp_v k)

/-- The process noises are uncorrelated with the observation noises. -/
theorem hasCrossCov_w_v (j k : ℕ) : HasCrossCov P (w j) (v k) 0 :=
  hasCrossCov_zero_iff.mpr (h.cov_w_v j k)

/-- The process noises at distinct times are uncorrelated. -/
theorem hasCrossCov_w_w {j k : ℕ} (hjk : j ≠ k) : HasCrossCov P (w j) (w k) 0 :=
  hasCrossCov_zero_iff.mpr (h.cov_w_w j k hjk)

/-- The observation noises at distinct times are uncorrelated. -/
theorem hasCrossCov_v_v {j k : ℕ} (hjk : j ≠ k) : HasCrossCov P (v j) (v k) 0 :=
  hasCrossCov_zero_iff.mpr (h.cov_v_v j k hjk)

/-- The filtering error is the corrected prediction error:
`x k - x̂(k|k) = (1 - K C) (x k - x̂(k|k-1)) - K v k`. -/
private theorem filtError_eq (k : ℕ) (ω : Ω) :
    x k ω - M.filtMean (fun j ↦ y j ω) k =
      (1 - M.gain k * M.C k).toEuclideanLin (x k ω - M.predMean (fun j ↦ y j ω) k) -
        (M.gain k).toEuclideanLin (v k ω) := by
  have hG : ∀ e, (1 - M.gain k * M.C k).toEuclideanLin e =
      e - (M.gain k).toEuclideanLin ((M.C k).toEuclideanLin e) := by
    simp [toLpLin_apply, mulVec_mulVec]
  rw [hG, filtMean_def, h.obs k ω]
  simp only [map_sub, map_add]
  abel

/-- The next prediction error is the propagated filtering error:
`x (k + 1) - x̂(k+1|k) = A (x k - x̂(k|k)) + w k`. -/
private theorem predError_succ_eq (k : ℕ) (ω : Ω) :
    x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1) =
      (M.A k).toEuclideanLin (x k ω - M.filtMean (fun j ↦ y j ω) k) + w k ω := by
  rw [predMean_succ, h.state_succ k ω, map_sub]
  abel

variable [IsFiniteMeasure P]

/-- The state `x i` is uncorrelated with the process noises from time `i` on. -/
theorem hasCrossCov_state_w {i j : ℕ} (hij : i ≤ j) : HasCrossCov P (x i) (w j) 0 := by
  induction i with
  | zero => exact hasCrossCov_zero_iff.mpr (h.cov_init_w j)
  | succ i ih =>
    rw [funext (h.state_succ i)]
    simpa using HasCrossCov.map_add_left (M.A i) (h.memLp_state i) (h.memLp_w i) (h.memLp_w j)
      (ih (by omega)) (h.hasCrossCov_w_w (by omega))

/-- The state is uncorrelated with every observation noise. -/
theorem hasCrossCov_state_v (i j : ℕ) : HasCrossCov P (x i) (v j) 0 := by
  induction i with
  | zero => exact hasCrossCov_zero_iff.mpr (h.cov_init_v j)
  | succ i ih =>
    rw [funext (h.state_succ i)]
    simpa using HasCrossCov.map_add_left (M.A i) (h.memLp_state i) (h.memLp_w i) (h.memLp_v j)
      ih (h.hasCrossCov_w_v i j)

/-- The observation `y i` is uncorrelated with the process noises from time `i` on. -/
theorem hasCrossCov_obs_w {i j : ℕ} (hij : i ≤ j) : HasCrossCov P (y i) (w j) 0 := by
  rw [funext (h.obs i)]
  simpa using HasCrossCov.map_add_left (M.C i) (h.memLp_state i) (h.memLp_v i) (h.memLp_w j)
    (h.hasCrossCov_state_w hij) (h.hasCrossCov_w_v j i).symm

/-- The observation `y i` is uncorrelated with the observation noises after time `i`. -/
theorem hasCrossCov_obs_v {i j : ℕ} (hij : i < j) : HasCrossCov P (y i) (v j) 0 := by
  rw [funext (h.obs i)]
  simpa using HasCrossCov.map_add_left (M.C i) (h.memLp_state i) (h.memLp_v i) (h.memLp_v j)
    (h.hasCrossCov_state_v i j) (h.hasCrossCov_v_v hij.ne)

omit h [IsFiniteMeasure P]

/-! ### The induction on the errors -/

variable [IsProbabilityMeasure P]

/-- The second-order description of an estimation error `e` of the state `x k` with covariance
`S`: `e` is square integrable with mean zero, has covariance `S` and cross-covariance `S` with the
state `x k`, and is uncorrelated with the observations before time `nObs`, the process noises from
time `nW` on and the observation noises from time `nV` on. The prediction error at time `k`
satisfies it with `nObs = nW = nV = k`, the filtering error with `nObs = nV = k + 1`, `nW = k`. -/
private structure IsErrorSpec (P : Measure Ω) (x : ℕ → Ω → EuclideanSpace ℝ ι)
    (y : ℕ → Ω → EuclideanSpace ℝ κ) (w : ℕ → Ω → EuclideanSpace ℝ ι)
    (v : ℕ → Ω → EuclideanSpace ℝ κ) (e : Ω → EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (k nObs nW nV : ℕ) : Prop where
  memLp : MemLp e 2 P
  integral_eq_zero : ∫ ω, e ω ∂P = 0
  cov_self : HasCrossCov P e e S
  cov_state : HasCrossCov P e (x k) S
  cov_obs : ∀ i < nObs, HasCrossCov P e (y i) 0
  cov_w : ∀ j, nW ≤ j → HasCrossCov P e (w j) 0
  cov_v : ∀ j, nV ≤ j → HasCrossCov P e (v j) 0

/-- At time `0` the prediction error is `x 0 - m₀`. -/
private theorem isErrorSpec_zero (h : M.IsSecondOrderModel P x y w v) :
    IsErrorSpec P x y w v (fun ω ↦ x 0 ω - M.m₀) M.P₀ 0 0 0 0 := by
  have hx := h.memLp_init
  have hxi := hx.integrable one_le_two
  have h0 : HasCrossCov P (x 0) (x 0) M.P₀ := hasCrossCov_iff.mpr h.cov_init
  refine ⟨hx.sub (memLp_const _), ?_, ?_, h0.sub_const_left hxi _, fun i hi ↦ absurd hi
    (Nat.not_lt_zero i), fun j _ ↦ (hasCrossCov_zero_iff.mpr (h.cov_init_w j)).sub_const_left hxi _,
    fun j _ ↦ (hasCrossCov_zero_iff.mpr (h.cov_init_v j)).sub_const_left hxi _⟩
  · simp [integral_sub hxi (integrable_const _), h.integral_init]
  · exact (h0.sub_const_left hxi _).sub_const_right hxi _

/-- The correction step: if `ε` is a prediction error at time `k` with covariance `Pk` and the
observation noise `R k` is positive definite, then `(1 - K C) ε - K v k`, with `K` the Kalman gain
of `Pk`, is a filtering error at time `k` with covariance the measurement update of `Pk`. -/
private theorem IsErrorSpec.correct (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    {ε : Ω → EuclideanSpace ℝ ι} {Pk : Matrix ι ι ℝ} (hε : IsErrorSpec P x y w v ε Pk k k k k)
    (hR : (M.R k).PosDef) :
    IsErrorSpec P x y w v (fun ω ↦ (1 - kalmanGain (M.C k) (M.R k) Pk * M.C k).toEuclideanLin
        (ε ω) - (kalmanGain (M.C k) (M.R k) Pk).toEuclideanLin (v k ω))
      (measurementUpdate (M.C k) (M.R k) Pk) k (k + 1) k (k + 1) := by
  set K := kalmanGain (M.C k) (M.R k) Pk
  set G := 1 - K * M.C k
  have hPk := hε.cov_self.posSemidef
  have hS : IsUnit (innovationCov (M.C k) (M.R k) Pk) := (hPk.posDef_innovationCov hR _).isUnit
  have hv := h.memLp_v k
  have hε2 := hε.memLp
  have hf2 := (memLp_toEuclideanLin G hε2).sub (memLp_toEuclideanLin K hv)
  have hvR : HasCrossCov P (v k) (v k) (M.R k) := hasCrossCov_iff.mpr (h.cov_v k)
  have hvε : HasCrossCov P (v k) ε 0 := by simpa using (hε.cov_v k le_rfl).symm
  have hfε := HasCrossCov.map_sub_map_left G K hε2 hv hε2 hε.cov_self hvε
  have hfv := HasCrossCov.map_sub_map_left G K hε2 hv hv (hε.cov_v k le_rfl) hvR
  refine ⟨hf2, ?_, ?_, ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp [integral_sub ((memLp_toEuclideanLin G hε2).integrable one_le_two)
      ((memLp_toEuclideanLin K hv).integrable one_le_two),
      integral_toEuclideanLin G (hε2.integrable one_le_two),
      integral_toEuclideanLin K (hv.integrable one_le_two), hε.integral_eq_zero, h.integral_v]
  · -- The covariance is the Joseph form of the Kalman gain.
    convert HasCrossCov.map_sub_map_left G K hε2 hv hf2 hfε.symm hfv.symm using 1
    rw [← joseph_kalmanGain hPk.isHermitian.isSymm hR.isHermitian.isSymm hS]
    simp [G, K, transpose_sub, Matrix.mul_assoc, hPk.isHermitian.isSymm.eq,
      hR.isHermitian.isSymm.eq]
  · convert HasCrossCov.map_sub_map_left G K hε2 hv (h.memLp_state k) hε.cov_state
      (h.hasCrossCov_state_v k k).symm using 1
    simp [G, K, measurementUpdate_def, Matrix.sub_mul]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hik
    · simpa using HasCrossCov.map_sub_map_left G K hε2 hv (h.memLp_obs i) (hε.cov_obs i hi)
        (h.hasCrossCov_obs_v hi).symm
    · -- The cross-covariance with `y k` is `(1 - K C) P Cᵀ - K R = P Cᵀ - K S = 0`.
      subst i
      have hy := h.memLp_obs k
      rw [funext (h.obs k)] at hy ⊢
      have hxC := memLp_toEuclideanLin (M.C k) (h.memLp_state k)
      convert HasCrossCov.map_sub_map_left G K hε2 hv hy
        (HasCrossCov.add_right hε2 hxC hv (hε.cov_state.map_right (M.C k)) (hε.cov_v k le_rfl))
        (HasCrossCov.add_right hv hxC hv ((h.hasCrossCov_state_v k k).symm.map_right (M.C k)) hvR)
        using 1
      have hKS := kalmanGain_mul_innovationCov hS
      simp only [innovationCov_def, G, K, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add,
        Matrix.mul_assoc, transpose_zero, Matrix.zero_mul, add_zero, zero_add] at hKS ⊢
      linear_combination (norm := module) hKS
  · simpa using HasCrossCov.map_sub_map_left G K hε2 hv (h.memLp_w j) (hε.cov_w j hj)
      (h.hasCrossCov_w_v j k).symm
  · simpa using HasCrossCov.map_sub_map_left G K hε2 hv (h.memLp_v j) (hε.cov_v j (by omega))
      (h.hasCrossCov_v_v (by omega : k ≠ j))

/-- The prediction step: if `f` is a filtering error at time `k` with covariance `Pf`, then
`A k f + w k` is a prediction error at time `k + 1` with covariance the time update of `Pf`. -/
private theorem IsErrorSpec.predict (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    {f : Ω → EuclideanSpace ℝ ι} {Pf : Matrix ι ι ℝ}
    (hf : IsErrorSpec P x y w v f Pf k (k + 1) k (k + 1)) :
    IsErrorSpec P x y w v (fun ω ↦ (M.A k).toEuclideanLin (f ω) + w k ω)
      (timeUpdate (M.A k) (M.Q k) Pf) (k + 1) (k + 1) (k + 1) (k + 1) := by
  have hf2 := hf.memLp
  have hw := h.memLp_w k
  have hAf := memLp_toEuclideanLin (M.A k) hf2
  have hwQ : HasCrossCov P (w k) (w k) (M.Q k) := hasCrossCov_iff.mpr (h.cov_w k)
  have hfw := hf.cov_w k le_rfl
  have he2 : MemLp (fun ω ↦ (M.A k).toEuclideanLin (f ω) + w k ω) 2 P := hAf.add hw
  -- The cross-covariances with `A k Z + w k` for `Z` the filtering error and the state.
  have hfe := HasCrossCov.add_right hf2 hAf hw (hf.cov_self.map_right (M.A k)) hfw
  have hwe := HasCrossCov.add_right hw hAf hw (hfw.symm.map_right (M.A k)) hwQ
  have hxA := memLp_toEuclideanLin (M.A k) (h.memLp_state k)
  have hfx := HasCrossCov.add_right hf2 hxA hw (hf.cov_state.map_right (M.A k)) hfw
  have hwx := HasCrossCov.add_right hw hxA hw
    ((h.hasCrossCov_state_w le_rfl).symm.map_right (M.A k)) hwQ
  refine ⟨he2, ?_, ?_, ?_, fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · simp [integral_add (hAf.integrable one_le_two) (hw.integrable one_le_two),
      integral_toEuclideanLin _ (hf2.integrable one_le_two), hf.integral_eq_zero, h.integral_w]
  · simpa [timeUpdate_def, Matrix.mul_assoc] using
      HasCrossCov.map_add_left (M.A k) hf2 hw he2 hfe hwe
  · rw [funext (h.state_succ k)]
    have hx2 : MemLp (fun ω ↦ (M.A k).toEuclideanLin (x k ω) + w k ω) 2 P := hxA.add hw
    simpa [timeUpdate_def, Matrix.mul_assoc] using
      HasCrossCov.map_add_left (M.A k) hf2 hw hx2 hfx hwx
  · simpa using HasCrossCov.map_add_left (M.A k) hf2 hw (h.memLp_obs i) (hf.cov_obs i hi)
      (h.hasCrossCov_obs_w (by omega : i ≤ k)).symm
  · simpa using HasCrossCov.map_add_left (M.A k) hf2 hw (h.memLp_w j) (hf.cov_w j (by omega))
      (h.hasCrossCov_w_w (by omega : k ≠ j))
  · simpa using HasCrossCov.map_add_left (M.A k) hf2 hw (h.memLp_v j) (hf.cov_v j hj)
      (h.hasCrossCov_w_v k j)

/-- The correction step on the actual errors: if the prediction error at time `k` satisfies the
second-order description with covariance `P(k|k-1)` and `R k` is positive definite, then the
filtering error at time `k` satisfies it with covariance `P(k|k)`. -/
private theorem IsErrorSpec.filtError (h : M.IsSecondOrderModel P x y w v) {k : ℕ}
    (hp : IsErrorSpec P x y w v (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) (M.predCov k)
      k k k k)
    (hR : (M.R k).PosDef) :
    IsErrorSpec P x y w v (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) (M.filtCov k)
      k (k + 1) k (k + 1) := by
  have hf := hp.correct h hR
  rw [← gain_def, ← filtCov_def] at hf
  simp_rw [← h.filtError_eq k] at hf
  exact hf

/-- The prediction error at time `k` satisfies the second-order description with covariance
`P(k|k-1)`. -/
private theorem isErrorSpec_predError (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j < k, (M.R j).PosDef) :
    IsErrorSpec P x y w v (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) (M.predCov k)
      k k k k := by
  induction k with
  | zero => simpa using h.isErrorSpec_zero
  | succ k ih =>
    rw [funext (h.predError_succ_eq k), predCov_succ, riccatiMap_def, ← filtCov_def]
    exact ((ih fun j hj ↦ hR j (by omega)).filtError h (hR k (by omega))).predict h

/-- The filtering error at time `k` satisfies the second-order description with covariance
`P(k|k)`. -/
private theorem isErrorSpec_filtError (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    IsErrorSpec P x y w v (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) (M.filtCov k)
      k (k + 1) k (k + 1) :=
  (h.isErrorSpec_predError k fun j hj ↦ hR j hj.le).filtError h (hR k le_rfl)

/-! ### The orthogonality principle -/

/-- **The orthogonality principle for the filtered mean.** In a second-order model on a
probability space whose observation-noise covariances up to time `k` are positive definite, the
filtering error `x k - x̂(k|k)` has mean zero, is uncorrelated with every observation `y i` with
`i ≤ k`, and has covariance `P(k|k)`. -/
theorem filtError_orthogonal (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫ ω, (x k ω - M.filtMean (fun j ↦ y j ω) k) ∂P = 0 ∧
      (∀ i ≤ k, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x k ω - M.filtMean (fun j ↦ y j ω) k⟫, fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x k ω - M.filtMean (fun j ↦ y j ω) k⟫,
          fun ω ↦ ⟪b, x k ω - M.filtMean (fun j ↦ y j ω) k⟫; P] =
          ⟪a, (M.filtCov k).toEuclideanLin b⟫ := by
  have he := h.isErrorSpec_filtError k hR
  exact ⟨he.integral_eq_zero, fun i hi ↦ hasCrossCov_zero_iff.mp (he.cov_obs i (by omega)),
    hasCrossCov_iff.mp he.cov_self⟩

/-- **The orthogonality principle for the predicted mean.** In a second-order model on a
probability space whose observation-noise covariances up to time `k` are positive definite, the
prediction error `x (k + 1) - x̂(k+1|k)` has mean zero, is uncorrelated with every observation
`y i` with `i ≤ k`, and has covariance `P(k+1|k)`. -/
theorem predError_orthogonal (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    ∫ ω, (x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) ∂P = 0 ∧
      (∀ i ≤ k, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫,
          fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫,
          fun ω ↦ ⟪b, x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)⟫; P] =
          ⟪a, (M.predCov (k + 1)).toEuclideanLin b⟫ := by
  have he := h.isErrorSpec_predError (k + 1) fun j hj ↦ hR j (by omega)
  exact ⟨he.integral_eq_zero, fun i hi ↦ hasCrossCov_zero_iff.mp (he.cov_obs i (by omega)),
    hasCrossCov_iff.mp he.cov_self⟩

/-! ### The prediction error at every time

The orthogonality principle for the predicted mean is stated at the times `k + 1`, after an
observation. The following statements include the time `0`, where the prediction error is
`x 0 - m₀`. -/

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the prediction error `x k - x̂(k|k-1)` has mean zero. -/
theorem integral_predError (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ i < k, (M.R i).PosDef) :
    ∫ ω, (x k ω - M.predMean (fun i ↦ y i ω) k) ∂P = 0 :=
  (h.isErrorSpec_predError k hR).integral_eq_zero

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the prediction error `x k - x̂(k|k-1)` has covariance
`P(k|k-1)`. -/
theorem hasCrossCov_predError_self (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ i < k, (M.R i).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.predMean (fun i ↦ y i ω) k)
      (fun ω ↦ x k ω - M.predMean (fun i ↦ y i ω) k) (M.predCov k) :=
  (h.isErrorSpec_predError k hR).cov_self

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the prediction error `x k - x̂(k|k-1)` is uncorrelated with the
observations before time `k`. -/
theorem hasCrossCov_predError_obs (h : M.IsSecondOrderModel P x y w v) {i k : ℕ} (hik : i < k)
    (hR : ∀ j < k, (M.R j).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) (y i) 0 :=
  (h.isErrorSpec_predError k hR).cov_obs i hik

/-! ### The errors against the later noises -/

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the filtering error `x k - x̂(k|k)` and the next prediction error
`x (k + 1) - x̂(k+1|k)` have cross-covariance `P(k|k) A(k)ᵀ`. -/
theorem hasCrossCov_filtError_predError_succ (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k)
      (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1))
      (M.filtCov k * (M.A k)ᵀ) := by
  have hf := h.isErrorSpec_filtError k hR
  rw [funext (h.predError_succ_eq k)]
  simpa using HasCrossCov.add_right hf.memLp (memLp_toEuclideanLin (M.A k) hf.memLp) (h.memLp_w k)
    (hf.cov_self.map_right (M.A k)) (hf.cov_w k le_rfl)

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the filtering error `x k - x̂(k|k)` is uncorrelated with the
process noises from time `k` on. -/
theorem hasCrossCov_filtError_w (h : M.IsSecondOrderModel P x y w v) {k j : ℕ} (hkj : k ≤ j)
    (hR : ∀ i ≤ k, (M.R i).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun i ↦ y i ω) k) (w j) 0 :=
  (h.isErrorSpec_filtError k hR).cov_w j hkj

/-- In a second-order model on a probability space whose observation-noise covariances up to
time `k` are positive definite, the filtering error `x k - x̂(k|k)` is uncorrelated with the
observation noises after time `k`. -/
theorem hasCrossCov_filtError_v (h : M.IsSecondOrderModel P x y w v) {k j : ℕ} (hkj : k < j)
    (hR : ∀ i ≤ k, (M.R i).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun i ↦ y i ω) k) (v j) 0 :=
  (h.isErrorSpec_filtError k hR).cov_v j hkj

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the prediction error `x k - x̂(k|k-1)` is uncorrelated with the
process noises from time `k` on. -/
theorem hasCrossCov_predError_w (h : M.IsSecondOrderModel P x y w v) {k j : ℕ} (hkj : k ≤ j)
    (hR : ∀ i < k, (M.R i).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.predMean (fun i ↦ y i ω) k) (w j) 0 :=
  (h.isErrorSpec_predError k hR).cov_w j hkj

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the prediction error `x k - x̂(k|k-1)` is uncorrelated with the
observation noises from time `k` on. -/
theorem hasCrossCov_predError_v (h : M.IsSecondOrderModel P x y w v) {k j : ℕ} (hkj : k ≤ j)
    (hR : ∀ i < k, (M.R i).PosDef) :
    HasCrossCov P (fun ω ↦ x k ω - M.predMean (fun i ↦ y i ω) k) (v j) 0 :=
  (h.isErrorSpec_predError k hR).cov_v j hkj

end IsSecondOrderModel

end StateSpaceModel

end TauCeti
