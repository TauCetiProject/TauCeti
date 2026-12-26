/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.KalmanFilter.GaussianModel
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.Probability.KalmanFilter.AffineEstimator
import all TauCeti.Probability.KalmanFilter.Recursion

/-!
# The Rauch–Tung–Striebel smoother

Given the observations `y 0, …, y N` of a linear state-space model
(`TauCeti.StateSpaceModel`), the smoother estimates the state `x k` at a time `k ≤ N` from all of
them, the later ones included. It runs backwards from the Kalman filter: at `k = N` the smoothed
mean and covariance are the filtered ones, and with the smoother gain
`J = P(k|k) A(k)ᵀ P(k+1|k)⁻¹`,

* `P(k|N) = P(k|k) + J (P(k+1|N) - P(k+1|k)) Jᵀ`,
* `x̂(k|N) = x̂(k|k) + J (x̂(k+1|N) - x̂(k+1|k))`.

In the second-order model on a probability space, with positive definite observation-noise
covariances and invertible predicted covariances `P(j+1|j)` for `k ≤ j < N`, the smoothing error
`x k - x̂(k|N)` has mean zero, is uncorrelated with every observation `y i`, `i ≤ N`, and has
covariance `P(k|N)`. No distributional assumption is made.

## Main definitions

* `TauCeti.StateSpaceModel.smootherGain`: the smoother gain `J`.
* `TauCeti.StateSpaceModel.smoothCov` and `TauCeti.StateSpaceModel.smoothMean`: the smoothed
  covariance `P(k|N)` and, along an observation sequence, the smoothed mean `x̂(k|N)`. They are
  `TauCeti.StateSpaceModel.smoothCovBack` and `TauCeti.StateSpaceModel.smoothMeanBack` after
  `N - k` steps back from the horizon.

## Main results

* `TauCeti.StateSpaceModel.smoothCov_of_lt` and `TauCeti.StateSpaceModel.smoothMean_of_lt`: the
  backward recursion.
* `TauCeti.StateSpaceModel.smootherGain_mul_predCov` and
  `TauCeti.StateSpaceModel.smootherGain_of_not_isUnit`: the smoother gain `J` satisfies
  `J P(k+1|k) = P(k|k) A(k)ᵀ` if `P(k+1|k)` is invertible, and is `0` otherwise.
* `TauCeti.StateSpaceModel.posSemidef_smoothCov`: the smoothed covariances over the horizon `N` are
  positive semidefinite if `P₀`, the `Q j`, `j < N`, and the `R j`, `j ≤ N`, are.
* `TauCeti.StateSpaceModel.exists_horizon_isUnit_predCov`: for `k ≤ N`, the smoothed mean and
  covariance at time `k` over the horizon `N` are those over a horizon `n`, `k ≤ n ≤ N`, for which
  the predicted covariances `P(j+1|j)`, `k ≤ j < n`, are invertible.
* `TauCeti.StateSpaceModel.exists_affineMap_smoothMean` and
  `TauCeti.StateSpaceModel.smoothMean_congr`: the smoothed mean is an affine function of the
  observations up to time `N`, and depends on no others.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.smoothError_orthogonal`: the orthogonality
  principle for the smoothed mean.

## Implementation notes

The recursion is on the number `N - k` of steps back from the horizon `N`, so for `k ≥ N` the values
`smoothCov M N k` and `smoothMean M ys N k` are the filtered covariance and mean at time `N`.

With `f = x k - x̂(k|k)` and `ε = x (k+1) - x̂(k+1|k)`, the smoothing error is
`(f - J ε) + J (x (k+1) - x̂(k+1|N))`. The identity `J P(k+1|k) = P(k|k) A(k)ᵀ`, which holds when
`P(k+1|k)` is invertible, makes `f - J ε` uncorrelated with `ε`. It is then uncorrelated with
`x (k+1)`, with every later state, and so with every observation. This gives the orthogonality and
the covariance by induction from `k = N` downwards.

## References

* H. E. Rauch, F. Tung, C. T. Striebel, *Maximum likelihood estimates of linear dynamic systems*,
  AIAA J. 3 (1965), 1445–1450.
* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §7.4,
  equations (4.5) to (4.7), p. 189.
* Simo Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press, 2013,
  Theorem 8.2, p. 136.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace TauCeti

namespace StateSpaceModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (M : StateSpaceModel ι κ)

/-! ### The backward recursion -/

/-- The smoother gain `J = P(k|k) A(k)ᵀ P(k+1|k)⁻¹` at time `k`. It is the Kalman gain for the
observation `x (k + 1) = A(k) x k + w k` of the state `x k` with covariance `P(k|k)`. -/
def smootherGain (k : ℕ) : Matrix ι ι ℝ :=
  kalmanGain (M.A k) (M.Q k) (M.filtCov k)

theorem smootherGain_def (k : ℕ) :
    M.smootherGain k = M.filtCov k * (M.A k)ᵀ * (M.predCov (k + 1))⁻¹ := by
  rw [smootherGain, kalmanGain_def, innovationCov_def, predCov_succ_eq_timeUpdate, timeUpdate_def]

/-- The smoother gain solves `J P(k+1|k) = P(k|k) A(k)ᵀ` when `P(k+1|k)` is invertible. -/
theorem smootherGain_mul_predCov {k : ℕ} (h : IsUnit (M.predCov (k + 1))) :
    M.smootherGain k * M.predCov (k + 1) = M.filtCov k * (M.A k)ᵀ := by
  rw [predCov_succ_eq_timeUpdate, timeUpdate_def, ← innovationCov_def] at h ⊢
  exact kalmanGain_mul_innovationCov h

/-- The smoother gain at time `k` is `0` when `P(k+1|k)` is singular. -/
theorem smootherGain_of_not_isUnit {k : ℕ} (h : ¬IsUnit (M.predCov (k + 1))) :
    M.smootherGain k = 0 := by
  rw [predCov_succ_eq_timeUpdate, timeUpdate_def, ← innovationCov_def] at h
  exact kalmanGain_of_not_isUnit h

/-- The smoothed covariances over the horizon `N`, by the number of steps back from `N`: the
filtered covariance `P(N|N)` at `0`, and `P(k|k) + J (P(k+1|N) - P(k+1|k)) Jᵀ` at `j + 1`, where
`k = N - (j + 1)` and `J` is the smoother gain at time `k`. -/
def smoothCovBack (N : ℕ) : ℕ → Matrix ι ι ℝ
  | 0 => M.filtCov N
  | j + 1 => M.filtCov (N - (j + 1)) + M.smootherGain (N - (j + 1)) *
      (smoothCovBack N j - M.predCov (N - (j + 1) + 1)) * (M.smootherGain (N - (j + 1)))ᵀ

@[simp]
theorem smoothCovBack_zero (N : ℕ) : M.smoothCovBack N 0 = M.filtCov N := (rfl)

@[simp]
theorem smoothCovBack_succ (N j : ℕ) :
    M.smoothCovBack N (j + 1) = M.filtCov (N - (j + 1)) + M.smootherGain (N - (j + 1)) *
      (M.smoothCovBack N j - M.predCov (N - (j + 1) + 1)) * (M.smootherGain (N - (j + 1)))ᵀ := (rfl)

/-- The smoothed covariance `P(k|N)` at a time `k ≤ N`. -/
def smoothCov (N k : ℕ) : Matrix ι ι ℝ := M.smoothCovBack N (N - k)

theorem smoothCov_def (N k : ℕ) : M.smoothCov N k = M.smoothCovBack N (N - k) := (rfl)

/-- The smoothed means over the horizon `N` along the observation sequence `ys`, by the number of
steps back from `N`: the filtered mean `x̂(N|N)` at `0`, and
`x̂(k|k) + J (x̂(k+1|N) - x̂(k+1|k))` at `j + 1`, where `k = N - (j + 1)` and `J` is the smoother
gain at time `k`. -/
def smoothMeanBack (ys : ℕ → EuclideanSpace ℝ κ) (N : ℕ) : ℕ → EuclideanSpace ℝ ι
  | 0 => M.filtMean ys N
  | j + 1 => M.filtMean ys (N - (j + 1)) + (M.smootherGain (N - (j + 1))).toEuclideanLin
      (smoothMeanBack ys N j - M.predMean ys (N - (j + 1) + 1))

/-- The smoothed mean `x̂(k|N)` at a time `k ≤ N` along the observation sequence `ys`. It reads
`ys j` for `j ≤ N` only. -/
def smoothMean (ys : ℕ → EuclideanSpace ℝ κ) (N k : ℕ) : EuclideanSpace ℝ ι :=
  M.smoothMeanBack ys N (N - k)

/-- At the horizon the smoothed covariance is the filtered covariance. -/
@[simp]
theorem smoothCov_self (N : ℕ) : M.smoothCov N N = M.filtCov N := by
  simp [smoothCov]

/-- The backward recursion of the smoothed covariance. -/
theorem smoothCov_of_lt {N k : ℕ} (hk : k < N) :
    M.smoothCov N k = M.filtCov k +
      M.smootherGain k * (M.smoothCov N (k + 1) - M.predCov (k + 1)) * (M.smootherGain k)ᵀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp [smoothCov, Nat.add_assoc, Nat.add_sub_add_left, -predCov_succ]

variable {M} in
/-- If `P₀`, the `Q j` for `j < N` and the `R j` for `j ≤ N` are positive semidefinite, so is the
smoothed covariance `P(k|N)`. The predicted covariances may be singular. -/
theorem posSemidef_smoothCov {N k : ℕ} (hP₀ : M.P₀.PosSemidef)
    (hQ : ∀ j < N, (M.Q j).PosSemidef) (hR : ∀ j ≤ N, (M.R j).PosSemidef) :
    (M.smoothCov N k).PosSemidef := by
  have hN := posSemidef_filtCov hP₀ hQ hR
  rcases le_total N k with hk | hk
  · rwa [smoothCov_def, Nat.sub_eq_zero_of_le hk, smoothCovBack_zero]
  induction hk using Nat.decreasingInduction with
  | self => rwa [smoothCov_self]
  | of_succ k hk ih =>
    have hF : (M.filtCov k).PosSemidef :=
      posSemidef_filtCov hP₀ (fun j hj ↦ hQ j (by omega)) fun j hj ↦ hR j (by omega)
    rw [M.smoothCov_of_lt hk]
    by_cases hP : IsUnit (M.predCov (k + 1))
    · -- `P(k|N)` is the measurement update `P(k|k) - J A(k) P(k|k)` plus `J P(k+1|N) Jᵀ`.
      have hU := hF.measurementUpdate (hQ k hk) (M.A k)
      rw [measurementUpdate_def, ← smootherGain] at hU
      have hS : (M.predCov (k + 1)).PosSemidef :=
        posSemidef_predCov hP₀ (fun j hj ↦ hQ j (by omega)) fun j hj ↦ hR j (by omega)
      have hJ := congrArg transpose (M.smootherGain_mul_predCov hP)
      rw [transpose_mul, transpose_mul, transpose_transpose, hS.isHermitian.isSymm.eq,
        hF.isHermitian.isSymm.eq] at hJ
      convert hU.add (ih.mul_mul_transpose_same (M.smootherGain k)) using 1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (M.predCov _), hJ, ← Matrix.mul_assoc]
      abel
    · rwa [M.smootherGain_of_not_isUnit hP, Matrix.zero_mul, Matrix.zero_mul, add_zero]

variable (ys : ℕ → EuclideanSpace ℝ κ)

@[simp]
theorem smoothMeanBack_zero (N : ℕ) : M.smoothMeanBack ys N 0 = M.filtMean ys N := (rfl)

@[simp]
theorem smoothMeanBack_succ (N j : ℕ) :
    M.smoothMeanBack ys N (j + 1) = M.filtMean ys (N - (j + 1)) +
      (M.smootherGain (N - (j + 1))).toEuclideanLin
        (M.smoothMeanBack ys N j - M.predMean ys (N - (j + 1) + 1)) := (rfl)

theorem smoothMean_def (N k : ℕ) : M.smoothMean ys N k = M.smoothMeanBack ys N (N - k) := (rfl)

/-- At the horizon the smoothed mean is the filtered mean. -/
@[simp]
theorem smoothMean_self (N : ℕ) : M.smoothMean ys N N = M.filtMean ys N := by
  simp [smoothMean]

/-- The backward recursion of the smoothed mean. -/
theorem smoothMean_of_lt {N k : ℕ} (hk : k < N) :
    M.smoothMean ys N k = M.filtMean ys k +
      (M.smootherGain k).toEuclideanLin (M.smoothMean ys N (k + 1) - M.predMean ys (k + 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp [smoothMean, Nat.add_assoc, Nat.add_sub_add_left, -predMean_succ]

/-- For `k ≤ N` there is a horizon `n`, `k ≤ n ≤ N`, such that the predicted covariances `P(j+1|j)`,
`k ≤ j < n`, are invertible and the smoothed mean and covariance at time `k` over the horizon `N`
are those over the horizon `n`. -/
theorem exists_horizon_isUnit_predCov {N k : ℕ} (hk : k ≤ N) :
    ∃ n, k ≤ n ∧ n ≤ N ∧ (∀ j, k ≤ j → j < n → IsUnit (M.predCov (j + 1))) ∧
      (∀ ys, M.smoothMean ys N k = M.smoothMean ys n k) ∧ M.smoothCov N k = M.smoothCov n k := by
  induction hk using Nat.decreasingInduction with
  | self => exact ⟨N, le_rfl, le_rfl, fun j hj hjN ↦ absurd hjN hj.not_gt, fun _ ↦ rfl, rfl⟩
  | of_succ k hk ih =>
    by_cases hP : IsUnit (M.predCov (k + 1))
    · obtain ⟨n, hkn, hnN, hPn, hmean, hcov⟩ := ih
      refine ⟨n, by omega, hnN, fun j hj hjn ↦ ?_, fun ys ↦ ?_, ?_⟩
      · rcases hj.eq_or_lt with rfl | hj
        · exact hP
        · exact hPn j hj hjn
      · rw [smoothMean_of_lt _ _ hk, smoothMean_of_lt _ _ hkn, hmean]
      · rw [smoothCov_of_lt _ hk, smoothCov_of_lt _ hkn, hcov]
    · -- If `P(k+1|k)` is singular, the smoother gain at time `k` is `0` and the horizon is `k`.
      have hJ := M.smootherGain_of_not_isUnit hP
      refine ⟨k, le_rfl, hk.le, fun j hj hjk ↦ absurd hjk hj.not_gt, fun ys ↦ ?_, ?_⟩
      · rw [smoothMean_of_lt _ _ hk, smoothMean_self, hJ, map_zero, LinearMap.zero_apply, add_zero]
      · rw [smoothCov_of_lt _ hk, smoothCov_self, hJ, Matrix.zero_mul, Matrix.zero_mul, add_zero]

omit ys in
/-- The smoothed mean `x̂(k|N)` is an affine function of the observations `ys j`, `j ≤ N`. -/
theorem exists_affineMap_smoothMean (N k : ℕ) :
    ∃ g : (Fin (N + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι,
      ∀ ys, M.smoothMean ys N k = g fun j ↦ ys j := by
  rcases le_total N k with hk | hk
  · simpa [smoothMean, Nat.sub_eq_zero_of_le hk] using M.exists_affineMap_filtMean N
  induction hk using Nat.decreasingInduction with
  | self => simpa using M.exists_affineMap_filtMean N
  | of_succ k hk ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨f, hf⟩ := M.exists_affineMap_filtMean k
    obtain ⟨p, hp⟩ := M.exists_affineMap_predMean (k + 1)
    -- The filtered and predicted means read the first `k + 1` coordinates of the window.
    let r := (LinearMap.funLeft ℝ (EuclideanSpace ℝ κ)
      (Fin.castLE (by omega : k + 1 ≤ N + 1))).toAffineMap
    refine ⟨f.comp r + (M.smootherGain k).toEuclideanLin.toAffineMap.comp (g - p.comp r),
      fun ys ↦ ?_⟩
    have hr : r (fun j ↦ ys j) = fun j : Fin (k + 1) ↦ ys j :=
      funext fun j ↦ by simp [r, LinearMap.funLeft_apply]
    simp [M.smoothMean_of_lt ys hk, hg, hf, hp, hr, -predMean_succ]

variable {M ys} in
/-- The smoothed mean `x̂(k|N)` depends only on the observations `ys j` with `j ≤ N`. -/
theorem smoothMean_congr {ys' : ℕ → EuclideanSpace ℝ κ} {N : ℕ} (h : ∀ j ≤ N, ys j = ys' j)
    (k : ℕ) : M.smoothMean ys N k = M.smoothMean ys' N k := by
  obtain ⟨g, hg⟩ := M.exists_affineMap_smoothMean N k
  rw [hg, hg]
  exact congrArg g (funext fun j ↦ h j (Nat.lt_succ_iff.mp j.isLt))

omit ys in
/-- Along random observations `y`, the smoothed mean `x̂(k|N)` is an affine function of the
observation window up to time `N`. -/
theorem exists_affineMap_smoothMean_obsWindow {Ω : Type*} (y : ℕ → Ω → EuclideanSpace ℝ κ)
    (N k : ℕ) :
    ∃ g : (Fin (N + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ ι,
      ∀ ω, M.smoothMean (fun j ↦ y j ω) N k = g (obsWindow y N ω) := by
  obtain ⟨g, hg⟩ := M.exists_affineMap_smoothMean N k
  exact ⟨g, fun ω ↦ (hg _).trans (congrArg g (funext fun j ↦ (obsWindow_apply y N ω j).symm))⟩

/-! ### The smoothing error in the second-order model -/

namespace IsSecondOrderModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M}
  {x : ℕ → Ω → EuclideanSpace ℝ ι} {y : ℕ → Ω → EuclideanSpace ℝ κ}
  {w : ℕ → Ω → EuclideanSpace ℝ ι} {v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- The smoothed mean of a second-order model on a finite measure space is square integrable. -/
theorem memLp_smoothMean [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (N k : ℕ) :
    MemLp (fun ω ↦ M.smoothMean (fun j ↦ y j ω) N k) 2 P := by
  obtain ⟨g, hg⟩ := M.exists_affineMap_smoothMean_obsWindow y N k
  simpa only [hg] using h.memLp_affineMap_obsWindow g

variable (M x y) in
/-- The part `u = (x k - x̂(k|k)) - J (x (k + 1) - x̂(k+1|k))` of the smoothing error at time `k`
that does not involve later smoothed means, where `J` is the smoother gain. -/
private def residual (k : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  x k ω - M.filtMean (fun j ↦ y j ω) k -
    (M.smootherGain k).toEuclideanLin (x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1))

private theorem memLp_residual [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (residual M x y k) 2 P :=
  (h.memLp_filtError k).sub (memLp_toEuclideanLin _ (h.memLp_predError (k + 1)))

/-- The cross-covariance of `u` with a random vector, from those of the two errors. -/
private theorem hasCrossCov_residual [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v)
    (k : ℕ) {n : Type*} [Fintype n] [DecidableEq n] {Z : Ω → EuclideanSpace ℝ n} (hZ : MemLp Z 2 P)
    {S S' : Matrix ι n ℝ}
    (hf : HasCrossCov P (fun ω ↦ x k ω - M.filtMean (fun j ↦ y j ω) k) Z S)
    (hε : HasCrossCov P (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) Z S') :
    HasCrossCov P (residual M x y k) Z (S - M.smootherGain k * S') :=
  HasCrossCov.sub_left (h.memLp_filtError k)
    (memLp_toEuclideanLin _ (h.memLp_predError (k + 1))) hZ hf (hε.map_left _)

variable [IsProbabilityMeasure P]

/-- `u` is uncorrelated with the prediction error at time `k + 1`. This is what the smoother gain
is chosen for. -/
private theorem hasCrossCov_residual_predError (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) (hP : IsUnit (M.predCov (k + 1))) :
    HasCrossCov P (residual M x y k)
      (fun ω ↦ x (k + 1) ω - M.predMean (fun j ↦ y j ω) (k + 1)) 0 := by
  convert h.hasCrossCov_residual k (h.memLp_predError (k + 1))
    (h.hasCrossCov_filtError_predError_succ k hR)
    (h.hasCrossCov_predError_self (k + 1) fun j hj ↦ hR j (by omega)) using 1
  rw [M.smootherGain_mul_predCov hP, sub_self]

/-- `u` is uncorrelated with the observations up to time `k`. -/
private theorem hasCrossCov_residual_obs_of_le (h : M.IsSecondOrderModel P x y w v) {i k : ℕ}
    (hik : i ≤ k) (hR : ∀ j ≤ k, (M.R j).PosDef) :
    HasCrossCov P (residual M x y k) (y i) 0 := by
  simpa using h.hasCrossCov_residual k (h.memLp_obs i)
    (hasCrossCov_zero_iff.mpr ((h.filtError_orthogonal k hR).2.1 i hik))
    (h.hasCrossCov_predError_obs (by omega : i < k + 1) fun j hj ↦ hR j (by omega))

/-- `u` is uncorrelated with the states after time `k`. -/
private theorem hasCrossCov_residual_state (h : M.IsSecondOrderModel P x y w v) {i k : ℕ}
    (hki : k < i) (hR : ∀ j ≤ k, (M.R j).PosDef) (hP : IsUnit (M.predCov (k + 1))) :
    HasCrossCov P (residual M x y k) (x i) 0 := by
  induction i, hki using Nat.le_induction with
  | base =>
    -- The state at time `k + 1` is the prediction error plus an affine function of `y 0, …, y k`.
    obtain ⟨g, hg⟩ := M.exists_affineMap_filtMean_obsWindow y k
    have hp : HasCrossCov P (residual M x y k)
        (fun ω ↦ M.predMean (fun j ↦ y j ω) (k + 1)) 0 := by
      simpa [hg] using (h.hasCrossCov_affineMap_obsWindow (h.memLp_residual k)
        (fun i hi ↦ h.hasCrossCov_residual_obs_of_le hi hR) g).map_right (M.A k)
    convert HasCrossCov.add_right (h.memLp_residual k) (h.memLp_predError (k + 1))
      (h.memLp_predMean (k + 1)) (h.hasCrossCov_residual_predError k hR hP) hp using 1
    · exact funext fun ω ↦ (sub_add_cancel _ _).symm
    · rw [add_zero]
  | succ i hki ih =>
    have hw := h.hasCrossCov_residual k (h.memLp_w i)
      (h.hasCrossCov_filtError_w (by omega : k ≤ i) hR)
      (h.hasCrossCov_predError_w (by omega : k + 1 ≤ i) fun j hj ↦ hR j (by omega))
    rw [mul_zero, sub_zero] at hw
    rw [funext (h.state_succ i)]
    simpa using HasCrossCov.add_right (h.memLp_residual k)
      (memLp_toEuclideanLin _ (h.memLp_state i)) (h.memLp_w i) (ih.map_right (M.A i)) hw

/-- `u` is uncorrelated with every observation. -/
private theorem hasCrossCov_residual_obs (h : M.IsSecondOrderModel P x y w v) (i : ℕ) {k : ℕ}
    (hR : ∀ j ≤ k, (M.R j).PosDef) (hP : IsUnit (M.predCov (k + 1))) :
    HasCrossCov P (residual M x y k) (y i) 0 := by
  rcases le_or_gt i k with hik | hki
  · exact h.hasCrossCov_residual_obs_of_le hik hR
  have hv := h.hasCrossCov_residual k (h.memLp_v i) (h.hasCrossCov_filtError_v hki hR)
    (h.hasCrossCov_predError_v (by omega : k + 1 ≤ i) fun j hj ↦ hR j (by omega))
  rw [Matrix.mul_zero, sub_zero] at hv
  rw [funext (h.obs i)]
  simpa using HasCrossCov.add_right (h.memLp_residual k)
    (memLp_toEuclideanLin _ (h.memLp_state i)) (h.memLp_v i)
    ((h.hasCrossCov_residual_state hki hR hP).map_right (M.C i)) hv

/-- `u` has covariance `P(k|k) - J P(k+1|k) Jᵀ`. -/
private theorem hasCrossCov_residual_self (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) (hP : IsUnit (M.predCov (k + 1))) :
    HasCrossCov P (residual M x y k) (residual M x y k)
      (M.filtCov k - M.smootherGain k * M.predCov (k + 1) * (M.smootherGain k)ᵀ) := by
  have hf := h.memLp_filtError k
  have hεε := h.hasCrossCov_predError_self (k + 1) fun j hj ↦ hR j (by omega)
  have huf := h.hasCrossCov_residual k hf
    (hasCrossCov_iff.mpr (h.filtError_orthogonal k hR).2.2)
    (h.hasCrossCov_filtError_predError_succ k hR).symm
  convert HasCrossCov.sub_right (h.memLp_residual k) hf
    (memLp_toEuclideanLin _ (h.memLp_predError (k + 1))) huf
    ((h.hasCrossCov_residual_predError k hR hP).map_right (M.smootherGain k)) using 1
  · exact funext (residual.eq_def M x y k)
  · rw [← M.smootherGain_mul_predCov hP, transpose_mul, hεε.posSemidef.isHermitian.isSymm.eq,
      Matrix.mul_assoc, Matrix.zero_mul, sub_zero]

/-- `u` has mean zero. -/
private theorem integral_residual (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j ≤ k, (M.R j).PosDef) : ∫ ω, residual M x y k ω ∂P = 0 := by
  have hf := h.memLp_filtError k
  have hε := h.memLp_predError (k + 1)
  simp only [residual]
  rw [integral_sub (hf.integrable one_le_two)
      ((memLp_toEuclideanLin _ hε).integrable one_le_two),
    integral_toEuclideanLin _ (hε.integrable one_le_two), (h.filtError_orthogonal k hR).1,
    h.integral_predError (k + 1) fun j hj ↦ hR j (by omega), map_zero, sub_zero]

/-- **The orthogonality principle for the smoothed mean.** In a second-order model on a
probability space, let `k ≤ N`, let the observation-noise covariances up to time `N` be positive
definite, and let the predicted covariances `P(j+1|j)` for `k ≤ j < N` be invertible. Then the
smoothing error `x k - x̂(k|N)` has mean zero, is uncorrelated with every observation `y i` with
`i ≤ N`, and has covariance `P(k|N)`. -/
theorem smoothError_orthogonal (h : M.IsSecondOrderModel P x y w v) {N k : ℕ} (hk : k ≤ N)
    (hR : ∀ j ≤ N, (M.R j).PosDef)
    (hP : ∀ j, k ≤ j → j < N → IsUnit (M.predCov (j + 1))) :
    ∫ ω, (x k ω - M.smoothMean (fun j ↦ y j ω) N k) ∂P = 0 ∧
      (∀ i ≤ N, ∀ (a : EuclideanSpace ℝ ι) (b : EuclideanSpace ℝ κ),
        cov[fun ω ↦ ⟪a, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫, fun ω ↦ ⟪b, y i ω⟫; P] = 0) ∧
      ∀ a b : EuclideanSpace ℝ ι,
        cov[fun ω ↦ ⟪a, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫,
          fun ω ↦ ⟪b, x k ω - M.smoothMean (fun j ↦ y j ω) N k⟫; P] =
          ⟪a, (M.smoothCov N k).toEuclideanLin b⟫ := by
  induction hk using Nat.decreasingInduction with
  | self => simpa using h.filtError_orthogonal N hR
  | of_succ k hk ih =>
    obtain ⟨hs0, hsy, hss⟩ := ih fun j hj ↦ hP j (by omega)
    have hRk : ∀ j ≤ k, (M.R j).PosDef := fun j hj ↦ hR j (by omega)
    have hPk := hP k le_rfl hk
    set J := M.smootherGain k
    set s : Ω → EuclideanSpace ℝ ι := fun ω ↦
      x (k + 1) ω - M.smoothMean (fun j ↦ y j ω) N (k + 1)
    have hu2 := h.memLp_residual k
    have hs2 : MemLp s 2 P := (h.memLp_state (k + 1)).sub (h.memLp_smoothMean N (k + 1))
    have hJs2 := memLp_toEuclideanLin J hs2
    -- The smoothing error at time `k` is `u + J s`, with `s` the smoothing error at time `k + 1`.
    have he : (fun ω ↦ x k ω - M.smoothMean (fun j ↦ y j ω) N k) =
        fun ω ↦ residual M x y k ω + J.toEuclideanLin (s ω) := funext fun ω ↦ by
      simp only [M.smoothMean_of_lt _ hk, residual, s, J, map_sub]
      abel
    -- `u` is uncorrelated with the state at time `k + 1` and with the observations, hence with `s`.
    have hus : HasCrossCov P (residual M x y k) s 0 := by
      obtain ⟨g, hg⟩ := M.exists_affineMap_smoothMean_obsWindow y N (k + 1)
      have hg0 := h.hasCrossCov_affineMap_obsWindow hu2
        (fun i _ ↦ h.hasCrossCov_residual_obs i hRk hPk) g
      simp only [← hg] at hg0
      convert HasCrossCov.sub_right hu2 (h.memLp_state (k + 1))
        (h.memLp_smoothMean N (k + 1))
        (h.hasCrossCov_residual_state k.lt_succ_self hRk hPk) hg0 using 1
      rw [sub_zero]
    have hss' : HasCrossCov P s s (M.smoothCov N (k + 1)) := hasCrossCov_iff.mpr hss
    refine ⟨?_, fun i hi ↦ hasCrossCov_zero_iff.mp ?_, hasCrossCov_iff.mp ?_⟩
    · rw [he, integral_add (hu2.integrable one_le_two) (hJs2.integrable one_le_two),
        integral_toEuclideanLin _ (hs2.integrable one_le_two), h.integral_residual k hRk, hs0,
        map_zero, add_zero]
    · rw [he]
      simpa using HasCrossCov.add_left hu2 hJs2 (h.memLp_obs i)
        (h.hasCrossCov_residual_obs i hRk hPk)
        ((hasCrossCov_zero_iff.mpr (hsy i hi)).map_left J)
    · rw [he]
      have hue := HasCrossCov.add_right hu2 hu2 hJs2 (h.hasCrossCov_residual_self k hRk hPk)
        (hus.map_right J)
      have hse := HasCrossCov.add_right hs2 hu2 hJs2 hus.symm (hss'.map_right J)
      convert HasCrossCov.add_left hu2 hJs2 (hu2.add hJs2) hue (hse.map_left J) using 1
      rw [M.smoothCov_of_lt hk]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, transpose_zero, zero_add,
        Matrix.zero_mul, add_zero, J]
      abel

end IsSecondOrderModel

/-! ### Example

The scalar model `A = C = Q = R = P₀ = 1` with `m₀ = 0` of `Recursion.lean`, over the horizon
`N = 1`: the smoother gain at time `0` is `1/3`, the smoothed covariance `P(0|1)` is `2/5`, and the
smoothed mean `x̂(0|1)` is `(2 y 0 + y 1) / 5`. -/

private theorem scalarModel_smootherGain_zero :
    scalarModel.smootherGain 0 = diagonal fun _ ↦ 1 / 3 := by
  rw [smootherGain_def, scalarModel_predCov_one]
  ext i j
  fin_cases i; fin_cases j
  norm_num [filtCov_def, scalarModel, measurementUpdate_def, kalmanGain_def, innovationCov_def,
    ofNat_apply]

example : scalarModel.smoothCov 1 0 = diagonal fun _ ↦ 2 / 5 := by
  rw [smoothCov_of_lt _ one_pos, zero_add, smoothCov_self, scalarModel_smootherGain_zero,
    filtCov_def, filtCov_def, scalarModel_predCov_one]
  ext i j
  fin_cases i; fin_cases j
  norm_num [scalarModel, measurementUpdate_def, kalmanGain_def, innovationCov_def, ofNat_apply]

example (ys : ℕ → EuclideanSpace ℝ (Fin 1)) :
    scalarModel.smoothMean ys 1 0 = (5 : ℝ)⁻¹ • ((2 : ℝ) • ys 0 + ys 1) := by
  rw [smoothMean_of_lt _ _ one_pos, zero_add, smoothMean_self, scalarModel_smootherGain_zero,
    filtMean_def _ _ 1, gain_def, scalarModel_predCov_one]
  ext i
  fin_cases i
  norm_num [filtMean_def, gain_def, scalarModel, kalmanGain_def, innovationCov_def,
    ofNat_apply, mulVec_diagonal]
  ring

end StateSpaceModel

end TauCeti
