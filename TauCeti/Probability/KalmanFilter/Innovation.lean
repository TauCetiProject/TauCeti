/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.KalmanFilter.AffineEstimator
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The innovations of the Kalman filter

The innovation of a linear state-space model at time `k` is the observation `y k` minus its
prediction `C(k) x̂(k|k-1)` from the earlier observations through the Kalman filter. The
innovations carry the same information as the observations: the innovations up to time `k` are
an affine function of the observations up to time `k`, and conversely each observation `y k` is
the innovation at time `k` plus an affine function of the earlier innovations. These statements
are pure algebra about the recursion of the filter.

In the second-order model (`TauCeti.StateSpaceModel.IsSecondOrderModel`) with positive definite
observation-noise covariances, the innovations have mean zero, are pairwise uncorrelated, and the
innovation at time `k` has covariance `C(k) P(k|k-1) C(k)ᵀ + R(k)`, the innovation covariance of
the predicted covariance. The reason is that the innovation is `C(k) ε + v k`, where `ε` is the
prediction error, which is uncorrelated with the earlier observations by the orthogonality
principle; the earlier innovations are affine functions of these observations.

In the linear Gaussian model (`TauCeti.StateSpaceModel.IsLinearGaussianModel`) the innovations up
to any time are jointly Gaussian, as an affine function of the observations. Being uncorrelated,
they are then mutually independent, and the innovation at time `k` has the centred Gaussian law
with the innovation covariance. So the filter turns the correlated observations into a sequence of
independent Gaussian vectors with known covariances.

## Main definitions

* `TauCeti.StateSpaceModel.innovation M y k`: the innovation `y k - C(k) x̂(k|k-1)` at time `k`.

## Main results

* `TauCeti.StateSpaceModel.exists_affineMap_innovation` and
  `TauCeti.StateSpaceModel.exists_affineMap_obsWindow_innovation`: the innovations up to time `n`
  are affine functions of the observations up to time `n`.
* `TauCeti.StateSpaceModel.exists_affineMap_obs` and
  `TauCeti.StateSpaceModel.exists_affineMap_obsWindow`: the observation at time `k` is the
  innovation at time `k` plus an affine function of the earlier innovations, and the observations
  up to time `n` are an affine function of the innovations up to time `n`.
* `TauCeti.StateSpaceModel.IsSecondOrderModel.integral_innovation`,
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_innovation_self` and
  `TauCeti.StateSpaceModel.IsSecondOrderModel.hasCrossCov_innovation_innovation`: in the
  second-order model the innovations are centred, have the innovation covariances and are
  pairwise uncorrelated.
* `TauCeti.StateSpaceModel.IsLinearGaussianModel.iIndepFun_innovation` and
  `TauCeti.StateSpaceModel.IsLinearGaussianModel.hasLaw_innovation`: in the linear Gaussian model
  the innovations are mutually independent, and the innovation at time `k` has law
  `N(0, C(k) P(k|k-1) C(k)ᵀ + R(k))`.

## References

* Brian D. O. Anderson and John B. Moore, *Optimal Filtering*, Prentice-Hall, 1979: §5.3,
  Theorem 3.1, for the innovations of a Gaussian sequence (their independence, and the equivalence
  of the innovations and the observations), and §5.4, p. 107, for the innovation covariance.
* Simo Särkkä, *Bayesian Filtering and Smoothing*, Cambridge University Press, 2013,
  Theorem 4.2, equation (4.19), for the Gaussian law of the innovation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

namespace StateSpaceModel

variable {Ω : Type*} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (M : StateSpaceModel ι κ)

/-- The **innovation** `y k - C(k) x̂(k|k-1)` of the random observation sequence `y` at time `k`:
the observation minus its prediction from the observations before time `k` by the Kalman
filter of `M`. -/
def innovation (y : ℕ → Ω → EuclideanSpace ℝ κ) (k : ℕ) (ω : Ω) : EuclideanSpace ℝ κ :=
  y k ω - (M.C k).toEuclideanLin (M.predMean (fun j ↦ y j ω) k)

variable (y : ℕ → Ω → EuclideanSpace ℝ κ)

theorem innovation_def (k : ℕ) (ω : Ω) :
    M.innovation y k ω = y k ω - (M.C k).toEuclideanLin (M.predMean (fun j ↦ y j ω) k) :=
  (rfl)

/-! ### The innovations and the observations determine each other -/

/-- The innovation at time `j` is an affine function of the observations up to any time
`n ≥ j`. -/
theorem exists_affineMap_innovation {j n : ℕ} (hjn : j ≤ n) :
    ∃ g : (Fin (n + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ κ,
      ∀ ω, M.innovation y j ω = g (obsWindow y n ω) := by
  obtain ⟨p, hp⟩ := M.exists_affineMap_predMean j
  -- The prediction reads the first `j` coordinates of the window, the observation its `j`-th.
  let q := p.comp (LinearMap.funLeft ℝ (EuclideanSpace ℝ κ)
    (Fin.castLE (by omega : j ≤ n + 1))).toAffineMap
  refine ⟨(LinearMap.proj (⟨j, by omega⟩ : Fin (n + 1))).toAffineMap -
    (M.C j).toEuclideanLin.toAffineMap.comp q, fun ω ↦ ?_⟩
  have hq : q (obsWindow y n ω) = p fun i : Fin j ↦ y i ω :=
    congrArg p (funext fun i ↦ by simp [LinearMap.funLeft_apply])
  simp [innovation_def, hq, hp]

/-- The innovations up to time `n` are an affine function of the observations up to time `n`. -/
theorem exists_affineMap_obsWindow_innovation (n : ℕ) :
    ∃ G : (Fin (n + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] (Fin (n + 1) → EuclideanSpace ℝ κ),
      ∀ ω, obsWindow (M.innovation y) n ω = G (obsWindow y n ω) := by
  choose g hg using fun j : Fin (n + 1) ↦
    M.exists_affineMap_innovation y (Nat.lt_succ_iff.mp j.isLt)
  exact ⟨AffineMap.pi g, fun ω ↦ funext fun j ↦ by simp [AffineMap.pi_apply, hg]⟩

/-- The observations before time `k` are an affine function of the innovations before time `k`. -/
private theorem exists_affineMap_obs_lt (k : ℕ) :
    ∃ G : (Fin k → EuclideanSpace ℝ κ) →ᵃ[ℝ] (Fin k → EuclideanSpace ℝ κ),
      ∀ ω (j : Fin k), y j ω = G (fun i : Fin k ↦ M.innovation y i ω) j := by
  induction k with
  | zero => exact ⟨AffineMap.id ℝ _, fun ω j ↦ j.elim0⟩
  | succ k ih =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨p, hp⟩ := M.exists_affineMap_predMean k
    -- The earlier observations are `G` of the earlier innovations; the new observation is the
    -- new innovation plus `C(k)` applied to the prediction from the earlier observations.
    let r := (LinearMap.funLeft ℝ (EuclideanSpace ℝ κ) (Fin.castSucc (n := k))).toAffineMap
    have hr (ω : Ω) : r (fun i : Fin (k + 1) ↦ M.innovation y i ω) =
        fun i : Fin k ↦ M.innovation y i ω := funext fun i ↦ by simp [r, LinearMap.funLeft_apply]
    refine ⟨AffineMap.pi (Fin.lastCases
      ((LinearMap.proj (Fin.last k)).toAffineMap +
        (M.C k).toEuclideanLin.toAffineMap.comp (p.comp (G.comp r)))
      fun i ↦ (LinearMap.proj i).toAffineMap.comp (G.comp r)), fun ω j ↦ ?_⟩
    induction j using Fin.lastCases with
    | last =>
      have hobs : (fun i : Fin k ↦ y i ω) = G fun i : Fin k ↦ M.innovation y i ω :=
        funext (hG ω)
      rw [AffineMap.pi_apply, Fin.lastCases_last, FunLike.coe_add, Pi.add_apply,
        AffineMap.comp_apply, AffineMap.comp_apply, AffineMap.comp_apply, hr, ← hobs,
        ← hp (fun i ↦ y i ω)]
      simp [innovation_def]
    | cast i =>
      simp [AffineMap.pi_apply, hr, ← hG ω i]

/-- The observation at time `k` is the innovation at time `k` plus an affine function of the
innovations before time `k`. -/
theorem exists_affineMap_obs (k : ℕ) :
    ∃ g : (Fin k → EuclideanSpace ℝ κ) →ᵃ[ℝ] EuclideanSpace ℝ κ,
      ∀ ω, y k ω = M.innovation y k ω + g fun j : Fin k ↦ M.innovation y j ω := by
  obtain ⟨G, hG⟩ := M.exists_affineMap_obs_lt y k
  obtain ⟨p, hp⟩ := M.exists_affineMap_predMean k
  refine ⟨(M.C k).toEuclideanLin.toAffineMap.comp (p.comp G), fun ω ↦ ?_⟩
  have hobs : (fun j : Fin k ↦ y j ω) = G fun j : Fin k ↦ M.innovation y j ω := funext (hG ω)
  rw [AffineMap.comp_apply, AffineMap.comp_apply, ← hobs, ← hp (fun j ↦ y j ω), innovation_def,
    LinearMap.coe_toAffineMap, sub_add_cancel]

/-- The observations up to time `n` are an affine function of the innovations up to time `n`. -/
theorem exists_affineMap_obsWindow (n : ℕ) :
    ∃ G : (Fin (n + 1) → EuclideanSpace ℝ κ) →ᵃ[ℝ] (Fin (n + 1) → EuclideanSpace ℝ κ),
      ∀ ω, obsWindow y n ω = G (obsWindow (M.innovation y) n ω) := by
  obtain ⟨G, hG⟩ := M.exists_affineMap_obs_lt y (n + 1)
  refine ⟨G, fun ω ↦ ?_⟩
  have hw : obsWindow (M.innovation y) n ω = fun j : Fin (n + 1) ↦ M.innovation y j ω :=
    funext fun j ↦ obsWindow_apply _ n ω j
  exact funext fun j ↦ by simpa [hw] using hG ω j

/-! ### The innovations of a second-order model -/

namespace IsSecondOrderModel

variable [MeasurableSpace Ω] {P : Measure Ω} {M} {x w : ℕ → Ω → EuclideanSpace ℝ ι}
  {y v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- In a second-order model the innovation at time `k` is `C(k)` applied to the prediction error
`x k - x̂(k|k-1)`, plus the observation noise `v k`. -/
private theorem innovation_eq (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    M.innovation y k = fun ω ↦
      (M.C k).toEuclideanLin (x k ω - M.predMean (fun j ↦ y j ω) k) + v k ω := by
  funext ω
  rw [innovation_def, h.obs k ω, map_sub]
  abel

/-- The innovations of a second-order model on a finite measure space are square integrable. -/
theorem memLp_innovation [IsFiniteMeasure P] (h : M.IsSecondOrderModel P x y w v) (k : ℕ) :
    MemLp (M.innovation y k) 2 P := by
  rw [h.innovation_eq k]
  exact (memLp_toEuclideanLin _ ((h.memLp_state k).sub (h.memLp_predMean k))).add (h.memLp_v k)

variable [IsProbabilityMeasure P]

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the innovation at time `k` has mean zero. -/
theorem integral_innovation (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j < k, (M.R j).PosDef) : ∫ ω, M.innovation y k ω ∂P = 0 := by
  have hε : MemLp (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) 2 P :=
    (h.memLp_state k).sub (h.memLp_predMean k)
  simp_rw [h.innovation_eq k]
  rw [integral_add ((memLp_toEuclideanLin (M.C k) hε).integrable one_le_two)
    ((h.memLp_v k).integrable one_le_two), integral_toEuclideanLin _ (hε.integrable one_le_two),
    h.integral_predError k hR, h.integral_v k, map_zero, add_zero]

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the innovation at time `k` is uncorrelated with the observations
before time `k`. -/
theorem hasCrossCov_innovation_obs (h : M.IsSecondOrderModel P x y w v) {i k : ℕ} (hik : i < k)
    (hR : ∀ j < k, (M.R j).PosDef) : HasCrossCov P (M.innovation y k) (y i) 0 := by
  rw [h.innovation_eq k]
  simpa using HasCrossCov.map_add_left (M.C k) ((h.memLp_state k).sub (h.memLp_predMean k))
    (h.memLp_v k) (h.memLp_obs i) (h.hasCrossCov_predError_obs hik hR)
    (h.hasCrossCov_obs_v hik).symm

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, the innovation at time `k` has covariance the innovation
covariance `C(k) P(k|k-1) C(k)ᵀ + R(k)` of the predicted covariance. -/
theorem hasCrossCov_innovation_self (h : M.IsSecondOrderModel P x y w v) (k : ℕ)
    (hR : ∀ j < k, (M.R j).PosDef) :
    HasCrossCov P (M.innovation y k) (M.innovation y k)
      (innovationCov (M.C k) (M.R k) (M.predCov k)) := by
  have hε : MemLp (fun ω ↦ x k ω - M.predMean (fun j ↦ y j ω) k) 2 P :=
    (h.memLp_state k).sub (h.memLp_predMean k)
  have hv := h.memLp_v k
  have hCε := memLp_toEuclideanLin (M.C k) hε
  have hεε := h.hasCrossCov_predError_self k hR
  have hεv := h.hasCrossCov_predError_v le_rfl hR
  have hvR : HasCrossCov P (v k) (v k) (M.R k) := hasCrossCov_iff.mpr (h.cov_v k)
  rw [h.innovation_eq k]
  convert HasCrossCov.map_add_left (M.C k) hε hv (hCε.add hv)
    (HasCrossCov.add_right hε hCε hv (hεε.map_right (M.C k)) hεv)
    (HasCrossCov.add_right hv hCε hv (hεv.symm.map_right (M.C k)) hvR) using 1
  simp [innovationCov_def, Matrix.mul_assoc]

/-- In a second-order model on a probability space whose observation-noise covariances before
time `k` are positive definite, every innovation before time `k` is uncorrelated with the
innovation at time `k`. -/
private theorem hasCrossCov_innovation_innovation_of_lt (h : M.IsSecondOrderModel P x y w v)
    {j k : ℕ} (hjk : j < k) (hR : ∀ i < k, (M.R i).PosDef) :
    HasCrossCov P (M.innovation y k) (M.innovation y j) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  -- The earlier innovation is an affine function of the observations up to time `n`.
  obtain ⟨g, hg⟩ := M.exists_affineMap_innovation y (Nat.lt_succ_iff.mp hjk)
  rw [show M.innovation y j = fun ω ↦ g (obsWindow y n ω) from funext hg]
  exact hasCrossCov_affineMap_pi_zero (Y := obsWindow y n) (h.memLp_innovation (n + 1))
    (fun i ↦ by simpa using h.memLp_obs i)
    (fun i ↦ by simpa using h.hasCrossCov_innovation_obs i.isLt hR) g

/-- In a second-order model on a probability space whose observation-noise covariances before
time `max j k` are positive definite, the innovations at distinct times `j` and `k` are
uncorrelated. -/
theorem hasCrossCov_innovation_innovation (h : M.IsSecondOrderModel P x y w v) {j k : ℕ}
    (hjk : j ≠ k) (hR : ∀ i < max j k, (M.R i).PosDef) :
    HasCrossCov P (M.innovation y j) (M.innovation y k) 0 := by
  rcases hjk.lt_or_gt with hjk | hkj
  · simpa using (h.hasCrossCov_innovation_innovation_of_lt hjk
      fun i hi ↦ hR i (by omega)).symm
  · exact h.hasCrossCov_innovation_innovation_of_lt hkj fun i hi ↦ hR i (by omega)

end IsSecondOrderModel

/-! ### The innovations of the linear Gaussian model -/

namespace IsLinearGaussianModel

variable [MeasurableSpace Ω] {P : Measure Ω} {M} {x w : ℕ → Ω → EuclideanSpace ℝ ι}
  {y v : ℕ → Ω → EuclideanSpace ℝ κ}

/-- In a linear Gaussian model the innovations up to time `n` are jointly Gaussian. -/
theorem hasGaussianLaw_obsWindow_innovation (h : M.IsLinearGaussianModel P x y w v) (n : ℕ) :
    HasGaussianLaw (obsWindow (M.innovation y) n) P := by
  obtain ⟨G, hG⟩ := M.exists_affineMap_obsWindow_innovation y n
  have hW := (h.hasGaussianLaw_states_obsWindow n).snd
  -- The innovations are the linear part of `G` applied to the observations, translated by `G 0`.
  have hL := hW.map_fun (LinearMap.toContinuousLinearMap G.linear)
  have := hL.isGaussian_map
  have hrepr : obsWindow (M.innovation y) n =
      (fun z ↦ z + G 0) ∘ fun ω ↦ LinearMap.toContinuousLinearMap G.linear (obsWindow y n ω) := by
    funext ω
    rw [hG, Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
    exact congrFun G.decomp _
  rw [hrepr]
  have : IsGaussian (P.map ((fun z ↦ z + G 0) ∘
      fun ω ↦ LinearMap.toContinuousLinearMap G.linear (obsWindow y n ω))) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hL.aemeasurable]
    infer_instance
  exact IsGaussian.hasGaussianLaw
    ((by fun_prop : Measurable fun z ↦ z + G 0).comp_aemeasurable hL.aemeasurable)

/-- **The innovations are independent.** In a linear Gaussian model whose observation-noise
covariances are positive definite, the innovations are mutually independent. -/
theorem iIndepFun_innovation (h : M.IsLinearGaussianModel P x y w v)
    (hR : ∀ k, (M.R k).PosDef) : iIndepFun (M.innovation y) P := by
  have := h.isProbabilityMeasure
  have h2 := h.isSecondOrderModel fun k ↦ (hR k).posSemidef
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  -- The innovations at the times in `s` are read off the innovations up to a common time `n`.
  let n := s.sup id
  have hn (i : s) : (i : ℕ) < n + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  have hX : HasGaussianLaw (fun ω (i : s) ↦ M.innovation y i ω) P := by
    convert (h.hasGaussianLaw_obsWindow_innovation n).map_fun
      (LinearMap.toContinuousLinearMap (LinearMap.pi fun i : s ↦
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ κ) ⟨i, hn i⟩))
      using 1
    funext ω i
    simp
  exact hX.iIndepFun_of_covariance_inner fun i j hij a b ↦ hasCrossCov_zero_iff.mp
    (h2.hasCrossCov_innovation_innovation (Subtype.coe_injective.ne hij) fun k _ ↦ hR k) a b

/-- **The law of the innovation.** In a linear Gaussian model whose observation-noise covariances
are positive definite, the innovation at time `k` has the centred Gaussian law with the innovation
covariance `C(k) P(k|k-1) C(k)ᵀ + R(k)`. -/
theorem hasLaw_innovation (h : M.IsLinearGaussianModel P x y w v) (hR : ∀ k, (M.R k).PosDef)
    (k : ℕ) :
    HasLaw (M.innovation y k)
      (multivariateGaussian 0 (innovationCov (M.C k) (M.R k) (M.predCov k))) P := by
  have := h.isProbabilityMeasure
  have h2 := h.isSecondOrderModel fun k ↦ (hR k).posSemidef
  have hG : HasGaussianLaw (M.innovation y k) P := by
    simpa using (h.hasGaussianLaw_obsWindow_innovation k).eval (Fin.last k)
  have := hG.isGaussian_map
  refine ⟨hG.aemeasurable, ?_⟩
  rw [Probability.eq_multivariateGaussian_covMatrix (P.map (M.innovation y k)),
    ← (HasLaw.mk hG.aemeasurable rfl).integral_eq, h2.integral_innovation k fun j _ ↦ hR j,
    ← (h2.hasCrossCov_innovation_self k fun j _ ↦ hR j).eq_covMatrix_map (h2.memLp_innovation k)]

end IsLinearGaussianModel

end StateSpaceModel

end TauCeti
