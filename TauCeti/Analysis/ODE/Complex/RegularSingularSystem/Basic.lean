/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.ODE.Complex.RegularSingularSystem.Recursion
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Logarithmic Frobenius solutions of regular singular systems

Let `A` be holomorphic on the disc `|z - z₀| < r`, with values in the endomorphisms of a complex
vector space `E`. The system `(z - z₀) f' = A(z) f` has a regular singular point at `z₀`, with
residue `A(z₀)`. This file constructs solutions of the form

`exp (a ℓ) ∑_{j < k} ℓ ^ j / j! • h j z`, with `ℓ` a logarithm of `z - z₀`,

where `h j` is holomorphic on the whole disc (`TauCeti.logFrobenius`). Such an expression solves the
system exactly when the `h j` satisfy `(z - z₀) (h j)' = A(z) (h j) - a (h j) - h (j + 1)`; this is
the content of `TauCeti.IsLogFrobeniusCoeff`.

For finite-dimensional `E`, every generalized eigenvector `x` of the residue, with eigenvalue `a`,
is the leading coefficient `h 0 z₀` of such a solution. The eigenvalues of the residue may differ by
integers, and the residue need not be diagonalizable.

The logarithm `ℓ` and the point `z` are separate arguments of `TauCeti.logFrobenius`. So the same
functions give solutions in the logarithmic coordinate `z = z₀ + exp v`, where `ℓ = v`, and on the
slit disc, where `ℓ = log (z - z₀)`.

## Main definitions

* `TauCeti.IsLogFrobeniusCoeff`: the holomorphic coefficient system.
* `TauCeti.logFrobenius`: the function `exp (a ℓ) ∑_{j < k} ℓ ^ j / j! • h j z`.

## Main results

* `TauCeti.le_radius_mkPiRingSeries_of_natCast_add_smul_eq`: a formal solution of
  `z f' + a f = A f + b` converges wherever `A` and `b` do.
* `TauCeti.exists_isLogFrobeniusCoeff`: existence, for any generalized eigenvector of the residue.
* `TauCeti.IsLogFrobeniusCoeff.hasDerivAt_logFrobenius`: the differential equation, along any curve
  on which `ℓ` is a logarithm of `z - z₀`.

## Implementation notes

The coefficients are constructed from `TauCeti.exists_logFrobenius_recursion`. Convergence is
proved one log degree at a time, starting from the highest, with `h (j + 1)` as the forcing term in
the equation for `h j`.

## References

* E. A. Coddington and N. Levinson, *Theory of Ordinary Differential Equations*, 1955, Ch. 4,
  §§1–4.
* Adapted from Kim Morrison's unpublished Lean project `fusion-implies-pivotal`, where it was
  proved for a system on the unit disc.
-/

public noncomputable section

open Complex Filter Finset Metric Module Topology
open scoped ENNReal NNReal Nat

namespace TauCeti

/-! ### Convergence of formal solutions -/

section Convergence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Convergence of formal solutions at a regular singular point.** If the power series with
coefficients `A` and `b` have radius of convergence at least `r`, then so does any formal solution
`p` of `z p' + a p = A p + b`. The equation may fail for finitely many coefficients, and no
condition is placed on the exponent `a`. -/
theorem le_radius_mkPiRingSeries_of_natCast_add_smul_eq {A : ℕ → E →L[𝕜] E} {b p : ℕ → E} {a : 𝕜}
    {r : ℝ≥0∞} (hA : r ≤ (mkPiRingSeries 𝕜 A).radius) (hb : r ≤ (mkPiRingSeries 𝕜 b).radius)
    (hp : ∀ᶠ n : ℕ in atTop,
      ((n : 𝕜) + a) • p n = ∑ k ∈ range (n + 1), A (n - k) (p k) + b n) :
    r ≤ (mkPiRingSeries 𝕜 p).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun R hR ↦ ?_
  rcases eq_or_ne R 0 with rfl | hR₀
  · simp
  obtain ⟨ρ, hRρ, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hR
  replace hRρ : (R : ℝ) < ρ := ENNReal.coe_lt_coe.mp hRρ
  have hR_pos : (0 : ℝ) < R := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hR₀)
  have hρ_pos : (0 : ℝ) < ρ := hR_pos.trans hRρ
  obtain ⟨CA, hCA_pos, hCA⟩ :=
    (mkPiRingSeries 𝕜 A).norm_mul_pow_le_of_lt_radius (hρ.trans_le hA)
  obtain ⟨Cb, hCb_pos, hCb⟩ :=
    (mkPiRingSeries 𝕜 b).norm_mul_pow_le_of_lt_radius (hρ.trans_le hb)
  simp only [norm_mkPiRingSeries] at hCA hCb
  let u (n : ℕ) : ℝ := ‖p n‖ * ρ ^ n
  have hu (n : ℕ) : 0 ≤ u n := by positivity
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  have hsum := summable_mul_pow_of_mul_le_sum hu (c := ‖a‖ + CA) (M := CA + Cb)
    (div_pos hR_pos hρ_pos).le ((div_lt_one hρ_pos).mpr hRρ) ?_
  · refine hsum.congr fun n ↦ ?_
    rw [norm_mkPiRingSeries, mul_assoc, ← mul_pow, mul_div_cancel₀ _ hρ_pos.ne']
  filter_upwards [hp] with n hn
  have hlow : (n - ‖a‖) * u n ≤ ‖((n : 𝕜) + a) • p n‖ * ρ ^ n := by
    rw [norm_smul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hu n)
    simpa using norm_sub_le_norm_add (n : 𝕜) a
  have hhigh : ‖((n : 𝕜) + a) • p n‖ * ρ ^ n ≤ CA * ∑ k ∈ range (n + 1), u k + Cb := by
    rw [hn]
    calc _ ≤ (‖∑ k ∈ range (n + 1), A (n - k) (p k)‖ + ‖b n‖) * ρ ^ n := by
          gcongr; exact norm_add_le _ _
      _ = ‖∑ k ∈ range (n + 1), A (n - k) (p k)‖ * ρ ^ n + ‖b n‖ * ρ ^ n := add_mul _ _ _
      _ ≤ ∑ k ∈ range (n + 1), (‖A (n - k)‖ * ρ ^ (n - k)) * u k + Cb :=
          add_le_add (norm_sum_range_clm_apply_mul_pow_le A p hρ_pos.le n) (hCb n)
      _ ≤ ∑ k ∈ range (n + 1), CA * u k + Cb := by
          gcongr with k _
          exact hCA _
      _ = CA * ∑ k ∈ range (n + 1), u k + Cb := by rw [mul_sum]
  have hS : 0 ≤ ∑ k ∈ range n, u k := sum_nonneg fun k _ ↦ hu k
  have := hlow.trans hhigh
  rw [sum_range_succ] at this
  nlinarith

end Convergence

/-! ### Coefficient functions and the solutions they define -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficient functions `h j`, for `j < k`, of a logarithmic Frobenius solution
`exp (a ℓ) ∑_{j < k} ℓ ^ j / j! • h j z` of `(z - z₀) f' = A(z) f` on the disc `|z - z₀| < r`. They
are holomorphic on the disc and satisfy `(z - z₀) (h j)' = A(z) (h j) - a (h j) - h (j + 1)`. -/
structure IsLogFrobeniusCoeff (A : ℂ → E →L[ℂ] E) (z₀ : ℂ) (r : ℝ≥0∞) (a : ℂ) (k : ℕ)
    (h : ℕ → ℂ → E) : Prop where
  /-- Every coefficient function is holomorphic on the disc. -/
  differentiableOn (j : ℕ) : DifferentiableOn ℂ (h j) (eball z₀ r)
  /-- The coefficient functions of log degree at least `k` vanish on the disc. -/
  eq_zero {j : ℕ} (hj : k ≤ j) {z : ℂ} (hz : z ∈ eball z₀ r) : h j z = 0
  /-- The coefficient functions satisfy a triangular regular singular system. -/
  smul_deriv (j : ℕ) {z : ℂ} (hz : z ∈ eball z₀ r) :
    (z - z₀) • deriv (h j) z = A z (h j z) - a • h j z - h (j + 1) z

/-- The logarithmic Frobenius sum `exp (a ℓ) ∑_{j < k} ℓ ^ j / j! • h j z`, as a function of the
logarithm `ℓ` and the point `z`. -/
def logFrobenius (a : ℂ) (k : ℕ) (h : ℕ → ℂ → E) (ℓ z : ℂ) : E :=
  exp (a * ℓ) • ∑ j ∈ range k, (ℓ ^ j / j !) • h j z

/-- Unfolding of `TauCeti.logFrobenius`. -/
theorem logFrobenius_def (a : ℂ) (k : ℕ) (h : ℕ → ℂ → E) (ℓ z : ℂ) :
    logFrobenius a k h ℓ z = exp (a * ℓ) • ∑ j ∈ range k, (ℓ ^ j / j !) • h j z := (rfl)

/-- A logarithmic Frobenius sum of log degree zero vanishes. -/
@[simp]
theorem logFrobenius_zero (a : ℂ) (h : ℕ → ℂ → E) (ℓ z : ℂ) :
    logFrobenius a 0 h ℓ z = 0 := by
  simp [logFrobenius]

/-- A `ℂ`-linear map commutes with `TauCeti.logFrobenius`. -/
theorem map_logFrobenius {F 𝓕 : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FunLike 𝓕 E F] [LinearMapClass 𝓕 ℂ E F] (L : 𝓕) (a : ℂ) (k : ℕ) (h : ℕ → ℂ → E)
    (ℓ z : ℂ) :
    L (logFrobenius a k h ℓ z) = logFrobenius a k (fun j z ↦ L (h j z)) ℓ z := by
  simp [logFrobenius]

/-- Scalar multiplication passes inside the coefficients of `TauCeti.logFrobenius`. -/
theorem smul_logFrobenius (c a : ℂ) (k : ℕ) (h : ℕ → ℂ → E) (ℓ z : ℂ) :
    c • logFrobenius a k h ℓ z = logFrobenius a k (fun j z ↦ c • h j z) ℓ z :=
  map_logFrobenius (LinearMap.lsmul ℂ E c) a k h ℓ z

namespace IsLogFrobeniusCoeff

variable {A : ℂ → E →L[ℂ] E} {z₀ a : ℂ} {r : ℝ≥0∞} {k : ℕ} {h : ℕ → ℂ → E}

/-- Scaling the coefficient functions by a constant preserves `IsLogFrobeniusCoeff`. -/
theorem const_smul (H : IsLogFrobeniusCoeff A z₀ r a k h) (c : ℂ) :
    IsLogFrobeniusCoeff A z₀ r a k (fun j z ↦ c • h j z) where
  differentiableOn j := (H.differentiableOn j).const_smul c
  eq_zero hj _ hz := by rw [H.eq_zero hj hz, smul_zero]
  smul_deriv j _ hz := by
    have hd := ((H.differentiableOn j).differentiableAt (isOpen_eball.mem_nhds hz)).hasDerivAt
    have hdc : deriv (fun z ↦ c • h j z) _ = c • deriv (h j) _ := (hd.const_smul c).deriv
    rw [hdc, ← smul_comm c, H.smul_deriv j hz]
    simp only [map_smul, smul_sub, smul_comm a c]

/-- The derivatives of the partial sums over log degree telescope. -/
private theorem hasDerivAt_sum (H : IsLogFrobeniusCoeff A z₀ r a k h) {ℓ z : ℂ → ℂ} {t ℓ' : ℂ}
    (hℓ : HasDerivAt ℓ ℓ' t) (hz : HasDerivAt z ((z t - z₀) * ℓ') t) (ht : z t ∈ eball z₀ r)
    (m : ℕ) :
    HasDerivAt (fun s ↦ ∑ j ∈ range (m + 1), (ℓ s ^ j / j !) • h j (z s))
      (ℓ' • (A (z t) (∑ j ∈ range (m + 1), (ℓ t ^ j / j !) • h j (z t)) -
        a • ∑ j ∈ range (m + 1), (ℓ t ^ j / j !) • h j (z t) -
        (ℓ t ^ m / m !) • h (m + 1) (z t))) t := by
  have hh (j : ℕ) : HasDerivAt (fun s ↦ h j (z s))
      (ℓ' • (A (z t) (h j (z t)) - a • h j (z t) - h (j + 1) (z t))) t := by
    have hd := ((H.differentiableOn j).differentiableAt (isOpen_eball.mem_nhds ht)).hasDerivAt
    refine (hd.scomp t hz).congr_deriv ?_
    rw [← H.smul_deriv j ht, smul_smul, mul_comm]
  induction m with
  | zero => simpa using hh 0
  | succ m ih =>
    simp only [sum_range_succ _ (m + 1)]
    refine (ih.add (((hasDerivAt_pow_succ_div_factorial m (ℓ t)).comp t hℓ).smul
      (hh (m + 1)))).congr_deriv ?_
    simp only [Function.comp_apply, map_add, map_smul, smul_sub, smul_add, smul_smul]
    module

/-- **Logarithmic Frobenius sums solve the system.** Let `ℓ` and `z` depend holomorphically on a
parameter, with `z' = (z - z₀) ℓ'`, as when `ℓ` is a logarithm of `z - z₀`. Then the sum with
coefficients `h` satisfies `f' = ℓ' A(z) f`. -/
theorem hasDerivAt_logFrobenius (H : IsLogFrobeniusCoeff A z₀ r a k h) {ℓ z : ℂ → ℂ} {t ℓ' : ℂ}
    (hℓ : HasDerivAt ℓ ℓ' t) (hz : HasDerivAt z ((z t - z₀) * ℓ') t) (ht : z t ∈ eball z₀ r) :
    HasDerivAt (fun s ↦ logFrobenius a k h (ℓ s) (z s))
      (ℓ' • A (z t) (logFrobenius a k h (ℓ t) (z t))) t := by
  rcases k with _ | m
  · simpa using hasDerivAt_const t (0 : E)
  · simp only [logFrobenius]
    have hsum := H.hasDerivAt_sum hℓ hz ht m
    rw [H.eq_zero le_rfl ht, smul_zero, sub_zero] at hsum
    refine ((hℓ.const_mul a).cexp.smul hsum).congr_deriv ?_
    simp only [map_smul, smul_sub, smul_smul]
    module

/-- In the logarithmic coordinate `z = z₀ + exp v`, a logarithmic Frobenius sum solves
`F'(v) = A(z₀ + exp v) F(v)`. -/
theorem hasDerivAt_logFrobenius_add_exp (H : IsLogFrobeniusCoeff A z₀ r a k h) {v : ℂ}
    (hv : exp v ∈ eball 0 r) :
    HasDerivAt (fun v ↦ logFrobenius a k h v (z₀ + exp v))
      (A (z₀ + exp v) (logFrobenius a k h v (z₀ + exp v))) v := by
  simpa using H.hasDerivAt_logFrobenius (hasDerivAt_id' v)
    (by simpa using (Complex.hasDerivAt_exp v).const_add z₀)
    (by simpa [eDist_eq_eNorm_sub] using hv)

end IsLogFrobeniusCoeff

/-! ### Existence -/

/-- The coefficient recursion gives the differential equation for the sum of the series. -/
private theorem smul_deriv_eq_of_recursion [CompleteSpace E] {A : ℂ → E →L[ℂ] E} {f g : ℂ → E}
    {As : ℕ → E →L[ℂ] E} {p q : ℕ → E} {z₀ a z : ℂ} {r : ℝ≥0∞}
    (hA : HasFPowerSeriesOnBall A (mkPiRingSeries ℂ As) z₀ r)
    (hf : HasFPowerSeriesOnBall f (mkPiRingSeries ℂ p) z₀ r)
    (hg : HasFPowerSeriesOnBall g (mkPiRingSeries ℂ q) z₀ r)
    (hp : ∀ n : ℕ, (n : ℂ) • p n = ∑ i ∈ range (n + 1), As (n - i) (p i) - a • p n - q n)
    (hz : z ∈ eball z₀ r) :
    (z - z₀) • deriv f z = A z (f z) - a • f z - g z := by
  have hd := hf.deriv.hasSum_sub hz
  have hr := (((hA.clm_apply hf).hasSum_sub hz).sub ((hf.hasSum_sub hz).const_smul a)).sub
    (hg.hasSum_sub hz)
  simp only [mkPiRingSeries_apply, coeff_mkPiRingSeries] at hd hr
  refine ((hasSum_nat_add_iff' (f := fun n : ℕ ↦ (z - z₀) ^ n • (n : ℂ) • p n) 1).mp ?_).unique
    (hr.congr_fun fun n ↦ ?_)
  · simpa [pow_succ', mul_smul] using hd.const_smul (z - z₀)
  · rw [hp, smul_sub, smul_sub, smul_comm a]

/-- **Existence of logarithmic Frobenius solutions.** Let `A` be holomorphic on the disc
`|z - z₀| < r`, with values in the endomorphisms of a finite-dimensional space, and let `x` be a
generalized eigenvector of the residue `A z₀` for `a`. Then `(z - z₀) f' = A(z) f` has a logarithmic
Frobenius solution with exponent `a` and leading coefficient `h 0 z₀ = x`, whose finitely many
coefficient functions are holomorphic on the whole disc. The eigenvalues of `A z₀` may differ by
integers, and `A z₀` need not be diagonalizable. -/
theorem exists_isLogFrobeniusCoeff [FiniteDimensional ℂ E] {A : ℂ → E →L[ℂ] E} {z₀ : ℂ} {r : ℝ≥0∞}
    (hA : DifferentiableOn ℂ A (eball z₀ r)) {a : ℂ} {x : E}
    (hx : x ∈ End.maxGenEigenspace (A z₀ : End ℂ E) a) :
    ∃ (k : ℕ) (h : ℕ → ℂ → E), IsLogFrobeniusCoeff A z₀ r a k h ∧ h 0 z₀ = x := by
  have := FiniteDimensional.completeSpace ℂ E
  rcases eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun _ _ ↦ x, ⟨by simp, by simp, by simp⟩, rfl⟩
  let As (n : ℕ) : E →L[ℂ] E := (n ! : ℂ)⁻¹ • iteratedDeriv n A z₀
  have hAs : HasFPowerSeriesOnBall A (mkPiRingSeries ℂ As) z₀ r :=
    hA.hasFPowerSeriesOnBall_eball hr
  have hAs₀ : As 0 = A z₀ := by simp [As]
  obtain ⟨k, p, hp₀, hpk, hp⟩ :=
    exists_logFrobenius_recursion (fun n ↦ (As n : End ℂ E)) (hAs₀ ▸ hx)
  -- Convergence, by descending induction on the log degree.
  have hrad (m j : ℕ) (hj : k ≤ j + m) : r ≤ (mkPiRingSeries ℂ (p · j)).radius := by
    induction m generalizing j with
    | zero => simp [show (p · j) = 0 from funext fun n ↦ hpk n j hj]
    | succ m ih =>
      have hneg : r ≤ (mkPiRingSeries ℂ (-(p · (j + 1)))).radius := by
        rw [mkPiRingSeries_neg, FormalMultilinearSeries.radius_neg]
        exact ih (j + 1) (by omega)
      refine le_radius_mkPiRingSeries_of_natCast_add_smul_eq (a := a) hAs.r_le hneg
        (Eventually.of_forall fun n ↦ ?_)
      rw [add_smul, hp n j]
      simp only [Pi.neg_apply, ContinuousLinearMap.coe_coe]
      abel
  let h (j : ℕ) (z : ℂ) : E := (mkPiRingSeries ℂ (p · j)).sum (z - z₀)
  have hps (j : ℕ) : HasFPowerSeriesOnBall (h j) (mkPiRingSeries ℂ (p · j)) z₀ r := by
    have hj := hrad k j (Nat.le_add_left k j)
    simpa [h] using ((mkPiRingSeries ℂ (p · j)).hasFPowerSeriesOnBall (hr.trans_le hj)
      |>.mono hr hj).comp_sub z₀
  refine ⟨k, h, ⟨fun j ↦ (hps j).differentiableOn, fun {j} hj z _ ↦ ?_, fun j z hz ↦
    smul_deriv_eq_of_recursion hAs (hps j) (hps (j + 1)) (hp · j) hz⟩, ?_⟩
  · simp [h, FormalMultilinearSeries.sum, hpk _ j hj]
  · exact ((hps 0).coeff_zero 1).symm.trans (by simp [hp₀])

end TauCeti
