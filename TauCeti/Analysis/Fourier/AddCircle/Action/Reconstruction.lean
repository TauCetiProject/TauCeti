/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle.Action.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.PSeries.Tail

/-!
# Uniform Fourier reconstruction for circle actions

A twice continuously differentiable orbit has an absolutely convergent Fourier
series. For a compact circle space we obtain a single summable majorant for all
orbits when the second time derivative at zero varies continuously with the point.
Translation then controls this derivative at every time.

For period `T > 0`, the multiplier of the `j`-th time derivative is `(2πik/T)^j`
(`TauCeti.fourierCoeffOn_iteratedDeriv`), which reduces to `(ik)^j` at period `2π`.
The second derivative controls the uniform norm of every nonzero mode. The two-sided
estimate `TauCeti.tsum_compl_Icc_abs_int_rpow_neg_le` gives an explicit bound
on the sum of the omitted norms.
-/

public section

noncomputable section

open scoped Real

namespace TauCeti

variable {Y : Type*} {T : ℝ}

/-- The `j`-th time derivative of a function along a circle orbit, evaluated at zero. -/
def circleOrbitDeriv (T : ℝ) [VAdd (AddCircle T) Y] (j : ℕ) (u : Y → ℂ) (y : Y) : ℂ :=
  iteratedDeriv j (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)) 0

theorem circleOrbitDeriv_apply [VAdd (AddCircle T) Y] (j : ℕ) (u : Y → ℂ) (y : Y) :
    circleOrbitDeriv T j u y = iteratedDeriv j (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)) 0 :=
  (rfl)

@[simp]
theorem circleOrbitDeriv_zero [AddAction (AddCircle T) Y] (u : Y → ℂ) :
    circleOrbitDeriv T 0 u = u := by
  funext y
  simp [circleOrbitDeriv_apply]

/-- Time translation moves the base point of every iterated derivative. -/
theorem circleOrbitDeriv_vadd [AddAction (AddCircle T) Y] (j : ℕ) (u : Y → ℂ)
    (y : Y) (t : ℝ) :
    circleOrbitDeriv T j u ((t : AddCircle T) +ᵥ y) =
      iteratedDeriv j (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)) t := by
  rw [circleOrbitDeriv_apply]
  simpa only [AddCircle.coe_add, add_vadd, zero_add] using
    congrFun (iteratedDeriv_comp_add_const j (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)) t) 0

variable [hT : Fact (0 < T)]

/-- The Fourier series converges uniformly in time along any orbit with a C² lift.
Continuity on the circle follows from continuity of the lift. -/
theorem _root_.ContDiff.hasSum_orbitFourierCoeff_smul_fourier
    [VAdd (AddCircle T) Y] {u : Y → ℂ} {y : Y}
    (hy : ContDiff ℝ 2 (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y))) :
    HasSum (fun k : ℤ ↦ orbitFourierCoeff T k u y • AddCircle.fourier (T := T) k)
      (⟨fun t ↦ u (t +ᵥ y),
        (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hy.continuous⟩ :
          C(AddCircle T, ℂ)) := by
  simp only [orbitFourierCoeff_apply]
  exact AddCircle.hasSum_fourier_series_of_summable
    (summable_fourierCoeff_of_contDiff (f := fun t : AddCircle T ↦ u (t +ᵥ y)) hy)

/-- Inversion at time zero on a single orbit. -/
theorem _root_.ContDiff.hasSum_orbitFourierCoeff [AddAction (AddCircle T) Y]
    {u : Y → ℂ} {y : Y}
    (hy : ContDiff ℝ 2 (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y))) :
    HasSum (fun k : ℤ ↦ orbitFourierCoeff T k u y) (u y) := by
  simpa using (ContinuousMap.evalCLM ℂ (0 : AddCircle T)).hasSum
    hy.hasSum_orbitFourierCoeff_smul_fourier

variable [TopologicalSpace Y] [AddAction (AddCircle T) Y] [ContinuousVAdd (AddCircle T) Y]
  {u : C(Y, ℂ)}

/-- The projected values based at `y` reconstruct the full orbit uniformly in the time
variable whenever this one orbit has a twice continuously differentiable lift. -/
theorem _root_.ContDiff.hasSum_orbitFourierProj_smul_fourier {y : Y}
    (hy : ContDiff ℝ 2 (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y))) :
    HasSum (fun k : ℤ ↦ orbitFourierProj T k u y • AddCircle.fourier (T := T) k)
      (⟨fun t ↦ u (t +ᵥ y), by fun_prop⟩ : C(AddCircle T, ℂ)) := by
  simpa only [coe_orbitFourierProj] using
    hy.hasSum_orbitFourierCoeff_smul_fourier (u := ⇑u)

/-- Inversion at time zero on a single orbit. -/
theorem _root_.ContDiff.hasSum_orbitFourierProj_apply {y : Y}
    (hy : ContDiff ℝ 2 (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y))) :
    HasSum (fun k : ℤ ↦ orbitFourierProj T k u y) (u y) := by
  simpa only [coe_orbitFourierProj] using hy.hasSum_orbitFourierCoeff (u := ⇑u)

/-- Whenever the series of projections converges uniformly on compact sets, it sums to the
original function. No differentiability is required for this identification. -/
theorem _root_.Summable.hasSum_orbitFourierProj
    (h : Summable (fun k ↦ orbitFourierProj T k u)) :
    HasSum (fun k ↦ orbitFourierProj T k u) u := by
  have he := eq_of_forall_orbitFourierProj_eq
    (u := ∑' k, orbitFourierProj T k u) (v := u)
    (T := T) (h.hasSum.orbitFourierProj_eq fun k ↦ isCircleMode_orbitFourierProj k u)
  simpa only [he] using h.hasSum

/-- Projection of the `j`-th time derivative multiplies mode `k` by `(2πik/T)^j`.
The formula includes the vanishing mean of every positive-order derivative. -/
theorem orbitFourierProj_circleOrbitDeriv {j : ℕ}
    (hu : ∀ y, ContDiff ℝ j (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)))
    (hj : Continuous (circleOrbitDeriv T j u)) (k : ℤ) :
    orbitFourierProj T k ⟨_, hj⟩ =
      (2 * π * Complex.I * k / T) ^ j • orbitFourierProj T k u := by
  ext y
  simp only [orbitFourierProj_apply, smul_apply, smul_eq_mul,
    fourierCoeff_eq_fourierCoeffOn 0, ContinuousMap.coe_mk, circleOrbitDeriv_vadd]
  exact fourierCoeffOn_iteratedDeriv (hu y) (fun s ↦ by simp) 0 k le_rfl

variable [CompactSpace Y]
  (hu : ∀ y, ContDiff ℝ 2 (fun s : ℝ ↦ u ((s : AddCircle T) +ᵥ y)))
  (h₂ : Continuous (circleOrbitDeriv T 2 u))

include hu h₂

/-- Quadratic decay in the uniform norm. At mode zero the left side is zero. -/
theorem sq_mul_norm_orbitFourierProj_le (k : ℤ) :
    (k : ℝ) ^ 2 * ‖orbitFourierProj T k u‖ ≤
      (T / (2 * π)) ^ 2 * (⨆ y, ‖circleOrbitDeriv T 2 u y‖) := by
  let v : C(Y, ℂ) := ⟨_, h₂⟩
  have h := norm_orbitFourierProj_le (T := T) k v
  rw [orbitFourierProj_circleOrbitDeriv (j := 2) hu h₂, norm_smul, norm_pow,
    ContinuousMap.norm_eq_iSup_norm v] at h
  have hnorm : ‖(2 * π * Complex.I * k / T : ℂ)‖ = 2 * π * |(k : ℝ)| / T := by
    simp [abs_of_pos hT.out]
  rw [hnorm, div_pow, mul_pow, sq_abs] at h
  have := hT.out
  rw [← div_le_iff₀' (by positivity : 0 < (T / (2 * π)) ^ 2)]
  convert h using 1
  field_simp

/-- Away from the constant mode only the second derivative enters the estimate. -/
theorem norm_orbitFourierProj_le_div_sq {k : ℤ} (hk : k ≠ 0) :
    ‖orbitFourierProj T k u‖ ≤
      ((T / (2 * π)) ^ 2 * (⨆ y, ‖circleOrbitDeriv T 2 u y‖)) / (k : ℝ) ^ 2 := by
  rw [le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2), mul_comm]
  exact sq_mul_norm_orbitFourierProj_le hu h₂ k

/-- Absolute summability in the uniform norm on the whole circle space. -/
theorem summable_norm_orbitFourierProj :
    Summable (fun k : ℤ ↦ ‖orbitFourierProj T k u‖) := by
  refine ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left
    ((T / (2 * π)) ^ 2 * (⨆ y, ‖circleOrbitDeriv T 2 u y‖))).of_norm_bounded_eventually ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  rw [norm_norm, mul_one_div]
  exact norm_orbitFourierProj_le_div_sq hu h₂ hk

/-- Uniform reconstruction from the orbit projections on a compact space. -/
theorem hasSum_orbitFourierProj :
    HasSum (fun k ↦ orbitFourierProj T k u) u :=
  (summable_norm_orbitFourierProj hu h₂).of_norm.hasSum_orbitFourierProj

/-- The sum of uniform norms beyond the symmetric cutoff `N` is at most
`2 (T / (2π))² ‖V²u‖∞ / N`, counting both signs of the frequency. -/
theorem tsum_ite_lt_abs_norm_orbitFourierProj_le {N : ℕ} (hN : 0 < N) :
    (∑' k : ℤ, if (N : ℤ) < |k| then ‖orbitFourierProj T k u‖ else 0) ≤
      2 * ((T / (2 * π)) ^ 2 * (⨆ y, ‖circleOrbitDeriv T 2 u y‖)) / N := by
  let B := (T / (2 * π)) ^ 2 * (⨆ y, ‖circleOrbitDeriv T 2 u y‖)
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  let S := {k : ℤ | k ∉ Finset.Icc (-(N : ℤ)) N}
  have hs := (summable_norm_orbitFourierProj hu h₂).subtype (· ∈ S)
  have ht :=
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).subtype (· ∈ S)).mul_left B
  calc
    _ = ∑' k : S, ‖orbitFourierProj T k u‖ := by
      rw [tsum_subtype S (fun k ↦ ‖orbitFourierProj T k u‖)]
      simp only [S, Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_Icc, ← abs_le, not_le]
    _ ≤ ∑' k : S, B * |(k : ℝ)| ^ (-(2 : ℝ)) := by
      refine hs.tsum_le_tsum (fun k ↦ ?_) ht
      have hk : (k : ℤ) ≠ 0 := by
        intro h
        exact k.property (by simp [h])
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, ← div_eq_mul_inv]
      exact norm_orbitFourierProj_le_div_sq hu h₂ hk
    _ ≤ B * (2 * (N : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1)) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_compl_Icc_abs_int_rpow_neg_le (by norm_num) hN) hB
    _ = _ := by
      norm_num [B, div_eq_mul_inv, Real.rpow_neg_one]
      ring

end TauCeti
