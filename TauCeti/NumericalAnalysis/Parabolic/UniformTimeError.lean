/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DGStep
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Algebra.Ring.Invertible
import TauCeti.Analysis.Calculus.IteratedDeriv.Integral
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Completion
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Error of discontinuous Galerkin time stepping between the nodes

The discontinuous Galerkin method for `u' + A u = f` computes, on each time interval, a
polynomial of degree less than `q` with values in the trial space. This file bounds its error at
every time of the interval, not only at the nodes: the error is at most a constant times the
nodal error at the left end plus `k ^ q` times a bound for the `q`th time derivative of `u`. The
constant depends only on `q`. In particular it does not depend on the norm of `A`, which for a
discrete elliptic operator grows as the mesh is refined.

The operator is a bounded accretive operator, `0 ≤ ⟪A y, y⟫`, on a real inner product space.
Neither symmetry nor finite dimension nor completeness is needed.

## Main results

* `exists_norm_dgPoly_add_norm_le`: stability of a step `U`, bounding both `U` and `k A U`
  uniformly in time, in `A` and in `k`.
* `exists_dgStep_norm_error_le`: the error of one step from an arbitrary initial value.
* `exists_dg_norm_error_le`: the error of a DG solution between two nodes.

## Implementation notes

The difference `W` between the DG step and the Taylor polynomial of the exact solution is a DG
step whose load contains `A` applied to the Taylor remainder, which is not bounded uniformly in
`A`. The resolvent `G = (1 + k A)⁻¹` commutes with `A`, and `G` and `k A G` are contractions, so
`G W` is a DG step whose load is bounded by the Taylor remainder. Stability bounds `G W` and
`k A G W`, and their sum is `W`. The resolvent exists on the completion of the trial space, so
this part of the argument takes place there.

Stability itself follows by testing the step with its own polynomial and with its residual
`U' + k A U`. The bound in the reference also contains the nodal error at the right end of the
interval, which this argument does not need.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer,
  2006, Theorem 12.2, p. 209.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set UniformSpace
open scoped InnerProductSpace

namespace TauCeti

/-! ### Stability of the step -/

section Stability

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {A : S →L[ℝ] S} {k N : ℝ}
  {g : ℝ → S} {x : S} {q : ℕ} {c : Fin q → S}

/-- The pairing of a load bounded by `N` with a polynomial bounded by `s` is at most `N s`. -/
private theorem integral_inner_dgPoly_le (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖k • g t‖ ≤ N)
    {d : Fin q → S} {s : ℝ} (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly d t‖ ≤ s) :
    ∫ t in (0 : ℝ)..1, ⟪k • g t, dgPoly d t⟫_ℝ ≤ N * s := by
  refine (le_abs_self _).trans ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ ⟪k • g t, dgPoly d t⟫_ℝ) (C := N * s) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hN t ht') (hs t ht') (norm_nonneg _)
        ((norm_nonneg _).trans (hN t ht')))
  simpa using h

/-- For an accretive operator, the squared norm of a local polynomial grows at most by twice the
product of the uniform bounds for the polynomial and for its residual. -/
private theorem norm_sq_dgPoly_le (hk : 0 ≤ k) (hA : ∀ y, 0 ≤ ⟪A y, y⟫_ℝ) {s ζ : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly c t‖ ≤ s)
    (hζ : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPolyDeriv c t + k • A (dgPoly c t)‖ ≤ ζ)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖dgPoly c τ‖ ^ 2 ≤ ‖dgPoly c 0‖ ^ 2 + 2 * (ζ * s) := by
  have hζ0 := (norm_nonneg _).trans (hζ τ hτ)
  have hs0 := (norm_nonneg _).trans (hs τ hτ)
  have hderiv (t : ℝ) := (hasDerivAt_dgPoly c t).norm_sq
  have h := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le (C := 2 * (ζ * s))
    (f := fun t ↦ ‖dgPoly c t‖ ^ 2) (by fun_prop)
    (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hderiv t).deriv]
      have h1 : ⟪dgPolyDeriv c t + k • A (dgPoly c t), dgPoly c t⟫_ℝ ≤ ζ * s :=
        (real_inner_le_norm _ _).trans (mul_le_mul (hζ t ht') (hs t ht') (norm_nonneg _) hζ0)
      rw [inner_add_left, real_inner_smul_left] at h1
      rw [real_inner_comm]
      linarith [mul_nonneg hk (hA (dgPoly c t))])
    0 (by simp) τ hτ hτ.1
  have : 2 * (ζ * s) * (τ - 0) ≤ 2 * (ζ * s) :=
    mul_le_of_le_one_right (by positivity) (by linarith [hτ.2])
  linarith

/-- Testing a DG step with itself bounds its initial value. -/
private theorem IsDGStep.norm_sq_dgPoly_zero_le (hc : IsDGStep A k g x c) (hk : 0 ≤ k)
    (hA : ∀ y, 0 ≤ ⟪A y, y⟫_ℝ) (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖k • g t‖ ≤ N) {s : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly c t‖ ≤ s) :
    ‖dgPoly c 0‖ ^ 2 ≤ 2 * (‖x‖ * ‖dgPoly c 0‖) + 2 * (N * s) := by
  have htest := hc.integral_inner_dgPoly c
  have hload := integral_inner_dgPoly_le hN hs
  have hFTC : ∫ t in (0 : ℝ)..1, 2 * ⟪dgPoly c t, dgPolyDeriv c t⟫_ℝ =
      ‖dgPoly c 1‖ ^ 2 - ‖dgPoly c 0‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hasDerivAt_dgPoly c t).norm_sq)
      (by apply Continuous.intervalIntegrable; fun_prop)
  have hmono : ∫ t in (0 : ℝ)..1, 2 * ⟪dgPoly c t, dgPolyDeriv c t⟫_ℝ ≤
      2 * ∫ t in (0 : ℝ)..1, ⟪dgPolyDeriv c t + k • A (dgPoly c t), dgPoly c t⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun t _ ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_comm]
    linarith [mul_nonneg hk (hA (dgPoly c t))]
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at htest
  linarith [real_inner_le_norm x (dgPoly c 0), sq_nonneg ‖dgPoly c 1‖]

/-- Testing a DG step with its residual bounds the residual uniformly in time. -/
private theorem IsDGStep.norm_residual_le (hc : IsDGStep A k g x c)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖k • g t‖ ≤ N) {d : Fin q → S} {K : ℝ}
    (hd : ∀ t, dgPoly d t = dgPolyDeriv c t + k • A (dgPoly c t))
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly d t‖ ≤ K * ∫ s in (0 : ℝ)..1, ‖dgPoly d s‖)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖dgPoly d τ‖ ≤ K ^ 2 * (‖dgPoly c 0‖ + (‖x‖ + N)) := by
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuous_dgPoly d).norm.continuousOn (s := Icc (0 : ℝ) 1)
  set ζ := ‖dgPoly d t₀‖
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly d t‖ ≤ ζ := fun t ht ↦ hmax ht
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN τ hτ)
  have htest := hc.integral_inner_dgPoly d
  have hload := integral_inner_dgPoly_le hN hζ
  simp only [← hd, real_inner_self_eq_norm_sq] at htest
  have hCS : (∫ s in (0 : ℝ)..1, ‖dgPoly d s‖) ^ 2 ≤ ∫ s in (0 : ℝ)..1, ‖dgPoly d s‖ ^ 2 := by
    simpa [intervalIntegral.integral_of_le] using sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (μ := volume) (fun s ↦ ‖dgPoly d s‖) (Ioc 0 1) (by simp)
      ((by fun_prop : Continuous fun s ↦ ‖dgPoly d s‖ ^ 2).integrableOn_Ioc)
  have hjump : -⟪dgPoly c 0 - x, dgPoly d 0⟫_ℝ ≤ (‖dgPoly c 0‖ + ‖x‖) * ζ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_sub_le _ _)
      (hζ 0 (by simp)) (norm_nonneg _) (by positivity)))
  have hsq : ζ * ζ ≤ ζ * (K ^ 2 * (‖dgPoly c 0‖ + (‖x‖ + N))) := by
    calc ζ * ζ = ζ ^ 2 := (sq ζ).symm
      _ ≤ (K * ∫ s in (0 : ℝ)..1, ‖dgPoly d s‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hinv t₀ ht₀) 2
      _ ≤ K ^ 2 * ∫ s in (0 : ℝ)..1, ‖dgPoly d s‖ ^ 2 := by rw [mul_pow]; gcongr
      _ ≤ K ^ 2 * ((‖dgPoly c 0‖ + ‖x‖) * ζ + N * ζ) := by gcongr; linarith
      _ = _ := by ring
  refine (hζ τ hτ).trans ?_
  by_contra! hlt
  have h0 : 0 < ζ := lt_of_le_of_lt (by positivity) hlt
  exact hlt.not_ge (le_of_mul_le_mul_left hsq h0)

/-- The three energy estimates of a DG step combined: with `v` the size at the left endpoint, `s`
a uniform bound for the polynomial and `ζ` one for its residual, the bounds `ζ ≤ P (v + D)`,
`s² ≤ v² + 2 ζ s` and `v² ≤ 2 D (v + s)` give `s + ζ ≤ (4 + 8 P + 3 P (5 + 8 P)) D`. -/
private theorem add_le_of_energy_bounds {v s ζ D P : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) (hζ : 0 ≤ ζ)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (h1 : ζ ≤ P * (v + D)) (h2 : s ^ 2 ≤ v ^ 2 + 2 * (ζ * s))
    (h3 : v ^ 2 ≤ 2 * (D * (v + s))) :
    s + ζ ≤ (4 + 8 * P + 3 * (P * (5 + 8 * P))) * D := by
  have hs' : s ≤ v + 2 * ζ := by
    by_contra! hlt
    nlinarith [mul_pos (hs.lt_of_ne fun h ↦ by linarith) (sub_pos.2 hlt)]
  have hv' : v ≤ (4 + 8 * P) * D := by
    by_contra! hlt
    have hvD : D ≤ v := by nlinarith [mul_nonneg hP hD]
    have h4 : v * v ≤ v * ((4 + 8 * P) * D) :=
      calc v * v = v ^ 2 := (sq v).symm
        _ ≤ 2 * (D * (v + s)) := h3
        _ ≤ 2 * (D * (v + (v + 2 * (P * (v + v))))) := by gcongr; nlinarith
        _ = _ := by ring
    exact hlt.not_ge (le_of_mul_le_mul_left h4 (lt_of_le_of_lt (by positivity) hlt))
  have hζ' : ζ ≤ P * (5 + 8 * P) * D := by nlinarith [mul_le_mul_of_nonneg_left hv' hP]
  linarith

/-- **Uniform stability of the DG step.** For degree less than `q` there is a constant `C` such
that, for every bounded accretive operator `A`, `0 ≤ ⟪A y, y⟫`, and every step length `k ≥ 0`, the
DG step for `u' + A u = g` from `x` satisfies `‖U‖ + ‖k A U‖ ≤ C (‖x‖ + sup ‖k g‖)` on the whole
time interval. The constant depends neither on `A` nor on `k`. -/
theorem exists_norm_dgPoly_add_norm_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ k : ℝ, 0 ≤ k →
      ∀ (g : ℝ → S) (x : S) (c : Fin q → S), IsDGStep A k g x c →
      ∀ N : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖k • g t‖ ≤ N) → ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly c τ‖ + ‖k • A (dgPoly c τ)‖ ≤ C * (‖x‖ + N) := by
  obtain ⟨K, hK, hinv⟩ := exists_norm_dgPoly_le_mul_integral_norm q
  refine ⟨(1 + K) * (4 + 8 * K ^ 2 + 3 * (K ^ 2 * (5 + 8 * K ^ 2))), by positivity,
    fun S _ _ A hA k hk g x c hc N hN τ hτ ↦ ?_⟩
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN τ hτ)
  -- `d` holds the coefficients of the residual `U' + k A U`.
  obtain ⟨d', hd'⟩ := exists_dgPoly_eq_dgPolyDeriv c
  let d : Fin q → S := d' + k • fun i ↦ A (c i)
  have hd (t : ℝ) : dgPoly d t = dgPolyDeriv c t + k • A (dgPoly c t) := by
    simp [d, hd', map_dgPoly]
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuous_dgPoly c).norm.continuousOn (s := Icc (0 : ℝ) 1)
  obtain ⟨t₁, ht₁, hmax'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuous_dgPoly d).norm.continuousOn (s := Icc (0 : ℝ) 1)
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly c t‖ ≤ ‖dgPoly c t₀‖ := fun t ht ↦ hmax ht
  have hζ : ∀ t ∈ Icc (0 : ℝ) 1, ‖dgPoly d t‖ ≤ ‖dgPoly d t₁‖ := fun t ht ↦ hmax' ht
  have hres := hc.norm_residual_le hN hd (fun t ht ↦ (hinv S d t ht).1) ht₁
  have hgrow := norm_sq_dgPoly_le hk hA hs (fun t ht ↦ (hd t).symm ▸ hζ t ht) ht₀
  have hinit := hc.norm_sq_dgPoly_zero_le hk hA hN hs
  have hsum := add_le_of_energy_bounds (norm_nonneg (dgPoly c 0)) (norm_nonneg (dgPoly c t₀))
    (norm_nonneg _) (add_nonneg (norm_nonneg x) hN0) (sq_nonneg K) hres hgrow <| by
      nlinarith [mul_nonneg hN0 (norm_nonneg (dgPoly c 0)),
        mul_nonneg (norm_nonneg x) (norm_nonneg (dgPoly c t₀))]
  have hint : ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ ≤ ‖dgPoly c t₀‖ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_dgPoly c).norm.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := ‖dgPoly c t₀‖)) hs
    simpa using h
  have hderiv := ((hinv S c τ hτ).2).trans (mul_le_mul_of_nonneg_left hint hK)
  have hAU : ‖k • A (dgPoly c τ)‖ ≤ ‖dgPoly d t₁‖ + K * ‖dgPoly c t₀‖ := by
    rw [← add_sub_cancel_left (dgPolyDeriv c τ) (k • A (dgPoly c τ)), ← hd]
    exact (norm_sub_le _ _).trans (add_le_add (hζ τ hτ) hderiv)
  calc ‖dgPoly c τ‖ + ‖k • A (dgPoly c τ)‖
      ≤ (1 + K) * (‖dgPoly c t₀‖ + ‖dgPoly d t₁‖) := by
        nlinarith [hs τ hτ, mul_nonneg hK (norm_nonneg (dgPoly d t₁))]
    _ ≤ (1 + K) * ((4 + 8 * K ^ 2 + 3 * (K ^ 2 * (5 + 8 * K ^ 2))) * (‖x‖ + N)) := by gcongr
    _ = _ := by ring

end Stability

/-! ### Taylor polynomials as local polynomials -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficients of the Taylor polynomial of `v` at `0` of degree less than `q`. -/
private def taylorCoeffs (q : ℕ) (v : ℝ → E) (i : Fin q) : E :=
  taylorCoeffWithin v i univ 0

private theorem dgPoly_taylorCoeffs (m : ℕ) (v : ℝ → E) (τ : ℝ) :
    dgPoly (taylorCoeffs (m + 1) v) τ = taylorWithinEval v m univ 0 τ := by
  rw [taylor_within_apply, dgPoly_apply, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [taylorCoeffs, taylorCoeffWithin, smul_smul, sub_zero, mul_comm]

private theorem dgPoly_taylorCoeffs_zero (m : ℕ) (v : ℝ → E) :
    dgPoly (taylorCoeffs (m + 1) v) 0 = v 0 := by
  rw [dgPoly_taylorCoeffs, taylorWithinEval_self]

private theorem dgPolyDeriv_taylorCoeffs (m : ℕ) (v : ℝ → E) (τ : ℝ) :
    dgPolyDeriv (taylorCoeffs (m + 1) v) τ = dgPoly (taylorCoeffs m (deriv v)) τ := by
  obtain _ | m := m
  · simp [dgPoly_apply]
  · have h := hasDerivAt_dgPoly (taylorCoeffs (m + 1 + 1) v) τ
    rw [funext (dgPoly_taylorCoeffs (m + 1) v)] at h
    rw [h.unique (hasDerivAt_taylorWithinEval_succ v m), derivWithin_univ, dgPoly_taylorCoeffs]

/-- The Taylor polynomial of a constant function has zero derivative. -/
private theorem dgPolyDeriv_taylorCoeffs_const (m : ℕ) (x : E) (τ : ℝ) :
    dgPolyDeriv (taylorCoeffs (m + 1) fun _ ↦ x) τ = 0 := by
  simp [dgPolyDeriv_taylorCoeffs, dgPoly_apply, taylorCoeffs, taylorCoeffWithin]

/-- The Taylor polynomial at `0` of a function of class `C^(m+1)` at every point of `[0, 1]`
approximates the function there up to a uniform bound of the `(m+1)`st derivative. -/
private theorem norm_sub_dgPoly_taylorCoeffs_le {N : ℝ} (m : ℕ) {v : ℝ → E}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) v t)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖v τ - dgPoly (taylorCoeffs (m + 1) v) τ‖ ≤ N := by
  have hwithin {j : ℕ} (hj : j ≤ m + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j v (Icc 0 1) t = iteratedDeriv j v t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hv t ht).of_le (by exact_mod_cast hj)) ht
  have hpoly : taylorWithinEval v m (Icc 0 1) 0 τ = dgPoly (taylorCoeffs (m + 1) v) τ := by
    rw [dgPoly_taylorCoeffs, taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hwithin (Finset.mem_range.1 hi).le (by simp), iteratedDerivWithin_univ]
  have h := taylor_mean_remainder_bound (C := N) (n := m)
    (fun t ht ↦ by exact_mod_cast (hv t ht).contDiffWithinAt) hτ
    fun t ht ↦ (hwithin le_rfl ht).symm ▸ hN t ht
  rw [hpoly, sub_zero] at h
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN τ hτ)
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  exact h.trans ((div_le_self (mul_nonneg hN0 (pow_nonneg hτ.1 _)) hfac).trans
    (mul_le_of_le_one_right hN0 (pow_le_one₀ hτ.1 hτ.2)))

/-- The derivative of the Taylor polynomial at `0` of a function of class `C^(m+1)` at every point
of `[0, 1]` approximates the derivative there up to a uniform bound of the `(m+1)`st derivative. -/
private theorem norm_deriv_sub_dgPolyDeriv_taylorCoeffs_le {N : ℝ} (m : ℕ) {v : ℝ → E}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) v t)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖deriv v τ - dgPolyDeriv (taylorCoeffs (m + 1) v) τ‖ ≤ N := by
  rw [dgPolyDeriv_taylorCoeffs]
  simp only [iteratedDeriv_succ'] at hN
  obtain _ | m := m
  · simpa [dgPoly_apply] using hN τ hτ
  · exact norm_sub_dgPoly_taylorCoeffs_le m
      (fun t ht ↦ (hv t ht).derivWithin (by norm_cast)) hN hτ

end Taylor

/-! ### The error between the nodes -/

/-- Stability of the DG step for a load of the form `k g = r₁ + k A r₂`, in terms of uniform
bounds for `r₁` and `r₂` alone. -/
private theorem exists_norm_dgPoly_le_of_smul_load_eq (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ k : ℝ, 0 ≤ k →
      ∀ (g : ℝ → S) (x : S) (c : Fin q → S), IsDGStep A k g x c →
      IntervalIntegrable g volume 0 1 →
      ∀ (r₁ r₂ : ℝ → S) (N : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, k • g t = r₁ t + k • A (r₂ t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖r₁ t‖ ≤ N) → (∀ t ∈ Icc (0 : ℝ) 1, ‖r₂ t‖ ≤ N) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖dgPoly c τ‖ ≤ C * (‖x‖ + 2 * N) := by
  obtain ⟨C, hC, hstab⟩ := exists_norm_dgPoly_add_norm_le q
  refine ⟨C, hC, fun S _ _ A hA k hk g x c hc hg r₁ r₂ N hr hr₁ hr₂ τ hτ ↦ ?_⟩
  -- On the completion, `B = k A` is accretive and `G = (1 + B)⁻¹` commutes with `A`.
  have hA' (y : Completion S) : 0 ≤ ⟪A.completion y, y⟫_ℝ := by
    simpa using A.mul_norm_sq_le_re_inner_completion_apply (c := 0) (by simpa using hA) y
  set B : Completion S →L[ℝ] Completion S := k • A.completion
  have hB (y : Completion S) : 0 ≤ RCLike.re ⟪B y, y⟫_ℝ := by
    simpa [B, real_inner_smul_left] using mul_nonneg hk (hA' y)
  set G := Ring.inverse (1 + B)
  have hG (y : Completion S) : G y + B (G y) = y :=
    ContinuousLinearMap.apply_ringInverse_apply (B.isUnit_one_add_of_re_inner_nonneg hB) y
  have hGA (y : Completion S) : G (A.completion y) = A.completion (G y) :=
    have hcomm : Commute A.completion (1 + B) :=
      (Commute.one_right _).add_right ((Commute.refl _).smul_right k)
    (congrArg (· y) hcomm.ringInverse_right.eq).symm
  have hG1 (y : Completion S) : ‖G y‖ ≤ ‖y‖ :=
    B.norm_ringInverse_one_add_apply_le_of_re_inner_nonneg hB y
  have hG2 (y : Completion S) : ‖B (G y)‖ ≤ ‖y‖ :=
    B.norm_apply_ringInverse_one_add_apply_le_of_re_inner_nonneg hB y
  -- The resolvent turns the load into one that is bounded by `r₁` and `r₂` alone.
  have hGg : ∀ t ∈ Icc (0 : ℝ) 1, k • G (g t : Completion S) = G (r₁ t) + B (G (r₂ t)) :=
    fun t ht ↦
    calc k • G (g t : Completion S) = G ((k • g t : S) : Completion S) := by
          rw [Completion.coe_smul, map_smul]
      _ = G (r₁ t + k • A.completion (r₂ t)) := by
          rw [hr t ht, Completion.coe_add, Completion.coe_smul,
            ContinuousLinearMap.completion_apply_coe]
      _ = G (r₁ t) + B (G (r₂ t)) := by rw [map_add, map_smul, hGA, smul_apply]
  have hload : ∀ t ∈ Icc (0 : ℝ) 1, ‖k • G (g t : Completion S)‖ ≤ 2 * N := fun t ht ↦ by
    rw [hGg t ht, two_mul]
    exact norm_add_le_of_le ((hG1 _).trans ((Completion.norm_coe _).trans_le (hr₁ t ht)))
      ((hG2 _).trans ((Completion.norm_coe _).trans_le (hr₂ t ht)))
  have hV := hstab _ A.completion hA' k hk _ _ _ ((hc.completion hg).map G hGA) (2 * N) hload τ hτ
  rw [← map_dgPoly G, ← coe_dgPoly] at hV
  calc ‖dgPoly c τ‖ = ‖((dgPoly c τ : S) : Completion S)‖ := (Completion.norm_coe _).symm
    _ ≤ ‖G (dgPoly c τ : S)‖ + ‖B (G (dgPoly c τ : S))‖ := by
        conv_lhs => rw [← hG (dgPoly c τ : S)]
        exact norm_add_le _ _
    _ ≤ C * (‖G x‖ + 2 * N) := hV
    _ ≤ C * (‖x‖ + 2 * N) := by
        gcongr
        exact (hG1 _).trans_eq (Completion.norm_coe x)

/-- The Taylor polynomial of degree at most `m` of `t ↦ u (a + k t)` is a DG step from `u a` for a
continuous load, its own residual. -/
private theorem exists_isDGStep_taylorCoeffs {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] (A : S →L[ℝ] S) (a k : ℝ) (m : ℕ) (u : ℝ → S) :
    ∃ g : ℝ → S, Continuous g ∧
      (∀ t, k • g t = dgPolyDeriv (taylorCoeffs (m + 1) fun s ↦ u (a + k * s)) t +
        k • A (dgPoly (taylorCoeffs (m + 1) fun s ↦ u (a + k * s)) t)) ∧
      IsDGStep A k g (u a) (taylorCoeffs (m + 1) fun s ↦ u (a + k * s)) := by
  set e := taylorCoeffs (m + 1) fun s ↦ u (a + k * s) with he
  -- A step sees only `k • g`. For `k = 0` the factor `k⁻¹` is lost, but then `s ↦ u (a + k s)` is
  -- constant and `dgPolyDeriv e` vanishes.
  let g : ℝ → S := fun t ↦ k⁻¹ • dgPolyDeriv e t + A (dgPoly e t)
  have hg : Continuous g := by fun_prop
  have hkg (t : ℝ) : k • g t = dgPolyDeriv e t + k • A (dgPoly e t) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_smul, add_zero, he, zero_mul, dgPolyDeriv_taylorCoeffs_const]
    · simp [g, smul_smul, hk0]
  have hstep := isDGStep_of_forall_dgPolyDeriv_add_eq (A := A) (k := k) (g := g) (c := e)
    m.succ_pos (fun l ψ ↦ by apply Continuous.intervalIntegrable; fun_prop) fun t _ ↦ (hkg t).symm
  rw [he, dgPoly_taylorCoeffs_zero, mul_zero, add_zero] at hstep
  exact ⟨g, hg, hkg, hstep⟩

/-- **Error of one DG step on the whole time interval.** For degree less than `q` there is a
constant `C`, depending only on `q`, with the following property. Let `A` be a bounded accretive
operator, `0 ≤ ⟪A y, y⟫`, on a real inner product space, and let `u` solve `u' + A u = f` on
`[a, a + k]`, with `k ≥ 0`, `u` of class `C^q` at every point of `[a, a + k]` and `‖u^(q)‖ ≤ M`
there. Then the DG step `U` from `x` satisfies `‖U - u‖ ≤ C (‖x - u a‖ + k ^ q M)` on
`[a, a + k]`. No smoothness of `u` away from this interval is assumed. -/
theorem exists_dgStep_norm_error_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ a k : ℝ, 0 ≤ k →
      ∀ f u : ℝ → S, (∀ t ∈ Icc a (a + k), ContDiffAt ℝ q u t) →
      (∀ t ∈ Icc a (a + k), deriv u t + A (u t) = f t) →
      ∀ M : ℝ, (∀ t ∈ Icc a (a + k), ‖iteratedDeriv q u t‖ ≤ M) →
      ∀ (x : S) (c : Fin q → S), IsDGStep A k (fun τ ↦ f (a + k * τ)) x c →
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖dgPoly c τ - u (a + k * τ)‖ ≤ C * (‖x - u a‖ + k ^ q * M) := by
  obtain ⟨C, hC, hstab⟩ := exists_norm_dgPoly_le_of_smul_load_eq q
  refine ⟨2 * C + 1, by positivity,
    fun S _ _ A hA a k hk f u hu heq M hM x c hc τ hτ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (isDGStep_iff.1 hc).1.ne'
  let v : ℝ → S := fun t ↦ u (a + k * t)
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + k * t ∈ Icc a (a + k) :=
    ⟨by linarith [mul_nonneg hk ht.1], by linarith [mul_le_of_le_one_right hk ht.2]⟩
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1 : ℕ) v t := fun t ht ↦
    (hu _ (hmem ht)).comp t (by fun_prop)
  have hderiv (t : ℝ) : deriv v t = k • deriv u (a + k * t) := by
    simpa using iteratedDeriv_comp_add_mul 1 u a k t
  set N := k ^ (m + 1) * M
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N := fun t ht ↦ by
    rw [iteratedDeriv_comp_add_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ (hmem ht)) (by positivity)
  set e := taylorCoeffs (m + 1) v
  obtain ⟨ge, hgec, hge, hestep⟩ := exists_isDGStep_taylorCoeffs A a k m u
  let g : ℝ → S := fun t ↦ deriv u (a + k * t) + A (u (a + k * t))
  have hu' : ContinuousOn (deriv u) (Icc a (a + k)) := fun t ht ↦
    ((hu t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc 0 1) :=
    (hu'.comp (by fun_prop) fun _ ↦ hmem).add (A.continuous.comp_continuousOn
      (ContinuousOn.comp (fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt) (by fun_prop)
        fun _ ↦ hmem))
  have hstep := (hc.congr_load (g' := g) fun t ht ↦ (heq _ (hmem ht)).symm).sub hestep
  have hW := hstab S A hA k hk _ _ _ hstep
    ((hg.sub hgec.continuousOn).intervalIntegrable_of_Icc zero_le_one)
    (fun t ↦ deriv v t - dgPolyDeriv e t)
    (fun t ↦ v t - dgPoly e t) N
    (fun t _ ↦ by
      rw [Pi.sub_apply, smul_sub, hge, hderiv, map_sub]
      simp only [g, v, smul_add, smul_sub]
      abel)
    (fun t ht ↦ norm_deriv_sub_dgPolyDeriv_taylorCoeffs_le m hv hN ht)
    (fun t ht ↦ norm_sub_dgPoly_taylorCoeffs_le m hv hN ht) τ hτ
  have hP := norm_sub_dgPoly_taylorCoeffs_le m hv hN hτ
  calc ‖dgPoly c τ - u (a + k * τ)‖ = ‖dgPoly (c - e) τ - (v τ - dgPoly e τ)‖ := by
        rw [dgPoly_sub]; congr 1; simp only [v]; abel
    _ ≤ C * (‖x - u a‖ + 2 * N) + N := (norm_sub_le _ _).trans (add_le_add hW hP)
    _ ≤ (2 * C + 1) * (‖x - u a‖ + N) := by
      nlinarith [mul_nonneg hC (norm_nonneg (x - u a)), norm_nonneg (x - u a)]

/-- **DG error between the nodes** (Thomée, Theorem 12.2). For degree less than `q` there is a
constant `C`, depending only on `q`, with the following property. Let `A` be a bounded accretive
operator on a real inner product space, `U` a DG solution with uniform step `k ≥ 0` for
`u' + A u = f`, and `u` a solution on `Jₙ = [n k, (n + 1) k]` of class `C^q` at every point of
`Jₙ` with `‖u^(q)‖ ≤ M` there. Then `‖U - u‖ ≤ C (‖Uⁿ - u (n k)‖ + k ^ q M)` on `Jₙ`, where `Uⁿ` is
the nodal value at the left end of `Jₙ`. The nodal error at the right end is not needed, and `u` may
be singular at earlier or later times. -/
theorem exists_dg_norm_error_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ k : ℝ, 0 ≤ k →
      ∀ (f u : ℝ → S) (x : S) (c : ℕ → Fin q → S), IsDGSolution A k f x c →
      ∀ n : ℕ, (∀ t ∈ Icc (n * k) ((n + 1) * k), ContDiffAt ℝ q u t) →
      (∀ t ∈ Icc (n * k) ((n + 1) * k), deriv u t + A (u t) = f t) →
      ∀ M : ℝ, (∀ t ∈ Icc (n * k) ((n + 1) * k), ‖iteratedDeriv q u t‖ ≤ M) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly (c n) τ - u ((n + τ) * k)‖ ≤ C * (‖dgNodal x c n - u (n * k)‖ + k ^ q * M) := by
  obtain ⟨C, hC, h⟩ := exists_dgStep_norm_error_le q
  refine ⟨C, hC, fun S _ _ A hA k hk f u x c hc n hu heq M hM τ hτ ↦ ?_⟩
  have htime (s : ℝ) : (n : ℝ) * k + k * s = (n + s) * k := by ring
  have hend : ((n : ℝ) + 1) * k = n * k + k := by ring
  rw [hend] at hu heq hM
  simpa only [htime] using h S A hA (n * k) k hk f u hu heq M hM (dgNodal x c n) (c n)
    (by simpa only [htime] using isDGSolution_iff.1 hc n) τ hτ

end TauCeti
