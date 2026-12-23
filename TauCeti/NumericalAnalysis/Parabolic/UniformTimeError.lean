/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.DGStep
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach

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

* `exists_norm_dgPoly_le_mul_integral_norm`: a local polynomial and its derivative are bounded on
  `[0, 1]` by the integral norm of the polynomial.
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

/-! ### Coefficients of a local polynomial -/

/-- The monomial moments on `[0, 1]` determine a scalar polynomial of degree less than `q`. -/
private theorem eq_zero_of_forall_integral_pow_mul_dgPoly_eq_zero {q : ℕ} {c : Fin q → ℝ}
    (h : ∀ j : Fin q, ∫ t in (0 : ℝ)..1, t ^ (j : ℕ) * dgPoly c t = 0) : c = 0 := by
  let p : degreeLT ℝ q := (degreeLTEquiv ℝ q).symm c
  have hp (t : ℝ) : (p : ℝ[X]).eval t = dgPoly c t := by
    rw [eval_eq_sum_degreeLTEquiv p.property, dgPoly_apply]
    simp [p, mul_comm]
  have hself : ∫ t in (0 : ℝ)..1, dgPoly c t * (p : ℝ[X]).eval t = 0 :=
    integral_mul_eval_eq_zero_of_moments (m := q)
      ((continuous_dgPoly c).intervalIntegrable 0 1)
      (fun i hi ↦ by simpa only [mul_comm] using h ⟨i, hi⟩) p.property
  have hp0 : (p : ℝ[X]) = 0 := by
    by_contra hne
    have hpos := integral_eval_pos (p := (p : ℝ[X]) ^ 2) (pow_ne_zero 2 hne) zero_lt_one
      fun t _ ↦ by simpa using sq_nonneg _
    simp only [hp, sq, eval_mul] at hpos hself
    exact hpos.ne' hself
  simpa [p] using hp0

/-- The coefficients of a local DG polynomial of degree less than `q` are bounded by its integral
norm on `[0, 1]`, with a constant that depends only on `q`. -/
theorem exists_norm_coeff_le_mul_integral_norm_dgPoly (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Fin q → E)
      (i : Fin q), ‖c i‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
  -- The moment map is injective on a finite-dimensional space, so it is bounded below.
  let T : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
    { toFun := fun c j ↦ ∫ t in (0 : ℝ)..1, t ^ (j : ℕ) * dgPoly c t
      map_add' := fun c d ↦ by
        ext j
        simp only [dgPoly_add, mul_add, Pi.add_apply]
        exact intervalIntegral.integral_add
          (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)
      map_smul' := fun r c ↦ by
        ext j
        simp only [dgPoly_smul, smul_eq_mul, mul_left_comm, Pi.smul_apply, RingHom.id_apply,
          intervalIntegral.integral_const_mul] }
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun c hc ↦
    eq_zero_of_forall_integral_pow_mul_dgPoly_eq_zero fun j ↦ congrFun hc j
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨K, K.coe_nonneg, fun E _ _ c i ↦ ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := exists_dual_vector'' ℝ (c i)
  have hbound (t : ℝ) : ‖dgPoly (fun i ↦ φ (c i)) t‖ ≤ ‖dgPoly c t‖ := by
    rw [← φ.map_dgPoly]
    exact φ.le_of_opNorm_le_of_le hφ le_rfl |>.trans_eq (one_mul _)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hT : ‖T fun i ↦ φ (c i)‖ ≤ ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
    refine (pi_norm_le_iff_of_nonneg hnonneg).2 fun j ↦ ?_
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (.of_forall fun t ht ↦ ?_) (by apply Continuous.intervalIntegrable; fun_prop)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans (hbound t)
  calc ‖c i‖ = ‖φ (c i)‖ := by rw [hφi]; simp
    _ ≤ ‖fun i ↦ φ (c i)‖ := norm_le_pi_norm (fun i ↦ φ (c i)) i
    _ ≤ K * ‖T fun i ↦ φ (c i)‖ := by
      simpa using hK.le_mul_dist (fun i ↦ φ (c i)) 0
    _ ≤ _ := by gcongr

/-- On `[0, 1]` a local DG polynomial of degree less than `q` and its derivative are bounded by the
integral norm of the polynomial, with a constant that depends only on `q`. -/
theorem exists_norm_dgPoly_le_mul_integral_norm (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Fin q → E),
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖dgPoly c τ‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ ∧
        ‖dgPolyDeriv c τ‖ ≤ K * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
  obtain ⟨K, hK, h⟩ := exists_norm_coeff_le_mul_integral_norm_dgPoly q
  refine ⟨∑ i : Fin q, ((i : ℝ) + 1) * K, by positivity, fun E _ _ c τ hτ ↦ ?_⟩
  have hsum (a : Fin q → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (i : ℝ) + 1) :
      ‖∑ i, a i • c i‖ ≤ (∑ i : Fin q, ((i : ℝ) + 1) * K) * ∫ t in (0 : ℝ)..1, ‖dgPoly c t‖ := by
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (ha i).1, mul_assoc]
    exact mul_le_mul (ha i).2 (h E c i) (norm_nonneg _) (by positivity)
  have hpow (n : ℕ) : 0 ≤ τ ^ n ∧ τ ^ n ≤ 1 := ⟨pow_nonneg hτ.1 n, pow_le_one₀ hτ.1 hτ.2⟩
  constructor
  · rw [dgPoly_apply]
    exact hsum _ fun i ↦ ⟨(hpow i).1, (hpow i).2.trans (by simp)⟩
  · rw [dgPolyDeriv_apply]
    refine hsum _ fun i ↦ ⟨mul_nonneg i.val.cast_nonneg (hpow _).1, ?_⟩
    exact (mul_le_of_le_one_right i.val.cast_nonneg (hpow _).2).trans (by simp)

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
    have h := integral_le_sqrt_mul_sqrt_integral_sq (g := fun s ↦ ‖dgPoly d s‖)
      zero_le_one (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [sub_zero, Real.sqrt_one, one_mul] at h
    exact (pow_le_pow_left₀ (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)
      h 2).trans_eq (Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one
        fun _ _ ↦ sq_nonneg _))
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
    simp [d, hd', A.map_dgPoly]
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
  (i.val.factorial : ℝ)⁻¹ • iteratedDeriv i v 0

private theorem dgPoly_taylorCoeffs_zero (m : ℕ) (v : ℝ → E) :
    dgPoly (taylorCoeffs (m + 1) v) 0 = v 0 := by
  simp [dgPoly_apply_zero m.succ_pos, taylorCoeffs]

private theorem dgPolyDeriv_taylorCoeffs (m : ℕ) (v : ℝ → E) (τ : ℝ) :
    dgPolyDeriv (taylorCoeffs (m + 1) v) τ = dgPoly (taylorCoeffs m (deriv v)) τ := by
  rw [dgPolyDeriv_apply, dgPoly_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul, zero_add, Fin.val_succ,
    add_tsub_cancel_right, taylorCoeffs, iteratedDeriv_succ', smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- The Taylor polynomial at `0` of a function of class `C^(m+1)` approximates the function on
`[0, 1]` up to a uniform bound of the `(m+1)`st derivative. -/
private theorem norm_sub_dgPoly_taylorCoeffs_le {N : ℝ} (m : ℕ) {v : ℝ → E}
    (hv : ContDiff ℝ (m + 1 : ℕ) v)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖v τ - dgPoly (taylorCoeffs (m + 1) v) τ‖ ≤ N := by
  have hwithin {j : ℕ} (hj : j ≤ m + 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j v (Icc 0 1) t = iteratedDeriv j v t :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hv.of_le (by exact_mod_cast hj)).contDiffAt ht
  have hpoly : taylorWithinEval v m (Icc 0 1) 0 τ = dgPoly (taylorCoeffs (m + 1) v) τ := by
    rw [taylor_within_apply, dgPoly_apply, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hwithin i.isLt.le (by simp), taylorCoeffs, smul_smul, sub_zero, mul_comm]
  have h := taylor_mean_remainder_bound (C := N) (n := m) (by exact_mod_cast hv.contDiffOn) hτ
    fun t ht ↦ (hwithin le_rfl ht).symm ▸ hN t ht
  rw [hpoly, sub_zero] at h
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN τ hτ)
  have hfac : (1 : ℝ) ≤ m.factorial := by exact_mod_cast m.factorial_pos
  exact h.trans ((div_le_self (mul_nonneg hN0 (pow_nonneg hτ.1 _)) hfac).trans
    (mul_le_of_le_one_right hN0 (pow_le_one₀ hτ.1 hτ.2)))

/-- The derivative of the Taylor polynomial at `0` of a function of class `C^(m+1)` approximates
the derivative on `[0, 1]` up to a uniform bound of the `(m+1)`st derivative. -/
private theorem norm_deriv_sub_dgPolyDeriv_taylorCoeffs_le {N : ℝ} (m : ℕ) {v : ℝ → E}
    (hv : ContDiff ℝ (m + 1 : ℕ) v)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ‖deriv v τ - dgPolyDeriv (taylorCoeffs (m + 1) v) τ‖ ≤ N := by
  rw [dgPolyDeriv_taylorCoeffs]
  simp only [iteratedDeriv_succ'] at hN
  obtain _ | m := m
  · simpa [dgPoly_apply] using hN τ hτ
  · exact norm_sub_dgPoly_taylorCoeffs_le m
      (contDiff_succ_iff_deriv.1 (by exact_mod_cast hv)).2.2 hN hτ

end Taylor

/-! ### The error between the nodes -/

/-- The resolvent `G = (1 + k A)⁻¹` of a bounded accretive operator on a Hilbert space commutes
with `A`, and both `G` and `k A G` are contractions. -/
private theorem exists_resolvent {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] {A : S →L[ℝ] S} (hA : ∀ y, 0 ≤ ⟪A y, y⟫_ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∃ G : S →L[ℝ] S, (∀ y, G y + k • A (G y) = y) ∧ (∀ y, G (A y) = A (G y)) ∧
      (∀ y, ‖G y‖ ≤ ‖y‖) ∧ ∀ y, ‖k • A (G y)‖ ≤ ‖y‖ := by
  have hunit : IsUnit (1 + k • A) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ one_pos fun y ↦ by
      refine le_trans ?_ (le_abs_self _)
      simpa [inner_add_left, real_inner_smul_left] using mul_nonneg hk (hA y)
  obtain ⟨B, hB⟩ := hunit
  have hright (y : S) : (↑B⁻¹ : S →L[ℝ] S) y + k • A ((↑B⁻¹ : S →L[ℝ] S) y) = y := by
    simpa [hB] using congrArg (· y) B.mul_inv
  have hcomm : Commute (↑B⁻¹ : S →L[ℝ] S) A :=
    Commute.units_inv_left (by
      rw [hB]
      exact (Commute.one_left A).add_left ((Commute.refl A).smul_left k))
  have hsq (y : S) : ‖(↑B⁻¹ : S →L[ℝ] S) y‖ ^ 2 + ‖k • A ((↑B⁻¹ : S →L[ℝ] S) y)‖ ^ 2 ≤
      ‖y‖ ^ 2 := by
    conv_rhs => rw [← hright y, norm_add_sq_real]
    rw [real_inner_comm, real_inner_smul_left]
    linarith [mul_nonneg hk (hA ((↑B⁻¹ : S →L[ℝ] S) y))]
  exact ⟨↑B⁻¹, hright, fun y ↦ congrArg (· y) hcomm.eq,
    fun y ↦ le_of_sq_le_sq (by linarith [hsq y, sq_nonneg ‖k • A ((↑B⁻¹ : S →L[ℝ] S) y)‖])
      (norm_nonneg y),
    fun y ↦ le_of_sq_le_sq (by linarith [hsq y, sq_nonneg ‖(↑B⁻¹ : S →L[ℝ] S) y‖])
      (norm_nonneg y)⟩

/-- A DG step with continuous load is a DG step in the completion of the trial space. -/
private theorem IsDGStep.completion {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {A : S →L[ℝ] S} {k : ℝ} {g : ℝ → S} {x : S} {q : ℕ} {c : Fin q → S}
    (hc : IsDGStep A k g x c) (hg : Continuous g) :
    IsDGStep A.completion k (fun τ ↦ (g τ : Completion S)) x fun i ↦ (c i : Completion S) := by
  obtain ⟨hq, -, heq⟩ := isDGStep_iff.1 hc
  have hg' : Continuous fun τ ↦ (g τ : Completion S) := (Completion.continuous_coe S).comp hg
  refine isDGStep_iff.2 ⟨hq, fun l ψ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    fun l ψ ↦ ?_⟩
  induction ψ using Completion.induction_on with
  | hp =>
    refine isClosed_eq (.add ?_ (by split_ifs <;> fun_prop)) (continuous_const.mul ?_) <;>
    · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
  | ih ψ =>
    have hpoly (τ : ℝ) := (Completion.toComplL : S →L[ℝ] Completion S).map_dgPoly c τ
    have hderiv (τ : ℝ) := (Completion.toComplL : S →L[ℝ] Completion S).map_dgPolyDeriv c τ
    simp only [Completion.coe_toComplL] at hpoly hderiv
    simpa only [← hpoly, ← hderiv, ContinuousLinearMap.completion_apply_coe,
      ← Completion.coe_sub, Completion.inner_coe] using heq l ψ

/-- Stability of the DG step for a load of the form `k g = r₁ + k A r₂`, in terms of uniform
bounds for `r₁` and `r₂` alone. -/
private theorem exists_norm_dgPoly_le_of_smul_load_eq (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ k : ℝ, 0 ≤ k →
      ∀ (g : ℝ → S) (x : S) (c : Fin q → S), IsDGStep A k g x c → Continuous g →
      ∀ (r₁ r₂ : ℝ → S) (N : ℝ), (∀ t ∈ Icc (0 : ℝ) 1, k • g t = r₁ t + k • A (r₂ t)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖r₁ t‖ ≤ N) → (∀ t ∈ Icc (0 : ℝ) 1, ‖r₂ t‖ ≤ N) →
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖dgPoly c τ‖ ≤ C * (‖x‖ + 2 * N) := by
  obtain ⟨C, hC, hstab⟩ := exists_norm_dgPoly_add_norm_le q
  refine ⟨C, hC, fun S _ _ A hA k hk g x c hc hg r₁ r₂ N hr hr₁ hr₂ τ hτ ↦ ?_⟩
  have hA' (y : Completion S) : 0 ≤ ⟪A.completion y, y⟫_ℝ := by
    induction y using Completion.induction_on with
    | hp => exact isClosed_le continuous_const (by fun_prop)
    | ih y => simpa only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe] using hA y
  obtain ⟨G, hG, hGA, hG1, hG2⟩ := exists_resolvent hA' hk
  have hload : ∀ t ∈ Icc (0 : ℝ) 1, ‖k • G (g t : Completion S)‖ ≤ 2 * N := fun t ht ↦ by
    rw [← map_smul, ← Completion.coe_smul, hr t ht, Completion.coe_add, Completion.coe_smul,
      ← ContinuousLinearMap.completion_apply_coe, map_add, map_smul, hGA, two_mul]
    exact norm_add_le_of_le ((hG1 _).trans ((Completion.norm_coe _).trans_le (hr₁ t ht)))
      ((hG2 _).trans ((Completion.norm_coe _).trans_le (hr₂ t ht)))
  have hV := hstab _ A.completion hA' k hk _ _ _ ((hc.completion hg).map G hGA) (2 * N) hload τ hτ
  rw [← G.map_dgPoly] at hV
  have hpoly := (Completion.toComplL : S →L[ℝ] Completion S).map_dgPoly c τ
  simp only [Completion.coe_toComplL] at hpoly
  calc ‖dgPoly c τ‖ = ‖dgPoly (fun i ↦ (c i : Completion S)) τ‖ := by
        rw [← hpoly, Completion.norm_coe]
    _ ≤ _ := by
        conv_lhs => rw [← hG (dgPoly (fun i ↦ (c i : Completion S)) τ)]
        exact norm_add_le _ _
    _ ≤ C * (‖G x‖ + 2 * N) := hV
    _ ≤ C * (‖x‖ + 2 * N) := by
        gcongr
        exact (hG1 _).trans_eq (Completion.norm_coe x)

/-- Rescaling time by `k` multiplies the `j`th derivative by `k ^ j`. -/
private theorem iteratedDeriv_comp_add_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {u : ℝ → E} (hu : ContDiff ℝ j u) (a k t : ℝ) :
    iteratedDeriv j (fun s ↦ u (a + k * s)) t = k ^ j • iteratedDeriv j u (a + k * t) := by
  have h : ContDiff ℝ j fun s ↦ u (a + s) := hu.comp (by fun_prop)
  rw [iteratedDeriv_comp_const_smul h k, iteratedDeriv_comp_const_add]

/-- **Error of one DG step on the whole time interval.** For degree less than `q` there is a
constant `C`, depending only on `q`, with the following property. Let `A` be a bounded accretive
operator, `0 ≤ ⟪A y, y⟫`, on a real inner product space, and let `u` of class `C^q` solve
`u' + A u = f` on `[a, a + k]`, with `k ≥ 0` and `‖u^(q)‖ ≤ M` there. Then the DG step `U` from `x`
satisfies `‖U - u‖ ≤ C (‖x - u a‖ + k ^ q M)` on `[a, a + k]`. -/
theorem exists_dgStep_norm_error_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ a k : ℝ, 0 ≤ k →
      ∀ f u : ℝ → S, ContDiff ℝ q u → (∀ t ∈ Icc a (a + k), deriv u t + A (u t) = f t) →
      ∀ M : ℝ, (∀ t ∈ Icc a (a + k), ‖iteratedDeriv q u t‖ ≤ M) →
      ∀ (x : S) (c : Fin q → S), IsDGStep A k (fun τ ↦ f (a + k * τ)) x c →
      ∀ τ ∈ Icc (0 : ℝ) 1, ‖dgPoly c τ - u (a + k * τ)‖ ≤ C * (‖x - u a‖ + k ^ q * M) := by
  obtain ⟨C, hC, hstab⟩ := exists_norm_dgPoly_le_of_smul_load_eq q
  refine ⟨2 * C + 1, by positivity,
    fun S _ _ A hA a k hk f u hu heq M hM x c hc τ hτ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (isDGStep_iff.1 hc).1.ne'
  let v : ℝ → S := fun t ↦ u (a + k * t)
  have hv : ContDiff ℝ (m + 1 : ℕ) v := hu.comp (by fun_prop)
  have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + k * t ∈ Icc a (a + k) :=
    ⟨by linarith [mul_nonneg hk ht.1], by linarith [mul_le_of_le_one_right hk ht.2]⟩
  have hderiv (t : ℝ) : deriv v t = k • deriv u (a + k * t) := by
    simpa using iteratedDeriv_comp_add_mul (j := 1) (hu.of_le (by simp)) a k t
  set N := k ^ (m + 1) * M
  have hN : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv (m + 1) v t‖ ≤ N := fun t ht ↦ by
    rw [iteratedDeriv_comp_add_mul hu, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ (hmem ht)) (by positivity)
  set e := taylorCoeffs (m + 1) v with he
  -- The Taylor polynomial is the DG step for its own residual `ge`.
  let ge : ℝ → S := fun t ↦ k⁻¹ • dgPolyDeriv e t + A (dgPoly e t)
  have hge (t : ℝ) : k • ge t = dgPolyDeriv e t + k • A (dgPoly e t) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hconst : v = fun _ ↦ u a := by ext; simp [v]
      simp only [zero_smul, add_zero, dgPolyDeriv_taylorCoeffs, he, hconst, deriv_const']
      simp [dgPoly_apply, taylorCoeffs]
    · simp [ge, smul_smul, hk0]
  let g : ℝ → S := fun t ↦ deriv u (a + k * t) + A (u (a + k * t))
  have hu' : Continuous (deriv u) := hu.continuous_deriv (by simp)
  have hstep := (hc.congr_load (g' := g) fun t ht ↦ (heq _ (hmem ht)).symm).sub
    (isDGStep_of_forall_dgPolyDeriv_add_eq (g := ge) (c := e) m.succ_pos
      (fun l ψ ↦ by apply Continuous.intervalIntegrable; fun_prop) fun t _ ↦ (hge t).symm)
  rw [dgPoly_taylorCoeffs_zero, show v 0 = u a by simp [v]] at hstep
  have hW := hstab S A hA k hk _ _ _ hstep (by fun_prop) (fun t ↦ deriv v t - dgPolyDeriv e t)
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
`u' + A u = f`, and `u` of class `C^q` a solution on `Jₙ = [n k, (n + 1) k]` with `‖u^(q)‖ ≤ M`
there. Then `‖U - u‖ ≤ C (‖Uⁿ - u (n k)‖ + k ^ q M)` on `Jₙ`, where `Uⁿ` is the nodal value at the
left end of `Jₙ`. The nodal error at the right end is not needed. -/
theorem exists_dg_norm_error_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S]
      (A : S →L[ℝ] S), (∀ y, 0 ≤ ⟪A y, y⟫_ℝ) → ∀ k : ℝ, 0 ≤ k →
      ∀ f u : ℝ → S, ContDiff ℝ q u → ∀ (x : S) (c : ℕ → Fin q → S), IsDGSolution A k f x c →
      ∀ n : ℕ, (∀ t ∈ Icc (n * k) ((n + 1) * k), deriv u t + A (u t) = f t) →
      ∀ M : ℝ, (∀ t ∈ Icc (n * k) ((n + 1) * k), ‖iteratedDeriv q u t‖ ≤ M) →
      ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖dgPoly (c n) τ - u ((n + τ) * k)‖ ≤ C * (‖dgNodal x c n - u (n * k)‖ + k ^ q * M) := by
  obtain ⟨C, hC, h⟩ := exists_dgStep_norm_error_le q
  refine ⟨C, hC, fun S _ _ A hA k hk f u hu x c hc n heq M hM τ hτ ↦ ?_⟩
  have htime (s : ℝ) : (n : ℝ) * k + k * s = (n + s) * k := by ring
  have hend : ((n : ℝ) + 1) * k = n * k + k := by ring
  rw [hend] at heq hM
  simpa only [htime] using h S A hA (n * k) k hk f u hu heq M hM (dgNodal x c n) (c n)
    (by simpa only [htime] using isDGSolution_iff.1 hc n) τ hτ

end TauCeti
