/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.RingTheory.Polynomial.Chebyshev
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.QuadraticForm.Gradient
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.SecondKind.OperatorNorm

/-!
# The heavy-ball method on quadratic functions

Polyak's heavy-ball method adds a momentum term to gradient descent. From `x₀`, with step size `α`
and momentum `β`, it runs

`x (k + 2) = x (k + 1) - α • ∇ f (x (k + 1)) + β • (x (k + 1) - x k)`,

where the missing iterate before `x₀` is taken to be `x₀` itself, so the first step is a plain
gradient step.

For the quadratic function `f x = ⟪A x, x⟫ / 2 - ⟪b, x⟫` of a symmetric operator `A` with
`μ ‖v‖² ≤ ⟪A v, v⟫ ≤ K ‖v‖²`, the parameters `α = 4 / (√K + √μ)²` and `β = q²`, where
`q = (√K - √μ) / (√K + √μ)`, give `‖x k - x⋆‖ ≤ 2 (k + 1) q ^ k ‖x₀ - x⋆‖`. For comparison, the
contraction factor of gradient descent on the same functions, with the best fixed step size, is
`(K - μ) / (K + μ)`. The factor `k + 1` accounts for the double roots `±q` of the characteristic
polynomial of the recursion at the two ends of the spectrum.

The errors `e k = x k - x⋆` satisfy the linear recursion `e (k + 2) = T (e (k + 1)) - q² • e k` with
`T = (1 + q²) - α A`, whose spectrum lies in `[-2 q, 2 q]`. Hence
`e k = q ^ k • (U_k(S) - q U_{k-1}(S)) (e 0)`, where `S = T / (2 q)` and `U_k` is the Chebyshev
polynomial of the second kind, and `|U_k| ≤ k + 1` on `[-1, 1]` gives the rate. The space may be
any real Hilbert space.

## Main definitions

* `TauCeti.heavyBallStep`: one step of the method, acting on pairs (current, previous iterate).
* `TauCeti.heavyBall`: the iterates of the method.

## Main statements

* `TauCeti.heavyBall_add_two`: the two-term recursion of the iterates.
* `TauCeti.heavyBall_zero_momentum`: without momentum the method is gradient descent.
* `TauCeti.heavyBall_sub_eq`: the exact error after `k` steps, in terms of the Chebyshev
  polynomials of the second kind.
* `TauCeti.norm_heavyBall_sub_le`: the error bound for every step size `α` and momentum `q²` with
  `(1 - q)² ‖v‖² ≤ α ⟪A v, v⟫ ≤ (1 + q)² ‖v‖²`.
* `TauCeti.heavyBall_quadratic_rate`: the rate for Polyak's parameters.
* `TauCeti.heavyBall_sub_eq_of_gradient_eq_smul`: evaluating the Chebyshev formula at the
  identity gives the error for a double root.
* `TauCeti.exists_heavyBall_error_eq`: the upper spectral endpoint attains the bound in
  `TauCeti.norm_heavyBall_sub_le` for every `k` in any nontrivial real Hilbert space.
* `TauCeti.le_of_heavyBall_quadratic_bound`: no smaller nonnegative geometric factor works.

## References

* B. T. Polyak, *Some methods of speeding up the convergence of iteration methods*, USSR
  Computational Mathematics and Mathematical Physics 4 (1964), no. 5, 1–17.
* B. T. Polyak, *Introduction to optimization*, Optimization Software, 1987, §3.2.1, Theorem 1.
-/

public section

open Polynomial
open scoped InnerProductSpace Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {A : E →L[ℝ] E} {b x₀ xstar : E} {α β q μ K : ℝ}

/-- One step of the heavy-ball method with step size `α` and momentum `β`. The state is the pair
of the current and the previous iterate. -/
noncomputable def heavyBallStep (f : E → ℝ) (α β : ℝ) (s : E × E) : E × E :=
  (gradientStep f α s.1 + β • (s.1 - s.2), s.1)

/-- The `k`-th iterate of the heavy-ball method on `f` with step size `α` and momentum `β`, started
at `x₀` with previous iterate `x₀`. -/
noncomputable def heavyBall (f : E → ℝ) (α β : ℝ) (x₀ : E) (k : ℕ) : E :=
  ((heavyBallStep f α β)^[k] (x₀, x₀)).1

theorem heavyBallStep_def (f : E → ℝ) (α β : ℝ) (s : E × E) :
    heavyBallStep f α β s = (gradientStep f α s.1 + β • (s.1 - s.2), s.1) :=
  (rfl)

theorem heavyBall_def (f : E → ℝ) (α β : ℝ) (x₀ : E) (k : ℕ) :
    heavyBall f α β x₀ k = ((heavyBallStep f α β)^[k] (x₀, x₀)).1 :=
  (rfl)

/-- After `k + 1` steps the state of the method is the pair of the iterates `k + 1` and `k`. -/
theorem heavyBallStep_iterate_succ (f : E → ℝ) (α β : ℝ) (x₀ : E) (k : ℕ) :
    (heavyBallStep f α β)^[k + 1] (x₀, x₀) =
      (heavyBall f α β x₀ (k + 1), heavyBall f α β x₀ k) := by
  rw [Function.iterate_succ_apply', heavyBallStep_def, heavyBall_def, heavyBall_def,
    Function.iterate_succ_apply', heavyBallStep_def]

@[simp]
theorem heavyBall_zero (f : E → ℝ) (α β : ℝ) (x₀ : E) : heavyBall f α β x₀ 0 = x₀ :=
  (rfl)

/-- The first heavy-ball step is a gradient step. -/
@[simp]
theorem heavyBall_one (f : E → ℝ) (α β : ℝ) (x₀ : E) :
    heavyBall f α β x₀ 1 = gradientStep f α x₀ := by
  simp [heavyBall_def, heavyBallStep_def]

/-- The two-term recursion of the heavy-ball method: a gradient step plus `β` times the last
displacement. -/
@[simp]
theorem heavyBall_add_two (f : E → ℝ) (α β : ℝ) (x₀ : E) (k : ℕ) :
    heavyBall f α β x₀ (k + 2) = gradientStep f α (heavyBall f α β x₀ (k + 1)) +
      β • (heavyBall f α β x₀ (k + 1) - heavyBall f α β x₀ k) := by
  simp only [heavyBall_def, Function.iterate_succ_apply', heavyBallStep_def]

/-- Without momentum the heavy-ball method is gradient descent. -/
@[simp]
theorem heavyBall_zero_momentum (f : E → ℝ) (α : ℝ) (x₀ : E) (k : ℕ) :
    heavyBall f α 0 x₀ k = gradientDescent f α x₀ k := by
  have h : Function.Semiconj Prod.fst (heavyBallStep f α 0) (gradientStep f α) := fun s ↦ by
    simp [heavyBallStep_def]
  rw [heavyBall_def, gradientDescent_def, h.iterate_right k (x₀, x₀)]

/-- The errors of the heavy-ball method with momentum `q²` on a function with gradient
`x ↦ A x - A x⋆`, in terms of the Chebyshev polynomials of the second kind at the operator `S` with
`2 q S = (1 + q²) - α A`. -/
theorem heavyBall_sub_eq {S : E →L[ℝ] E} (hf : ∀ x, ∇ f x = A x - A xstar)
    (hS : ∀ v, (2 * q) • S v = (1 + q ^ 2) • v - α • A v) (k : ℕ) :
    heavyBall f α (q ^ 2) x₀ k - xstar =
      q ^ k • (aeval S (Chebyshev.U ℝ k) (x₀ - xstar) -
        q • aeval S (Chebyshev.U ℝ (k - 1)) (x₀ - xstar)) := by
  -- The error of a gradient step, with `A` expressed through `S`.
  have hstep (x : E) : gradientStep f α x - xstar =
      (2 * q) • S (x - xstar) - q ^ 2 • (x - xstar) := by
    rw [hS, gradientStep_def, hf, map_sub]
    module
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [heavyBall_one, hstep, Nat.cast_one, sub_self, Chebyshev.U_one, Chebyshev.U_zero,
      map_mul, map_ofNat, aeval_X, map_one, pow_one]
    simp only [two_mul, add_apply, one_apply_eq_self]
    module
  | more k ih₀ ih₁ =>
    have hU (n : ℤ) (v : E) : aeval S (Chebyshev.U ℝ (n + 2)) v =
        (2 : ℝ) • S (aeval S (Chebyshev.U ℝ (n + 1)) v) - aeval S (Chebyshev.U ℝ n) v := by
      rw [Chebyshev.U_add_two]
      simp [two_mul, two_smul]
    have h₁ := hU k (x₀ - xstar)
    have h₂ := hU (k - 1) (x₀ - xstar)
    rw [show (k : ℤ) - 1 + 2 = k + 1 by ring, show (k : ℤ) - 1 + 1 = k by ring] at h₂
    have hrec : heavyBall f α (q ^ 2) x₀ (k + 2) - xstar =
        (2 * q) • S (heavyBall f α (q ^ 2) x₀ (k + 1) - xstar) -
          q ^ 2 • (heavyBall f α (q ^ 2) x₀ k - xstar) := by
      rw [heavyBall_add_two, add_sub_right_comm, hstep]
      module
    rw [hrec, ih₀, ih₁]
    push_cast
    rw [show (k : ℤ) + 2 - 1 = k + 1 by ring, show (k : ℤ) + 1 - 1 = k by ring, h₁]
    simp only [map_smul, map_sub, h₂]
    module

/-- **Error bound for the heavy-ball method on quadratic functions.** Let `f` be the quadratic
function `x ↦ ⟪A x, x⟫ / 2 - ⟪b, x⟫` of a symmetric operator `A`, and let `A x⋆ = b`. If `0 ≤ q` and
`(1 - q)² ‖v‖² ≤ α ⟪A v, v⟫ ≤ (1 + q)² ‖v‖²` for all `v`, then with step size `α` and momentum `q²`
the error after `k` steps is at most `((1 + q) k + 1) q ^ k ‖x₀ - x⋆‖`. -/
theorem norm_heavyBall_sub_le (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hq : 0 ≤ q)
    (hlow : ∀ v, (1 - q) ^ 2 * ‖v‖ ^ 2 ≤ α * ⟪A v, v⟫_ℝ)
    (hup : ∀ v, α * ⟪A v, v⟫_ℝ ≤ (1 + q) ^ 2 * ‖v‖ ^ 2) (hstar : A xstar = b) (x₀ : E) (k : ℕ) :
    ‖heavyBall (fun x ↦ ⟪A x, x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) α (q ^ 2) x₀ k - xstar‖ ≤
      ((1 + q) * k + 1) * q ^ k * ‖x₀ - xstar‖ := by
  have hf (x : E) := hA.gradient_inner_apply_self_div_two_sub_inner b x
  simp only [← hstar] at hf ⊢
  set S : E →L[ℝ] E := (2 * q)⁻¹ • ((1 + q ^ 2) • 1 - α • A) with hSdef
  have hS (v : E) : (2 * q) • S v = (1 + q ^ 2) • v - α • A v := by
    obtain rfl | hq := hq.eq_or_lt
    · -- For `q = 0` the quadratic form of `α A - 1` vanishes, so `α A = 1`.
      have hT : ((α • A - 1 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by
        simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.toLinearMap_one]
        refine (((hA.smul (conj_trivial α)).sub .one).inner_map_self_eq_zero).1 fun w ↦ ?_
        have : α * ⟪A w, w⟫_ℝ = ‖w‖ ^ 2 :=
          le_antisymm (by simpa using hup w) (by simpa using hlow w)
        simp [inner_sub_left, real_inner_smul_left, this]
      have hv : α • A v = v := by simpa [sub_eq_zero] using LinearMap.congr_fun hT v
      simp [hv]
    · rw [hSdef, smul_apply, smul_inv_smul₀ (by positivity)]
      simp
  have hSsymm : (S : E →ₗ[ℝ] E).IsSymmetric := by
    simp only [hSdef, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_one]
    exact ((LinearMap.IsSymmetric.one.smul (conj_trivial _)).sub (hA.smul (conj_trivial α))).smul
      (conj_trivial _)
  have hinner (v : E) : ⟪S v, v⟫_ℝ = (2 * q)⁻¹ * ((1 + q ^ 2) * ‖v‖ ^ 2 - α * ⟪A v, v⟫_ℝ) := by
    simp [hSdef, inner_sub_left, real_inner_smul_left]
  have habs (v : E) : |⟪S v, v⟫_ℝ| ≤ ‖v‖ ^ 2 := by
    rw [hinner, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [hup v]
    · linarith [hlow v]
  have hU := Chebyshev.norm_aeval_U_le (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hSsymm)
    fun t ht ↦ by
      simpa only [Set.mem_Icc, Set.mem_ofPred_eq, RCLike.re_to_real] using
        And.intro (S.spectrum_subset_le_re_of_le_re_inner
          (fun v ↦ by simpa using (abs_le.1 (habs v)).1) ht)
          (S.spectrum_subset_re_le_of_re_inner_le
            (fun v ↦ by simpa using (abs_le.1 (habs v)).2) ht)
  have h₁ := (aeval S (Chebyshev.U ℝ k)).le_of_opNorm_le (hU k) (x₀ - xstar)
  have h₂ := (aeval S (Chebyshev.U ℝ (k - 1))).le_of_opNorm_le (hU (k - 1)) (x₀ - xstar)
  rw [heavyBall_sub_eq hf hS, norm_smul, Real.norm_of_nonneg (by positivity)]
  push_cast at h₁ h₂
  rw [abs_of_nonneg (by positivity)] at h₁
  rw [sub_add_cancel, abs_of_nonneg (by positivity)] at h₂
  calc q ^ k * ‖_ - q • _‖
      ≤ q ^ k * ((k + 1) * ‖x₀ - xstar‖ + q * (k * ‖x₀ - xstar‖)) := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hq]
        gcongr
    _ = ((1 + q) * k + 1) * q ^ k * ‖x₀ - xstar‖ := by ring

/-- **Convergence rate of the heavy-ball method on quadratic functions** (Polyak). Let `f` be the
quadratic function `x ↦ ⟪A x, x⟫ / 2 - ⟪b, x⟫` of a symmetric operator `A` with
`μ ‖v‖² ≤ ⟪A v, v⟫ ≤ K ‖v‖²` and `0 < μ`, and let `A x⋆ = b`. With step size `4 / (√K + √μ)²` and
momentum `q²`, where `q = (√K - √μ) / (√K + √μ)`, the error after `k` steps is at most
`2 (k + 1) q ^ k ‖x₀ - x⋆‖`. -/
theorem heavyBall_quadratic_rate (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hμ : 0 < μ)
    (hlow : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ) (hup : ∀ v, ⟪A v, v⟫_ℝ ≤ K * ‖v‖ ^ 2)
    (hstar : A xstar = b) (x₀ : E) (k : ℕ) :
    ‖heavyBall (fun x ↦ ⟪A x, x⟫_ℝ / 2 - ⟪b, x⟫_ℝ) (4 / (√K + √μ) ^ 2)
        (((√K - √μ) / (√K + √μ)) ^ 2) x₀ k - xstar‖ ≤
      2 * (k + 1) * ((√K - √μ) / (√K + √μ)) ^ k * ‖x₀ - xstar‖ := by
  obtain _ | _ := subsingleton_or_nontrivial E
  · simp [Subsingleton.elim _ (0 : E)]
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hμK : μ ≤ K := le_of_mul_le_mul_right ((hlow v).trans (hup v)) (by positivity)
  have hm : 0 < √μ := Real.sqrt_pos.2 hμ
  have hmM : √μ ≤ √K := Real.sqrt_le_sqrt hμK
  have hM : 0 < √K := hm.trans_le hmM
  have hq₀ : 0 ≤ (√K - √μ) / (√K + √μ) := div_nonneg (sub_nonneg.2 hmM) (by positivity)
  have hq₁ : (√K - √μ) / (√K + √μ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  -- The parameters are chosen so that `α μ = (1 - q)²` and `α K = (1 + q)²`.
  have hlow' : (1 - (√K - √μ) / (√K + √μ)) ^ 2 = 4 / (√K + √μ) ^ 2 * μ := by
    rw [one_sub_div (by positivity), div_pow, div_mul_eq_mul_div]
    linear_combination 4 / (√K + √μ) ^ 2 * Real.sq_sqrt hμ.le
  have hup' : (1 + (√K - √μ) / (√K + √μ)) ^ 2 = 4 / (√K + √μ) ^ 2 * K := by
    rw [one_add_div (by positivity), div_pow, div_mul_eq_mul_div]
    linear_combination 4 / (√K + √μ) ^ 2 * Real.sq_sqrt (hμ.le.trans hμK)
  refine (norm_heavyBall_sub_le hA hq₀ (fun w ↦ ?_) (fun w ↦ ?_) hstar x₀ k).trans ?_
  · rw [hlow', mul_assoc]
    gcongr
    exact hlow w
  · rw [hup', mul_assoc]
    gcongr
    exact hup w
  · gcongr
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- When the gradient is scalar multiplication about `xstar` and the characteristic polynomial
has a double root `q`, the error is an explicit multiple of the initial error. A negative `q`
covers the upper spectral endpoint of Polyak's parameters. -/
theorem heavyBall_sub_eq_of_gradient_eq_smul (hf : ∀ x, ∇ f x = K • (x - xstar))
    (hstep : α * K = (1 - q) ^ 2) (x₀ : E) (k : ℕ) :
    heavyBall f α (q ^ 2) x₀ k - xstar =
      (((1 - q) * k + 1) * q ^ k) • (x₀ - xstar) := by
  let D : E →L[ℝ] E := K • 1
  have hg : ∀ x, ∇ f x = D x - D xstar := fun x ↦ by simp [hf, D, smul_sub]
  have hS (v : E) : (2 * q) • (1 : E →L[ℝ] E) v = (1 + q ^ 2) • v - α • D v := by
    simp only [D, smul_apply, one_apply_eq_self, smul_smul, hstep]
    module
  have hU (n : ℤ) (x : E) :
      aeval (1 : E →L[ℝ] E) (Chebyshev.U ℝ n) x = ((n : ℝ) + 1) • x := by
    simpa [Chebyshev.U_eval_one, Algebra.algebraMap_eq_smul_one] using
      DFunLike.congr_fun (aeval_algebraMap_apply_eq_algebraMap_eval (A := E →L[ℝ] E)
        (1 : ℝ) (Chebyshev.U ℝ n)) x
  rw [heavyBall_sub_eq hg hS, hU, hU]
  push_cast
  module

variable (E) in
/-- **Sharpness of the heavy-ball error bound.** In every nontrivial real Hilbert space
a single quadratic attains the bound of `norm_heavyBall_sub_le` at every iteration with
Polyak's parameters. Its Hessian is `K` times the identity. -/
theorem exists_heavyBall_error_eq [Nontrivial E] (hK : 0 < K) (hμK : μ ≤ K) :
    ∃ (A : E →L[ℝ] E) (b xstar x₀ : E), (A : E →ₗ[ℝ] E).IsSymmetric ∧
      (∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) ∧
      A xstar = b ∧ x₀ ≠ xstar ∧
      let q := (√K - √μ) / (√K + √μ)
      ∀ k : ℕ, ‖heavyBall (fun x ↦ ⟪A x, x⟫_ℝ / 2 - ⟪b, x⟫_ℝ)
        (4 / (√K + √μ) ^ 2) (q ^ 2) x₀ k - xstar‖ =
        ((1 + q) * k + 1) * q ^ k * ‖x₀ - xstar‖ := by
  let A : E →L[ℝ] E := K • 1
  have hA : (A : E →ₗ[ℝ] E).IsSymmetric := by
    simp only [A, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one]
    exact LinearMap.IsSymmetric.one.smul (conj_trivial K)
  obtain ⟨x₀, hx⟩ := exists_ne (0 : E)
  refine ⟨A, 0, 0, x₀, hA, fun v ↦ ?_, map_zero A, hx, ?_⟩
  · simpa [A, real_inner_smul_left, real_inner_self_eq_norm_sq] using
      mul_le_mul_of_nonneg_right hμK (sq_nonneg ‖v‖)
  let q := (√K - √μ) / (√K + √μ)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hμK)) (by positivity)
  have hs : 4 / (√K + √μ) ^ 2 * K = (1 - -q) ^ 2 := by
    dsimp [q]
    field_simp
    nlinarith [Real.sq_sqrt hK.le]
  have hf (x : E) : ∇ (fun y ↦ ⟪A y, y⟫_ℝ / 2 - ⟪(0 : E), y⟫_ℝ) x = K • (x - (0 : E)) := by
    rw [hA.gradient_inner_apply_self_div_two_sub_inner]
    simp [A]
  dsimp only
  intro k
  have he := heavyBall_sub_eq_of_gradient_eq_smul hf hs x₀ k
  rw [neg_sq, sub_neg_eq_add] at he
  rw [he, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hq,
    abs_of_nonneg (by positivity)]

/-- A dimension-independent bound of the form `C (k + 1) r ^ k` on the relative heavy-ball
error requires `r ≥ (√K - √μ) / (√K + √μ)`. In fact, a bound in one nontrivial space suffices. -/
theorem le_of_heavyBall_quadratic_bound [Nontrivial E] {r c : ℝ} (hr : 0 ≤ r)
    (bound : ∀ (A : E →L[ℝ] E) (b xstar x₀ : E), (A : E →ₗ[ℝ] E).IsSymmetric →
      (∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫_ℝ ∧ ⟪A v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) →
      A xstar = b → ∀ k : ℕ,
        ‖heavyBall (fun x ↦ ⟪A x, x⟫_ℝ / 2 - ⟪b, x⟫_ℝ)
          (4 / (√K + √μ) ^ 2) (((√K - √μ) / (√K + √μ)) ^ 2) x₀ k - xstar‖ ≤
        c * (k + 1) * r ^ k * ‖x₀ - xstar‖) :
    (√K - √μ) / (√K + √μ) ≤ r := by
  by_contra! h
  let q := (√K - √μ) / (√K + √μ)
  have hq : 0 < q := hr.trans_lt h
  have hs : √μ < √K := by
    by_contra! hle
    exact hq.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by positivity))
  have hK : 0 < K := Real.sqrt_pos.mp ((Real.sqrt_nonneg μ).trans_lt hs)
  have hμK := le_of_not_gt (fun hlt : K < μ ↦ hs.not_ge (Real.sqrt_le_sqrt hlt.le))
  obtain ⟨A, b, z, x, hA, hspec, hz, hx, he⟩ := exists_heavyBall_error_eq E hK hμK
  have hle (k : ℕ) : q ^ k ≤ c * r ^ k := by
    have hk := bound A b z x hA hspec hz k
    rw [he k] at hk
    apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) + 1 by positivity)
    calc
      _ ≤ ((1 + q) * k + 1) * q ^ k := by gcongr; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      _ ≤ c * (k + 1) * r ^ k := le_of_mul_le_mul_right hk (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
      _ = _ := by ring
  have hc : 0 < c := zero_lt_one.trans_le (by simpa using hle 0)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hc) ((div_lt_one hq).mpr h)
  rw [div_pow, div_lt_iff₀ (pow_pos hq _), ← div_eq_inv_mul, lt_div_iff₀ hc] at hk
  exact (hle k).not_gt (by rwa [mul_comm] at hk)

end TauCeti
