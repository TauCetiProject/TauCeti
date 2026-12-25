/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Functions with vanishing iterated derivative

If a function on `ℝ` or `ℂ` is sufficiently differentiable everywhere and its `k`-th iterated
derivative vanishes identically, then it is a polynomial function of degree strictly less than `k`.
By induction on `k`, an antiderivative of a polynomial of degree `< k` gives a polynomial of degree
`< k + 1` whose derivative agrees with that of the function everywhere, so the two differ by a
constant. If the derivative vanishes only near a point, the same induction shows that the function
agrees near that point with its Taylor polynomial of degree `< k`.

## Main results

* `TauCeti.exists_mem_degreeLT_of_iteratedDeriv_eq_zero`: a function whose `k`-th iterated
  derivative vanishes everywhere is a polynomial of degree `< k`.
* `ContDiffAt.eventuallyEq_sum_of_iteratedDeriv_eventuallyEq_zero`: a vector-valued function whose
  `k`-th iterated derivative vanishes near a point is its Taylor polynomial of degree `< k` there.
* `ContDiffAt.exists_mem_degreeLT_eventuallyEq_eval_ofReal`: the same for a scalar-valued
  function of a real variable, with a polynomial over `ℝ` or `ℂ` of degree `< k`.
-/

public section

open Filter Polynomial
open scoped Nat Topology

namespace TauCeti

/-- A function on `ℝ` or `ℂ` whose `k`-th iterated derivative vanishes everywhere, and whose
lower iterated derivatives are differentiable everywhere, is a polynomial function of degree
strictly less than `k`. -/
theorem exists_mem_degreeLT_of_iteratedDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {k : ℕ}
    (hd : ∀ j < k, Differentiable 𝕜 (iteratedDeriv j f))
    (hk : ∀ x, iteratedDeriv k f x = 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, ∀ x, f x = p.eval x := by
  induction k generalizing f with
  | zero =>
    exact ⟨0, Polynomial.mem_degreeLT.mpr (by simp), fun x => by simpa using hk x⟩
  | succ k ih =>
    have hf : Differentiable 𝕜 f := by simpa using hd 0 (Nat.zero_lt_succ k)
    obtain ⟨q, hq, hq_deriv⟩ := ih
      (fun j hj => by simpa only [iteratedDeriv_succ'] using hd (j + 1) (Nat.succ_lt_succ hj))
      (fun x => by simpa only [iteratedDeriv_succ'] using hk x)
    obtain ⟨p, hp_mem, hp_deriv, hp0⟩ := Polynomial.exists_mem_degreeLT_derivative_eq hq (f 0)
    refine ⟨p, hp_mem, fun x => ?_⟩
    have hx : f x - p.eval x = f 0 - p.eval 0 :=
      is_const_of_deriv_eq_zero (hf.sub p.differentiable) (fun y => by
        rw [deriv_sub (hf y) (p.differentiable y), p.deriv, hp_deriv, hq_deriv, sub_self]) x 0
    rwa [hp0, sub_self, sub_eq_zero] at hx

/-- A function of a real or complex variable which is `C^k` at `x` and whose `k`-th iterated
derivative vanishes near `x` agrees near `x` with its Taylor polynomial of degree less than `k`. -/
theorem _root_.ContDiffAt.eventuallyEq_sum_of_iteratedDeriv_eventuallyEq_zero
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {k : ℕ}
    (hf : ContDiffAt 𝕜 k f x) (h : iteratedDeriv k f =ᶠ[𝓝 x] 0) :
    f =ᶠ[𝓝 x] fun y ↦
      ∑ j ∈ Finset.range k, (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x := by
  induction k generalizing f with
  | zero => simpa [EventuallyEq] using h
  | succ k ih =>
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
      (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hf' : ContDiffAt 𝕜 k (deriv f) x := by
      have := (hf.fderiv_right (m := k) (by norm_cast)).clm_apply (contDiffAt_const (c := (1 : 𝕜)))
      simpa only [fderiv_apply_one_eq_deriv] using this
    have hderiv := ih hf' (by simpa only [iteratedDeriv_succ'] using h)
    -- The Taylor polynomial `T` of `f` has the Taylor polynomial of `deriv f` as its derivative.
    set T : 𝕜 → E := fun y ↦
      ∑ j ∈ Finset.range (k + 1), (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x with hT
    have hTd (y : 𝕜) : HasDerivAt T
        (∑ j ∈ Finset.range k, (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j (deriv f) x) y := by
      have h1 : HasDerivAt T (∑ j ∈ Finset.range (k + 1),
          ((j : 𝕜) * (y - x) ^ (j - 1) * 1) • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x) y :=
        HasDerivAt.fun_sum fun j _ ↦ (((hasDerivAt_id y).sub_const x).pow j).smul_const _
      convert h1 using 1
      rw [Finset.sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ((j : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      simp only [smul_smul, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel, mul_one]
      congr 1
      field_simp
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and hderiv)
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (𝕜 := 𝕜) (f := fun y ↦ f y - T y)
      (convex_ball x r).isPreconnected
      (fun z hz ↦ ((hball z hz).1.sub (hTd z).differentiableAt).differentiableWithinAt)
      (fun z hz ↦ by
        rw [deriv_fun_sub (hball z hz).1 (hTd z).differentiableAt, (hTd z).deriv, (hball z hz).2,
          sub_self, Pi.zero_apply]) hy (Metric.mem_ball_self hr)
    have hTx : T x = f x := by
      simp [hT, Finset.sum_range_succ']
    rwa [hTx, sub_self, sub_eq_zero] at hconst

/-- A function of a real variable with values in `𝕜 = ℝ` or `𝕜 = ℂ` which is `C^k` at `x` and whose
`k`-th iterated derivative vanishes near `x` agrees near `x` with a polynomial over `𝕜` of degree
less than `k`. -/
theorem _root_.ContDiffAt.exists_mem_degreeLT_eventuallyEq_eval_ofReal {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {x : ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f x) (h : iteratedDeriv k f =ᶠ[𝓝 x] 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, f =ᶠ[𝓝 x] fun y ↦ p.eval (y : 𝕜) := by
  refine ⟨∑ j ∈ Finset.range k, ((j ! : ℝ)⁻¹ • iteratedDeriv j f x) • (X - C (x : 𝕜)) ^ j,
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 ?_),
    (hf.eventuallyEq_sum_of_iteratedDeriv_eventuallyEq_zero h).trans (.of_forall fun y ↦ ?_)⟩
  · rw [degree_pow, degree_X_sub_C, nsmul_one]
    exact_mod_cast Finset.mem_range.1 hj
  · simp only [eval_finsetSum, smul_eq_C_mul, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← RCLike.ofReal_sub, ← RCLike.ofReal_pow, mul_comm, RCLike.real_smul_eq_coe_mul]

end TauCeti
