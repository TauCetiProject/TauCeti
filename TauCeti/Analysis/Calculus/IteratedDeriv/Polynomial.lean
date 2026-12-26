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
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Iterated derivatives and polynomials

If the `k`-th iterated derivative of a `C^k` function of a real or complex variable vanishes on an
open preconnected set, then the function agrees there with its Taylor polynomial of degree `< k`
at any point of the set. The proof is by induction on `k`: the derivative of the Taylor polynomial
of `f` is the Taylor polynomial of the derivative of `f`, so by induction the two functions have
the same derivative on the set, and they agree at the centre. The whole field and small balls give
the global and the local versions.

## Main results

* `TauCeti.iteratedDeriv_sum_range_pow_sub_smul`: the iterated derivative of a finite sum of
  powers about a centre, with arbitrary vector coefficients.
* `ContDiffOn.eqOn_sum_of_iteratedDeriv_eqOn_zero`: a vector-valued function whose `k`-th iterated
  derivative vanishes on an open preconnected set is its Taylor polynomial of degree `< k` there.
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

/-- Termwise differentiation of a finite sum of powers about `c` with vector coefficients. -/
theorem iteratedDeriv_sum_range_pow_sub_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : ℕ → E) (N j : ℕ) (c q : 𝕜) :
    iteratedDeriv j (fun z ↦ ∑ n ∈ Finset.range N, (z - c) ^ n • a n) q =
      ∑ n ∈ Finset.range N, ((n.descFactorial j : 𝕜) * (q - c) ^ (n - j)) • a n := by
  rw [iteratedDeriv_fun_sum]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [iteratedDeriv_smul_const (by fun_prop)]
    simp only [iteratedDeriv_comp_sub_const j (fun z : 𝕜 ↦ z ^ n) c, iteratedDeriv_pow]
  · intro n _
    fun_prop

/-- Let `f` be a function of a real or complex variable which is `C^k` on an open preconnected set
`s` and whose `k`-th iterated derivative vanishes on `s`. Then `f` agrees on `s` with its Taylor
polynomial of degree less than `k` at any point `x` of `s`. -/
theorem _root_.ContDiffOn.eqOn_sum_of_iteratedDeriv_eqOn_zero
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {s : Set 𝕜}
    {x : 𝕜} {k : ℕ} (hf : ContDiffOn 𝕜 k f s) (hs : IsOpen s) (hs' : IsPreconnected s)
    (h : s.EqOn (iteratedDeriv k f) 0) (hx : x ∈ s) :
    s.EqOn f fun y ↦ ∑ j ∈ Finset.range k, (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x := by
  induction k generalizing f with
  | zero => exact fun y hy ↦ by simpa using h hy
  | succ k ih =>
    have hderiv := ih (hf.deriv_of_isOpen hs (by norm_cast))
      (by simpa only [iteratedDeriv_succ'] using h)
    -- The Taylor polynomial of `f` has the Taylor polynomial of `deriv f` as its derivative.
    have hTd (y : 𝕜) : HasDerivAt
        (fun y ↦ ∑ j ∈ Finset.range (k + 1), (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x)
        (∑ j ∈ Finset.range k, (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j (deriv f) x) y := by
      have h1 (j : ℕ) : HasDerivAt (fun y ↦ (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x)
          (((j : 𝕜) * (y - x) ^ (j - 1) * 1) • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x) y :=
        (((hasDerivAt_id y).sub_const x).pow j).smul_const _
      convert HasDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ ↦ h1 j using 1
      rw [Finset.sum_range_succ']
      simp only [CharP.cast_eq_zero, zero_mul, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : ((j : 𝕜) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      simp only [smul_smul, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, Nat.add_sub_cancel, mul_one]
      congr 1
      field_simp
    refine hs.eqOn_of_deriv_eq hs' (hf.differentiableOn (by simp))
      (fun y _ ↦ (hTd y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hderiv hy).trans (hTd y).deriv.symm) hx ?_
    simp [Finset.sum_range_succ']

/-- A function on `ℝ` or `ℂ` whose `k`-th iterated derivative vanishes everywhere, and whose
lower iterated derivatives are differentiable everywhere, is a polynomial function of degree
strictly less than `k`. -/
theorem exists_mem_degreeLT_of_iteratedDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜} {k : ℕ}
    (hd : ∀ j < k, Differentiable 𝕜 (iteratedDeriv j f))
    (hk : ∀ x, iteratedDeriv k f x = 0) :
    ∃ p ∈ Polynomial.degreeLT 𝕜 k, ∀ x, f x = p.eval x := by
  have hf : ContDiff 𝕜 k f := contDiff_of_differentiable_iteratedDeriv fun m hm ↦ by
    rcases (Nat.cast_le.1 hm).lt_or_eq with hm | rfl
    · exact hd m hm
    · rw [funext hk]
      exact differentiable_const 0
  refine ⟨∑ j ∈ Finset.range k, ((j ! : 𝕜)⁻¹ • iteratedDeriv j f 0) • X ^ j,
    Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Polynomial.mem_degreeLT.2 ?_),
    fun x ↦ ?_⟩
  · rw [degree_X_pow]
    exact_mod_cast Finset.mem_range.1 hj
  · rw [hf.contDiffOn.eqOn_sum_of_iteratedDeriv_eqOn_zero isOpen_univ isPreconnected_univ
      (fun y _ ↦ hk y) (Set.mem_univ 0) (Set.mem_univ x)]
    simp [eval_finsetSum, smul_eq_C_mul, mul_comm]

/-- A function of a real or complex variable which is `C^k` at `x` and whose `k`-th iterated
derivative vanishes near `x` agrees near `x` with its Taylor polynomial of degree less than `k`. -/
theorem _root_.ContDiffAt.eventuallyEq_sum_of_iteratedDeriv_eventuallyEq_zero
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E} {x : 𝕜} {k : ℕ}
    (hf : ContDiffAt 𝕜 k f x) (h : iteratedDeriv k f =ᶠ[𝓝 x] 0) :
    f =ᶠ[𝓝 x] fun y ↦
      ∑ j ∈ Finset.range k, (y - x) ^ j • (j ! : 𝕜)⁻¹ • iteratedDeriv j f x := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hf.eventually (by simp)).and h)
  have hf' : ContDiffOn 𝕜 k f (Metric.ball x r) := fun y hy ↦ (hball y hy).1.contDiffWithinAt
  exact (hf'.eqOn_sum_of_iteratedDeriv_eqOn_zero Metric.isOpen_ball
    (convex_ball x r).isPreconnected (fun y hy ↦ (hball y hy).2)
    (Metric.mem_ball_self hr)).eventuallyEq_of_mem (Metric.ball_mem_nhds x hr)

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
