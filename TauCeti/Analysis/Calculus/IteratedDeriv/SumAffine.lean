/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Sums of functions of `t + b i * s` which separate the variables

Let `Q i` be finitely many functions of one variable with
`∑ i, Q i (t + b i * s) = w₁ t + w₂ s` for all `(t, s)` near the origin. If `N` exceeds the number
of distinct nonzero slopes `b i` and the `Q i` are `C^N` at `0`, then for every slope `c ≠ 0` the
`N`-th derivative of `∑ i with b i = c, Q i` vanishes near `0`. In particular, over `ℝ`
or `ℂ`, if the slopes are nonzero and pairwise distinct, every `Q i` is a polynomial near `0`.

This is the functional equation for the logarithms of characteristic functions which occurs in the
proof of the Darmois–Skitovich theorem on independent linear forms. Nothing is assumed about `w₁`
and `w₂`.

For `1 ≤ j < N`, taking `j` derivatives in `s` at `s = 0` shows that the `j`-th derivative of
`∑ i, b i ^ j • Q i` is constant near `0`, so its `N`-th derivative vanishes there. By
`TauCeti.sum_filter_eq_zero_of_forall_sum_pow_smul_eq_zero` these relations give the claim.

## Main results

* `TauCeti.iteratedDeriv_sum_eventuallyEq_zero_of_sum_add_mul_eq_add`: the vanishing of the
  `N`-th derivative.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995, §5.3.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι]

/-- If `∑ i, Q i (t + b i * s) = w₁ t + w₂ s` near the origin, then for `1 ≤ j < N` the `N`-th
derivative of `∑ i, b i ^ j • Q i` vanishes near `0`. -/
private lemma eventually_sum_pow_smul_iteratedDeriv_eq_zero {b : ι → 𝕜} {Q : ι → 𝕜 → E}
    {w₁ w₂ : 𝕜 → E} {N : ℕ} (hQ : ∀ i, ContDiffAt 𝕜 N (Q i) 0)
    (h : ∀ᶠ p : 𝕜 × 𝕜 in 𝓝 (0, 0), ∑ i, Q i (p.1 + b i * p.2) = w₁ p.1 + w₂ p.2)
    {j : ℕ} (hj : 1 ≤ j) (hjN : j < N) :
    ∀ᶠ t in 𝓝 0, ∑ i, b i ^ j • iteratedDeriv N (Q i) t = 0 := by
  have hsmooth : ∀ᶠ t in 𝓝 0, ∀ i, ContDiffAt 𝕜 N (Q i) t :=
    eventually_all.2 fun i ↦ (hQ i).eventually (by simp)
  have hsum {m : ℕ} (hm : m ≤ N) {t : 𝕜} (ht : ∀ i, ContDiffAt 𝕜 N (Q i) t) :
      iteratedDeriv m (∑ i, b i ^ j • Q i) t = ∑ i, b i ^ j • iteratedDeriv m (Q i) t := by
    have hsm (i : ι) : ContDiffAt 𝕜 m (b i ^ j • Q i) t :=
      ((ht i).of_le (by exact_mod_cast hm)).const_smul _
    rw [iteratedDeriv_sum fun i _ ↦ hsm i]
    simp_rw [iteratedDeriv_const_smul_field]
  -- Differentiate `j` times in `s` at `s = 0`.
  have hconst : iteratedDeriv j (∑ i, b i ^ j • Q i) =ᶠ[𝓝 0] fun _ ↦ iteratedDeriv j w₂ 0 := by
    filter_upwards [h.curry_nhds, hsmooth] with t ht hsm
    have hcomp (i : ι) : iteratedDeriv j (fun s ↦ Q i (t + b i * s)) 0 =
        b i ^ j • iteratedDeriv j (Q i) t := by
      rw [iteratedDeriv_comp_mul_left j (b i) (fun u ↦ Q i (t + u)), iteratedDeriv_comp_const_add]
      simp
    have hd : iteratedDeriv j (fun s ↦ ∑ i, Q i (t + b i * s)) 0 = iteratedDeriv j w₂ 0 :=
      (EventuallyEq.iteratedDeriv_eq j ht).trans (iteratedDeriv_const_add hj _)
    rw [hsum hjN.le hsm, ← hd, iteratedDeriv_fun_sum fun i _ ↦ ?_]
    · simp_rw [hcomp]
    · have hi : ContDiffAt 𝕜 j (Q i) (t + b i * 0) := by
        simpa using (hsm i).of_le (by exact_mod_cast hjN.le)
      exact hi.comp (0 : 𝕜) (by fun_prop)
  -- Differentiate `N - j` more times in `t`.
  filter_upwards [hconst.iteratedDeriv (N - j), hsmooth] with t ht hsm
  rw [iteratedDeriv_iteratedDeriv, Nat.sub_add_cancel hjN.le, hsum le_rfl hsm,
    iteratedDeriv_const, ite_eq_right (Nat.sub_ne_zero_of_lt hjN)] at ht
  exact ht

/-- Let `∑ i, Q i (t + b i * s) = w₁ t + w₂ s` for `(t, s)` near the origin, where the `Q i` are
`C^N` at `0` and `N` exceeds the number of distinct nonzero slopes `b i`. Then, for every `c ≠ 0`,
the `N`-th derivative of the sum of the `Q i` with slope `c` vanishes near `0`. -/
theorem iteratedDeriv_sum_eventuallyEq_zero_of_sum_add_mul_eq_add [DecidableEq 𝕜] {b : ι → 𝕜}
    {Q : ι → 𝕜 → E} {w₁ w₂ : 𝕜 → E} {N : ℕ} (hN : #((univ.image b).erase 0) < N)
    (hQ : ∀ i, ContDiffAt 𝕜 N (Q i) 0)
    (h : ∀ᶠ p : 𝕜 × 𝕜 in 𝓝 (0, 0), ∑ i, Q i (p.1 + b i * p.2) = w₁ p.1 + w₂ p.2)
    {c : 𝕜} (hc : c ≠ 0) :
    iteratedDeriv N (∑ i with b i = c, Q i) =ᶠ[𝓝 0] 0 := by
  have hall : ∀ᶠ t in 𝓝 0, ∀ j ∈ Ico 1 N, ∑ i, b i ^ j • iteratedDeriv N (Q i) t = 0 :=
    (eventually_all_finset _).2 fun j hj ↦
      eventually_sum_pow_smul_iteratedDeriv_eq_zero hQ h (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
  have hsmooth : ∀ᶠ t in 𝓝 0, ∀ i, ContDiffAt 𝕜 N (Q i) t :=
    eventually_all.2 fun i ↦ (hQ i).eventually (by simp)
  filter_upwards [hall, hsmooth] with t ht hsm
  rw [iteratedDeriv_sum fun i _ ↦ hsm i, Pi.zero_apply]
  exact sum_filter_eq_zero_of_forall_sum_pow_smul_eq_zero hN
    (fun j hj hjN ↦ ht j (mem_Ico.2 ⟨hj, hjN⟩)) hc

end TauCeti
