/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Analytic.IteratedFDeriv
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Kovalevskaya's example

The Cauchy–Kovalevskaya theorem gives analytic solutions to analytic Cauchy problems whose initial
hypersurface is noncharacteristic. Kovalevskaya's example shows that this hypothesis cannot be
dropped: the line `{t = 0}` is characteristic for the heat operator `∂ₜ - ∂ₓ²`, and the heat
equation `∂ₜu = ∂ₓ²u` with the analytic initial value `u(0, x) = 1 / (1 - x)` has no solution that
is real-analytic at the origin.

If `u` were such a solution, differentiating the equation and exchanging the order of
differentiation would give `∂ₜᵏu = ∂ₓ²ᵏu` near the origin, so `∂ₜᵏu(0, 0) = (2k)!`, the `2k`-th
derivative of `1 / (1 - x)` at `0`. The Taylor coefficients `(2k)! / k! ≥ k!` of `t ↦ u(t, 0)` then
grow faster than any geometric sequence, which the Cauchy estimates
`AnalyticAt.exists_norm_iteratedFDeriv_le` forbid. The first step only uses that `u` is `C^{2k}`
near the point.

## Main declarations

* `ContDiffAt.iteratedFDeriv_apply_diag_eq_of_heat`: if `u` is `C^{2k}` at `p` (over `ℝ` or `ℂ`)
  and satisfies `∂ᵥu = ∂_w²u` near `p`, then `∂ᵥᵏu(p) = ∂_w²ᵏu(p)`.
* `TauCeti.not_exists_analyticAt_heat`: Kovalevskaya's example.

## References

* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton University
  Press, 1995, Chapter 1.
* S. Kowalevsky, *Zur Theorie der partiellen Differentialgleichungen*, J. Reine Angew. Math. 80
  (1875), 1–32.
-/

public section

open Filter Topology
open scoped Nat ContDiff

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Near a point `p` around which `u` is `C^N` and satisfies the heat equation `∂ᵥu = ∂_w²u`,
the iterated directional derivatives `∂ᵥʲu` and `∂_w²ʲu` agree whenever
`minSmoothness 𝕜 (2j) ≤ N`. -/
private theorem eventuallyEq_iteratedFDerivAlong_replicate_of_heat {u : E → F} {p v w : E}
    {N : ℕ∞ω} (hsmooth : ∀ᶠ q in 𝓝 p, ContDiffAt 𝕜 N u q)
    (heq : ∀ᶠ q in 𝓝 p, fderiv 𝕜 u q v = iteratedFDeriv 𝕜 2 u q ![w, w]) (j : ℕ)
    (hj : minSmoothness 𝕜 (2 * j : ℕ) ≤ N) :
    iteratedFDerivAlong 𝕜 (List.replicate j v) u =ᶠ[𝓝 p]
      iteratedFDerivAlong 𝕜 (List.replicate (2 * j) w) u := by
  induction j with
  | zero => exact EventuallyEq.rfl
  | succ j ih =>
    have hle {i : ℕ} (hi : i ≤ 2 * (j + 1)) : minSmoothness 𝕜 i ≤ N :=
      (minSmoothness_monotone (by exact_mod_cast hi)).trans hj
    -- Near `p`, `∂ᵥʲ⁺¹u = ∂ᵥ∂_w²ʲu = ∂_w²ʲ∂ᵥu = ∂_w²ʲ∂_w²u`, where the middle step is the
    -- symmetry of the derivatives of order `2j + 1`.
    have hperm : iteratedFDerivAlong 𝕜 (v :: List.replicate (2 * j) w) u =ᶠ[𝓝 p]
        iteratedFDerivAlong 𝕜 (List.replicate (2 * j) w ++ [v]) u := by
      filter_upwards [hsmooth] with q hq
      refine (List.perm_append_singleton _ _).symm.iteratedFDerivAlong_eq_of_contDiffAt hq ?_
      simpa only [List.length_cons, List.length_replicate] using hle (by omega)
    -- The heat equation, written with iterated directional derivatives.
    have heq' : iteratedFDerivAlong 𝕜 [v] u =ᶠ[𝓝 p] iteratedFDerivAlong 𝕜 [w, w] u := by
      filter_upwards [heq, hsmooth] with q hq hqs
      rw [iteratedFDerivAlong_cons_apply, iteratedFDerivAlong_nil, hq,
        ← hqs.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
          (le_minSmoothness.trans (hle (i := 2) (by omega)))]
      simp
    calc iteratedFDerivAlong 𝕜 (List.replicate (j + 1) v) u
        = iteratedFDerivAlong 𝕜 [v] (iteratedFDerivAlong 𝕜 (List.replicate j v) u) := by
          rw [← iteratedFDerivAlong_append, List.singleton_append, List.replicate_succ]
      _ =ᶠ[𝓝 p] iteratedFDerivAlong 𝕜 [v] (iteratedFDerivAlong 𝕜 (List.replicate (2 * j) w) u) :=
          (ih (hle (by omega))).iteratedFDerivAlong [v]
      _ =ᶠ[𝓝 p] iteratedFDerivAlong 𝕜 (List.replicate (2 * j) w ++ [v]) u := by
          rw [← iteratedFDerivAlong_append, List.singleton_append]
          exact hperm
      _ =ᶠ[𝓝 p] iteratedFDerivAlong 𝕜 (List.replicate (2 * j) w)
          (iteratedFDerivAlong 𝕜 [w, w] u) := by
          rw [iteratedFDerivAlong_append]
          exact heq'.iteratedFDerivAlong _
      _ = iteratedFDerivAlong 𝕜 (List.replicate (2 * (j + 1)) w) u := by
          rw [show 2 * (j + 1) = 2 * j + 2 by ring, List.replicate_add,
            iteratedFDerivAlong_append]
          rfl

/-- If `u` is `C^{2k}` at `p` (analytic when `𝕜` is neither `ℝ` nor `ℂ`) and satisfies the heat
equation `∂ᵥu = ∂_w²u` near `p`, then its `k`-th derivative in the direction `v` equals its
`2k`-th derivative in the direction `w` at `p`: `∂ᵥᵏu(p) = ∂_w²ᵏu(p)`. -/
theorem _root_.ContDiffAt.iteratedFDeriv_apply_diag_eq_of_heat {u : E → F} {p v w : E}
    {n : ℕ∞ω} {k : ℕ} (hu : ContDiffAt 𝕜 n u p) (hk : minSmoothness 𝕜 (2 * k) ≤ n)
    (heq : ∀ᶠ q in 𝓝 p, fderiv 𝕜 u q v = iteratedFDeriv 𝕜 2 u q ![w, w]) :
    iteratedFDeriv 𝕜 k u p (fun _ ↦ v) = iteratedFDeriv 𝕜 (2 * k) u p (fun _ ↦ w) := by
  have hk' : minSmoothness 𝕜 (2 * k : ℕ) ≤ n := by exact_mod_cast hk
  obtain ⟨N, hN, hNn, hN_ne⟩ := exist_minSmoothness_le_ne_infty hk'
  have hle {i : ℕ} (hi : i ≤ 2 * k) : (i : ℕ∞ω) ≤ n :=
    le_minSmoothness.trans ((minSmoothness_monotone (by exact_mod_cast hi)).trans hk')
  rw [← hu.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hle (by omega)),
    ← hu.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hle le_rfl), List.ofFn_const,
    List.ofFn_const]
  exact (eventuallyEq_iteratedFDerivAlong_replicate_of_heat
    ((hu.of_le hNn).eventually hN_ne) heq k hN).eq_of_nhds

/-- **Kovalevskaya's example.** The heat equation `∂ₜu = ∂ₓ²u` with the initial value
`u(0, x) = 1 / (1 - x)` has no solution that is real-analytic at the origin. -/
theorem not_exists_analyticAt_heat :
    ¬ ∃ u : ℝ × ℝ → ℝ, AnalyticAt ℝ u (0, 0) ∧ (∀ᶠ x in 𝓝 (0 : ℝ), u (0, x) = 1 / (1 - x)) ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)),
        fderiv ℝ u p (1, 0) = iteratedFDeriv ℝ 2 u p ![(0, 1), (0, 1)] := by
  rintro ⟨u, hu, hdata, heq⟩
  -- The derivatives of `u` in the space direction at the origin are those of the data
  -- `1 / (1 - x) = (-1 * x + 1)⁻¹`, whose `j`-th derivative at `0` is `j!`.
  have hspace (j : ℕ) : iteratedFDeriv ℝ j u (0, 0) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) = j ! := by
    have hinv : (fun x : ℝ ↦ 1 / (1 - x)) = fun x ↦ (-1 * x + 1)⁻¹ := by
      funext x
      rw [one_div, neg_one_mul, neg_add_eq_sub]
    have h := ContDiffAt.iteratedDeriv_comp_add_smul (n := j) (x := ((0 : ℝ), (0 : ℝ)))
      (t := (0 : ℝ)) (y := ((0 : ℝ), (1 : ℝ))) (by simpa using hu.contDiffAt)
    simp only [zero_smul, add_zero, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
      Prod.mk_add_mk, zero_add] at h
    rw [← h, Filter.EventuallyEq.iteratedDeriv_eq j hdata, iteratedDeriv_eq_iterate, hinv,
      iter_deriv_inv_linear]
    simp [mul_right_comm _ (j ! : ℝ), ← mul_pow]
  -- Hence `∂ₜᵏu(0, 0) = (2k)!`.
  have htime (k : ℕ) : iteratedFDeriv ℝ k u (0, 0) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) = (2 * k) ! := by
    rw [hu.contDiffAt.iteratedFDeriv_apply_diag_eq_of_heat (n := ω) le_top heq, hspace]
  -- The Cauchy estimates give `(2k)! ≤ k! C / ρᵏ`, so `k! ρᵏ ≤ C` for every `k`.
  obtain ⟨C, ρ, hρ, hC⟩ := hu.exists_norm_iteratedFDeriv_le
  have hbound (k : ℕ) : (k ! : ℝ) * ρ ^ k ≤ C := by
    have h1 : ((2 * k) ! : ℝ) ≤ k ! * C / ρ ^ k := by
      have h := (iteratedFDeriv ℝ k u (0, 0)).le_opNorm (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
      simp only [htime, Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one,
        Finset.prod_const_one, mul_one, Real.norm_natCast] at h
      exact h.trans (hC k)
    have h2 : (k ! : ℝ) * k ! ≤ (2 * k) ! := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (by simpa [two_mul] using Nat.factorial_mul_factorial_dvd_factorial_add k k)
    have hk : (0 : ℝ) < k ! := mod_cast k.factorial_pos
    rw [le_div_iff₀ (pow_pos hρ k)] at h1
    nlinarith [pow_pos hρ k]
  -- This contradicts `ρ⁻¹ ^ k / k! → 0`.
  have hC1 : 0 < C := zero_lt_one.trans_le (by simpa using hbound 0)
  obtain ⟨k, hk⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ρ⁻¹).eventually
    (gt_mem_nhds (inv_pos.2 hC1))).exists
  have hle : C⁻¹ ≤ ρ⁻¹ ^ k / k ! := by
    rw [inv_pow, div_eq_mul_inv, ← mul_inv, mul_comm]
    exact inv_anti₀ (by positivity) (hbound k)
  exact (hk.trans_le hle).false

end TauCeti
