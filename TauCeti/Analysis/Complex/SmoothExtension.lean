/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Complex.Taylor.CauchyEstimate

/-!
# Uniform smooth extensions of bounded holomorphic maps

A holomorphic map on a ball is only defined there, but many real-variable arguments, such as
integration by parts on the whole space, need a globally smooth function with controlled
derivatives. `TauCeti.exists_contDiff_extension_of_analyticOnNhd_ball` provides one: for
`r < R`, every holomorphic map `f` on `ball 0 R` with `‖f‖ ≤ M` agrees near `closedBall 0 r`
with a `C^N` map `f'` on the whole space whose real derivatives of order at most `N` are bounded
by a constant `D` depending only on `N`, `r`, `R` and `M`.

The extension is `χ • f` for a fixed smooth cutoff `χ` between `closedBall 0 r` and a ball of
intermediate radius (`TauCeti.exists_contDiff_cutoff_closedBall_ball_with_bounds`). The Cauchy
estimates `TauCeti.exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball` bound the complex, hence
the real, derivatives of `f` on the support of `χ` uniformly in `f`, and the Leibniz rule
(`TauCeti.norm_iteratedFDeriv_smul_le_of_uniform_bounds`) bounds those of the product.
-/

public section

open Filter Metric Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

/-- **Uniform smooth extension of bounded holomorphic maps.** For `r < R` and a bound `M`, there is
a constant `D` such that every holomorphic map on `ball 0 R` bounded by `M` agrees near every point
of `closedBall 0 r` with a globally `C^N` map whose real derivatives of order at most `N` are
bounded by `D`. -/
theorem exists_contDiff_extension_of_analyticOnNhd_ball (N : ℕ) {r R : ℝ} (hrR : r < R) (M : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ f : E → F, AnalyticOnNhd ℂ f (ball 0 R) →
      (∀ x ∈ ball 0 R, ‖f x‖ ≤ M) →
      ∃ f' : E → F, ContDiff ℝ N f' ∧ (∀ x ∈ closedBall 0 r, f' =ᶠ[nhds x] f) ∧
        ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j f' x‖ ≤ D := by
  -- Constants: a cutoff `χ` between `closedBall 0 r` and `ball 0 ρ`, with derivative bound `A`,
  -- and Cauchy constants `C j` on `ball 0 ρ ⊆ ball 0 R`, summed into the derivative bound `B`.
  let ρ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  obtain ⟨χ, A, hA, hχ, hs, hχ1, hχb⟩ :=
    exists_contDiff_cutoff_closedBall_ball_with_bounds (E := E) N hrρ
  choose C hC hCb using fun j : ℕ ↦
    exists_norm_iteratedFDeriv_le_of_analyticOnNhd_ball (E := E) (F := F) j (c := 0) hρR
  let B := (∑ j ∈ Finset.range (N + 1), C j) * max 0 M
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun j _ ↦ hC j) (le_max_left ..)
  refine ⟨2 ^ N * A * B, by positivity, fun f hf hM ↦ ?_⟩
  let f' (x : E) := χ x • f x
  have hfn : ContDiffOn ℝ N f (ball 0 R) := fun x hx ↦
    ((hf x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hχn : ContDiff ℝ N χ := hχ.of_le (by simp)
  have hsR : tsupport χ ⊆ ball 0 R := hs.trans (ball_subset_ball hρR.le)
  refine ⟨f', hfn.contDiff_smul_of_tsupport_subset isOpen_ball hχn.contDiffOn hsR, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχ1 x hx] with y hy
    simp [f', hy]
  · intro j hj x
    by_cases hx : x ∈ tsupport χ
    · -- On the support of `χ`, the real derivatives of `f` are restrictions of the complex ones,
      -- which the Cauchy estimates bound by `B`; the Leibniz rule bounds those of `χ • f`.
      have hxR := hsR hx
      have hfb (i : ℕ) (hi : i ≤ N) : ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
        rw [← ((hf x hxR).contDiffAt (n := i)).restrictScalars_iteratedFDeriv (𝕜 := ℝ),
          Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars]
        have hCi : C i ≤ ∑ j ∈ Finset.range (N + 1), C j :=
          Finset.single_le_sum (fun k _ ↦ hC k) (Finset.mem_range.2 (by omega))
        exact (hCb i f M hf hM x (ball_subset_closedBall (hs hx))).trans
          (mul_le_mul_of_nonneg_left (le_max_right 0 M) (hC i) |>.trans
            (mul_le_mul_of_nonneg_right hCi (le_max_left 0 M)))
      exact norm_iteratedFDeriv_smul_le_of_uniform_bounds isOpen_ball hxR hχn.contDiffOn hfn
        (fun i hi ↦ hχb i hi x) hfb j hj
    · -- Off the support of `χ`, the extension vanishes near `x`.
      have h0 : f' =ᶠ[nhds x] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [f', hy]
      rw [(h0.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds, ← Pi.zero_def, iteratedFDeriv_zero,
        Pi.zero_apply, norm_zero]
      positivity

end TauCeti
