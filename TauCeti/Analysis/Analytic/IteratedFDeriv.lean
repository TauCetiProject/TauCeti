/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Canonical Taylor series of analytic functions via `iteratedFDeriv`

If `f : E → F` into a complete normed space admits a formal multilinear series `p` on `eball x r`
(within a set `s` of unique differentiability containing `x`), Mathlib's
`HasFPowerSeriesWithinOnBall.iteratedFDerivWithin_eq_sum_of_completeSpace` expresses its `n`-th
iterated Fréchet derivative at `x` as the symmetrization
`v ↦ ∑ σ : Perm (Fin n), p n (v ∘ σ)`.

Over `ℝ` or `ℂ` (`[RCLike 𝕜]`), where `‖(n ! : 𝕜)‖ = n !`, the triangle inequality and invariance
of `∏ i, ‖v i‖` under permutations imply `‖(n ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 n f s x‖ ≤ ‖p n‖`
for every `n`, so Mathlib's `FormalMultilinearSeries.radius_le_of_le` shows that the canonical
symmetric Taylor series `n ↦ (n ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 n f s x` has convergence radius
at least `p.radius` (and hence at least `r`) and agrees with `p` on every diagonal `(y, …, y)`.
This fails over non-Archimedean fields, where `‖(n ! : 𝕜)⁻¹‖` grows exponentially in `n`.

Over any nontrivially normed field, the symmetrization still bounds the `n`-th iterated derivative
at `x` by `n ! * ‖p n‖`. Since `‖p n‖ * ρ ^ n` is bounded for `ρ` below the radius, this gives the
Cauchy estimates `‖iteratedFDeriv 𝕜 n f x‖ ≤ n ! * C / ρ ^ n` at every point of analyticity: the
derivatives of an analytic function grow at most factorially times geometrically.

## Main declarations

* `HasFPowerSeriesAt.factorial_smul_coeff`: `n! • p.coeff n = iteratedDeriv n f a` for a
  one-variable power series into a complete space over any nontrivially normed field.
* `HasFPowerSeriesWithinOnBall.inv_factorial_smul_iteratedFDerivWithin`: passing from any formal
  multilinear series on `eball x r` within `s` to the canonical symmetric Taylor series
  `n ↦ (n ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 n f s x` without shrinking the radius.
* `HasFPowerSeriesOnBall.inv_factorial_smul_iteratedFDeriv`: the unconditional ball version for
  `n ↦ (n ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 n f x`.
* `HasFPowerSeriesOnBall.norm_iteratedFDeriv_le`: over any nontrivially normed field,
  `‖iteratedFDeriv 𝕜 n f x‖ ≤ n ! * ‖p n‖`.
* `AnalyticAt.exists_norm_iteratedFDeriv_le`: the Cauchy estimates
  `‖iteratedFDeriv 𝕜 n f x‖ ≤ n ! * C / ρ ^ n` at a point of analyticity.
-/

public section

open scoped ENNReal Nat

/-- The `n`-th coefficient of a power series at `a`, multiplied by `n!`, is the `n`-th
iterated derivative of the function at `a`. -/
theorem HasFPowerSeriesAt.factorial_smul_coeff
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {f : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 E} {a : 𝕜}
    (hp : HasFPowerSeriesAt f p a) (n : ℕ) :
    n.factorial • p.coeff n = iteratedDeriv n f a := by
  obtain ⟨r, hr⟩ := hp
  simpa only [FormalMultilinearSeries.coeff, Pi.one_def, iteratedDeriv_eq_iteratedFDeriv] using
    hr.factorial_smul 1 n

section NontriviallyNormedField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {x : E} {r : ℝ≥0∞}

/-- If `f` has the power series `p` on a ball around `x`, its `n`-th iterated derivative at `x` has
norm at most `n ! * ‖p n‖`: it is the sum of the `n !` permuted copies of `p n`. -/
theorem HasFPowerSeriesOnBall.norm_iteratedFDeriv_le (hp : HasFPowerSeriesOnBall f p x r)
    (n : ℕ) : ‖iteratedFDeriv 𝕜 n f x‖ ≤ n ! * ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace]
  calc ‖∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i))‖
      ≤ ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
        refine norm_sum_le_of_le _ fun σ _ ↦ ?_
        rw [← Fintype.prod_equiv σ (fun i ↦ ‖v (σ i)‖) (fun i ↦ ‖v i‖) (fun _ ↦ rfl)]
        exact (p n).le_opNorm _
    _ = n ! * ‖p n‖ * ∏ i, ‖v i‖ := by simp [Fintype.card_perm, mul_assoc]

/-- **Cauchy estimates at a point of analyticity.** Into a complete space, the iterated
derivatives of a function analytic at `x` grow at most like `n ! * C / ρ ^ n` for some `C` and
some `ρ > 0`. -/
theorem AnalyticAt.exists_norm_iteratedFDeriv_le (hf : AnalyticAt 𝕜 f x) :
    ∃ C ρ : ℝ, 0 < ρ ∧ ∀ n : ℕ, ‖iteratedFDeriv 𝕜 n f x‖ ≤ n ! * C / ρ ^ n := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast ENNReal.coe_pos.1 hρ0
  refine ⟨C, ρ, hρ, fun n ↦ ?_⟩
  rw [le_div_iff₀ (pow_pos hρ n)]
  calc ‖iteratedFDeriv 𝕜 n f x‖ * ρ ^ n ≤ n ! * ‖p n‖ * ρ ^ n := by
        gcongr
        exact hp.norm_iteratedFDeriv_le n
    _ = n ! * (‖p n‖ * ρ ^ n) := mul_assoc _ _ _
    _ ≤ n ! * C := by gcongr; exact hC n

end NontriviallyNormedField

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : E → F} {p : FormalMultilinearSeries 𝕜 E F} {s : Set E} {x : E} {r : ℝ≥0∞}

/-- Over `ℝ` or `ℂ` and into a complete space, any formal multilinear series `p` representing `f`
on `eball x r` within a set `s` of unique differentiability containing `x` can be replaced, with
no loss of radius, by the canonical symmetric Taylor series
`n ↦ (n ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 n f s x`. -/
theorem HasFPowerSeriesWithinOnBall.inv_factorial_smul_iteratedFDerivWithin
    (hp : HasFPowerSeriesWithinOnBall f p s x r) (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) :
    HasFPowerSeriesWithinOnBall f
      (fun n ↦ (n ! : 𝕜)⁻¹ • iteratedFDerivWithin 𝕜 n f s x) s x r where
  r_le := by
    refine hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le fun n ↦ ?_)
    refine ContinuousMultilinearMap.opNorm_le_bound (ContinuousMultilinearMap.opNorm_nonneg _)
      fun v ↦ ?_
    rw [smul_apply, hp.iteratedFDerivWithin_eq_sum_of_completeSpace hs hx]
    simp only [norm_smul, norm_inv, RCLike.norm_natCast]
    calc (n ! : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin n), p n (fun i ↦ v (σ i))‖
      _ ≤ (n ! : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖p n (fun i ↦ v (σ i))‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (n ! : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v (σ i)‖ := by
          gcongr
          exact (p n).le_opNorm _
      _ = (n ! : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
          congr 1
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Fintype.prod_equiv σ _ (fun i ↦ ‖v i‖) (fun _ ↦ rfl)]
      _ = ‖p n‖ * ∏ i, ‖v i‖ := by
          simp [Fintype.card_perm, ← mul_assoc, Nat.factorial_ne_zero]
  r_pos := hp.r_pos
  hasSum {y} hys hy := by
    convert hp.hasSum hys hy using 1
    ext n
    rw [smul_apply, hp.iteratedFDerivWithin_eq_sum_of_completeSpace hs hx]
    simp [Fintype.card_perm, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, Nat.factorial_ne_zero]

/-- Over `ℝ` or `ℂ` and into a complete space, any formal multilinear series `p` representing `f`
on `eball x r` can be replaced, with no loss of radius, by the canonical symmetric Taylor series
`n ↦ (n ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 n f x`. -/
theorem HasFPowerSeriesOnBall.inv_factorial_smul_iteratedFDeriv
    (hp : HasFPowerSeriesOnBall f p x r) :
    HasFPowerSeriesOnBall f (fun n ↦ (n ! : 𝕜)⁻¹ • iteratedFDeriv 𝕜 n f x) x r :=
  hasFPowerSeriesWithinOnBall_univ.1 <| by
    simpa only [← iteratedFDerivWithin_univ] using
      hp.hasFPowerSeriesWithinOnBall.inv_factorial_smul_iteratedFDerivWithin
        uniqueDiffOn_univ (Set.mem_univ x)
