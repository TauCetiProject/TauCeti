/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Complex.Taylor.GeometricRemainder

/-!
# Taylor coefficients from equispaced samples on a circle

Let `H : ℂ → ℂ` be complex differentiable on the disc `ball c ρ`, with Taylor coefficients
`aₙ = (n!)⁻¹ H⁽ⁿ⁾(c)`, and let `0 ≤ r < ρ`. Sampling `H` at the `N` equispaced points
`c + r e^{2πij/N}`, `j < N`, of the circle of radius `r`, the normalized discrete Fourier transform
`d_k = sampleDFT N (fun θ ↦ H (c + r e^{iθ})) k = N⁻¹ ∑_{j < N} H (c + r e^{2πij/N}) e^{-2πijk/N}`
approximates `aₖ rᵏ`. Since `θ ↦ H (c + r e^{iθ})` has the Fourier coefficients `aₙ rⁿ` for
`n ≥ 0` and `0` for `n < 0`, the aliasing formula `TauCeti.hasSum_sampleDFT_and_norm_sub_le`
becomes, for `0 ≤ k < N`, the one-sided alias sum

`d_k = ∑_{l ≥ 0} a_{k + lN} r^{k + lN}`.

If moreover `H` is continuous on the closed disc and `M` bounds `‖H‖` on the circle `sphere c ρ`,
Cauchy's estimate `‖aₙ‖ ≤ M ρ⁻ⁿ` and the geometric series with ratio `(r / ρ) ^ N < 1` bound the
aliasing error by

`‖d_k - aₖ rᵏ‖ ≤ M (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N)`.

The error decays geometrically in the number of samples `N`; this is what makes the trapezoidal
rule on a circle a certified method for computing Taylor coefficients.

## Main results

* `DifferentiableOn.summable_norm_fourierCoeffOn_circleMap`: the Fourier coefficients of
  `θ ↦ g (c + r e^{iθ})` are absolutely summable when `|r| < ρ`.
* `DifferentiableOn.hasSum_sampleDFT_circleMap`: the one-sided alias sum for `d_k`.
* `DiffContOnCl.norm_sampleDFT_circleMap_sub_le`: the geometric bound on the aliasing error.

## References

* NIST Digital Library of Mathematical Functions, §1.9, https://dlmf.nist.gov/1.9 (Cauchy's
  formula for derivatives, from which the coefficient estimate follows).
* F. Bornemann, *Accuracy and stability of computing high-order derivatives of analytic functions
  by Cauchy integrals*, Found. Comput. Math. 11 (2011), 1–63 (the trapezoidal rule on a circle
  and its aliasing error).
-/

public section

open Complex Metric Set
open scoped Nat Real

/-- If `g` is complex differentiable on the disc `ball c ρ` and `|r| < ρ`, then the Fourier
coefficients on `[0, 2π]` of `θ ↦ g (c + r e^{iθ})` are absolutely summable. -/
theorem DifferentiableOn.summable_norm_fourierCoeffOn_circleMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : ℂ → E} {c : ℂ} {ρ r : ℝ} (hg : DifferentiableOn ℂ g (ball c ρ))
    (hr : |r| < ρ) :
    Summable fun n : ℤ ↦
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ g (circleMap c r θ)) n‖ := by
  -- Without completeness every Fourier coefficient is the junk value `0` of the integral.
  by_cases hE : CompleteSpace E
  swap
  · simp [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral,
      MeasureTheory.integral_of_not_completeSpace hE]
  -- Cauchy's estimate on an intermediate circle of radius `ρ'` gives a geometric majorant.
  set ρ' := (|r| + ρ) / 2
  have h₁ : |r| < ρ' := by simp only [ρ']; linarith
  have h₂ : ρ' < ρ := by simp only [ρ']; linarith
  have hρ' : 0 < ρ' := (abs_nonneg r).trans_lt h₁
  obtain ⟨M, hM⟩ := (isCompact_sphere c ρ').exists_bound_of_continuousOn
    (hg.continuousOn.mono (sphere_subset_ball h₂))
  have hdc : DiffContOnCl ℂ g (ball c ρ') :=
    (hg.mono (closedBall_subset_ball h₂)).diffContOnCl_ball Subset.rfl
  have hterm (n : ℕ) :
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ g (circleMap c r θ)) n‖ ≤
        M * (|r| / ρ') ^ n := by
    rw [hg.fourierCoeffOn_circleMap_natCast hr, smul_comm]
    simpa using hdc.norm_taylorSeries_term_le hρ' hM n (z := c + r) (by simp)
  refine Summable.of_nat_of_neg_add_one ?_ (summable_zero.congr fun n ↦ ?_)
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
      ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hρ').2 h₁)).mul_left M)
  · rw [hg.fourierCoeffOn_circleMap_eq_zero_of_neg hr (by omega), norm_zero]

/-- **The one-sided alias sum.** Let `H` be complex differentiable on the disc `ball c ρ`, with
`|r| < ρ`. For `0 ≤ k < N`, the normalized discrete Fourier transform of the `N` equispaced samples
`H (c + r e^{2πij/N})` is the sum over `l ≥ 0` of the aliases `a_{k + lN} r^{k + lN}`, where
`aₙ = (n!)⁻¹ H⁽ⁿ⁾(c)` are the Taylor coefficients of `H` at `c`. -/
theorem DifferentiableOn.hasSum_sampleDFT_circleMap {H : ℂ → ℂ} {c : ℂ} {ρ r : ℝ}
    (hH : DifferentiableOn ℂ H (ball c ρ)) (hr : |r| < ρ) {N : ℕ} [NeZero N] {k : ℕ}
    (hk : k < N) :
    HasSum (fun l : ℕ ↦
        ((k + l * N) ! : ℂ)⁻¹ * iteratedDeriv (k + l * N) H c * (r : ℂ) ^ (k + l * N))
      (TauCeti.sampleDFT N (fun θ ↦ H (circleMap c r θ)) k) := by
  have hcont : ContinuousOn (fun θ ↦ H (circleMap c r θ)) (Icc 0 (2 * π)) :=
    (hH.continuousOn.comp_continuous (continuous_circleMap c r) fun θ ↦
      sphere_subset_ball hr (circleMap_mem_sphere' c r θ)).continuousOn
  have h := (TauCeti.hasSum_sampleDFT_and_norm_sub_le (N := N) _ hcont
    (hH.summable_norm_fourierCoeffOn_circleMap hr) k).1
  -- The aliases of negative index `l` have negative frequency `k + lN`, so they vanish.
  have hneg (l : ℤ) (hrange : l ∉ range ((↑) : ℕ → ℤ)) : AddCircle.fourierCoeffOn Real.two_pi_pos
      (fun θ ↦ H (circleMap c r θ)) (k + l * N) = 0 := by
    have hl : l < 0 := by
      by_contra! hl
      exact hrange ⟨l.toNat, Int.toNat_of_nonneg hl⟩
    refine hH.fourierCoeffOn_circleMap_eq_zero_of_neg hr ?_
    have : l * (N : ℤ) ≤ -N := by nlinarith
    omega
  refine ((Nat.cast_injective.hasSum_iff hneg).2 h).congr_fun fun l ↦ ?_
  simp only [Function.comp_apply]
  rw [show (k : ℤ) + (l : ℤ) * N = ((k + l * N : ℕ) : ℤ) by push_cast; ring,
    hH.fourierCoeffOn_circleMap_natCast hr, smul_eq_mul, smul_eq_mul]
  ring

/-- **The geometric aliasing error.** Let `H` be complex differentiable on the disc `ball c ρ` and
continuous on its closure, with `‖H‖ ≤ M` on the circle `sphere c ρ`, and let `0 ≤ r < ρ`. For
`0 ≤ k < N`, the normalized discrete Fourier transform of the `N` equispaced samples
`H (c + r e^{2πij/N})` approximates `aₖ rᵏ`, where `aₖ = (k!)⁻¹ H⁽ᵏ⁾(c)`, within
`M (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N)`. -/
theorem DiffContOnCl.norm_sampleDFT_circleMap_sub_le {H : ℂ → ℂ} {c : ℂ} {ρ r M : ℝ}
    (hH : DiffContOnCl ℂ H (ball c ρ)) (hM : ∀ w ∈ sphere c ρ, ‖H w‖ ≤ M) (hr : 0 ≤ r)
    (hrρ : r < ρ) {N : ℕ} [NeZero N] {k : ℕ} (hk : k < N) :
    ‖TauCeti.sampleDFT N (fun θ ↦ H (circleMap c r θ)) k -
        (k ! : ℂ)⁻¹ * iteratedDeriv k H c * (r : ℂ) ^ k‖ ≤
      M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N) := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  have hsum := hH.differentiableOn.hasSum_sampleDFT_circleMap (by rwa [abs_of_nonneg hr]) hk
  -- The aliases with `l ≥ 1` sum to the error.
  rw [← hasSum_nat_add_iff' 1] at hsum
  simp only [Finset.sum_range_one, zero_mul, add_zero] at hsum
  -- Cauchy's estimate bounds them by a geometric series of ratio `(r / ρ) ^ N`.
  have ht : (r / ρ) ^ N < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hρ).2 hrρ) (NeZero.ne N)
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) ht).mul_left (M * (r / ρ) ^ (k + N))
  rw [← div_eq_mul_inv] at hgeom
  refine hsum.norm_le_of_bounded hgeom fun l ↦ ?_
  have h := hH.norm_taylorSeries_term_le (r := r) hρ hM (k + (l + 1) * N) (z := c + r)
    (by simp [abs_of_nonneg hr])
  rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul] at h
  calc _ = ‖((k + (l + 1) * N) ! : ℂ)⁻¹ *
        ((r : ℂ) ^ (k + (l + 1) * N) * iteratedDeriv (k + (l + 1) * N) H c)‖ := by
        congr 1
        ring
    _ ≤ M * (r / ρ) ^ (k + (l + 1) * N) := h
    _ = M * (r / ρ) ^ (k + N) * ((r / ρ) ^ N) ^ l := by ring
