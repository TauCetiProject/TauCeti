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

* `DifferentiableOn.hasSum_sampleDFT_circleMap`: the one-sided alias sum for `d_k`.
* `DiffContOnCl.norm_sampleDFT_circleMap_sub_le`: the geometric bound on the aliasing error.
* `DiffContOnCl.norm_sampleDFT_sub_taylorCoeff_mul_pow_le`: the aliasing bound plus the averaged
  sample error `N⁻¹ ∑_{j<N} ε j` when the samples are perturbed.
* `DiffContOnCl.norm_taylorCoeff_sub_inv_pow_mul_sampleDFT_le`: the resulting enclosure of the
  Taylor coefficient `aₖ`.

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
  have hd : DiffContOnCl ℂ H (ball c |r|) := hH.diffContOnCl_ball (closedBall_subset_ball hr)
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
    refine hd.fourierCoeffOn_circleMap_eq_zero_of_neg ?_
    have : l * (N : ℤ) ≤ -N := by nlinarith
    omega
  refine ((Nat.cast_injective.hasSum_iff hneg).2 h).congr_fun fun l ↦ ?_
  simp only [Function.comp_apply]
  rw [show (k : ℤ) + (l : ℤ) * N = ((k + l * N : ℕ) : ℤ) by push_cast; ring,
    hd.fourierCoeffOn_circleMap_natCast, smul_eq_mul, smul_eq_mul]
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

/-- **Perturbed samples on a circle.** Let `H` be complex differentiable on the disc `ball c ρ`
and continuous on its closure, with `‖H‖ ≤ M` on the circle `sphere c ρ`, and let `0 ≤ r < ρ`.
If `g : ℝ → ℂ` differs from `θ ↦ H (c + r e^{iθ})` by at most `ε j` at the nodes `2πj/N`,
`j < N`, then for `0 ≤ k < N` the trapezoidal value `sampleDFT N g k` approximates `aₖ rᵏ`,
where `aₖ = (k!)⁻¹ H⁽ᵏ⁾(c)`, within
`N⁻¹ ∑_{j < N} ε j + M (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N)`. -/
theorem DiffContOnCl.norm_sampleDFT_sub_taylorCoeff_mul_pow_le {H : ℂ → ℂ} {g : ℝ → ℂ} {c : ℂ}
    {ρ r M : ℝ} {ε : ℕ → ℝ} (hH : DiffContOnCl ℂ H (ball c ρ))
    (hM : ∀ w ∈ sphere c ρ, ‖H w‖ ≤ M) (hr : 0 ≤ r) (hrρ : r < ρ) {N : ℕ} [NeZero N] {k : ℕ}
    (hk : k < N)
    (hg : ∀ j < N, ‖g (2 * π * j / N) - H (circleMap c r (2 * π * j / N))‖ ≤ ε j) :
    ‖TauCeti.sampleDFT N g k - (k ! : ℂ)⁻¹ * iteratedDeriv k H c * (r : ℂ) ^ k‖ ≤
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ε j +
        M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N) := by
  have hpert := TauCeti.norm_sampleDFT_sub_le (N := N) g
    (fun θ ↦ H (circleMap c r θ)) hg k
  have halias := hH.norm_sampleDFT_circleMap_sub_le hM hr hrρ hk
  calc
    ‖TauCeti.sampleDFT N g k - (k ! : ℂ)⁻¹ * iteratedDeriv k H c * (r : ℂ) ^ k‖
        ≤ ‖TauCeti.sampleDFT N g k - TauCeti.sampleDFT N (fun θ ↦ H (circleMap c r θ)) k‖ +
          ‖TauCeti.sampleDFT N (fun θ ↦ H (circleMap c r θ)) k -
            (k ! : ℂ)⁻¹ * iteratedDeriv k H c * (r : ℂ) ^ k‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ε j +
          M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N) :=
          add_le_add hpert halias

/-- **Taylor coefficients from perturbed samples.** Let `H` be complex differentiable on the disc
`ball c ρ` and continuous on its closure, with `‖H‖ ≤ M` on the circle `sphere c ρ`, and let
`0 < r < ρ`. If `g : ℝ → ℂ` differs from `θ ↦ H (c + r e^{iθ})` by at most `ε j` at the nodes
`2πj/N`, `j < N`, then for `0 ≤ k < N` the scaled trapezoidal value `r⁻ᵏ sampleDFT N g k`
approximates the Taylor coefficient `aₖ = (k!)⁻¹ H⁽ᵏ⁾(c)` within
`r⁻ᵏ (N⁻¹ ∑_{j < N} ε j + M (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N))`. -/
theorem DiffContOnCl.norm_taylorCoeff_sub_inv_pow_mul_sampleDFT_le {H : ℂ → ℂ} {g : ℝ → ℂ} {c : ℂ}
    {ρ r M : ℝ} {ε : ℕ → ℝ} (hH : DiffContOnCl ℂ H (ball c ρ))
    (hM : ∀ w ∈ sphere c ρ, ‖H w‖ ≤ M) (hr : 0 < r) (hrρ : r < ρ) {N : ℕ} [NeZero N] {k : ℕ}
    (hk : k < N)
    (hg : ∀ j < N, ‖g (2 * π * j / N) - H (circleMap c r (2 * π * j / N))‖ ≤ ε j) :
    ‖(k ! : ℂ)⁻¹ * iteratedDeriv k H c - ((r : ℂ) ^ k)⁻¹ * TauCeti.sampleDFT N g k‖ ≤
      (r ^ k)⁻¹ * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, ε j +
        M * (r / ρ) ^ (k + N) / (1 - (r / ρ) ^ N)) := by
  have hrk : (r : ℂ) ^ k ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hr.ne')
  have hbound := hH.norm_sampleDFT_sub_taylorCoeff_mul_pow_le hM hr.le hrρ hk hg
  have hscale :
      (k ! : ℂ)⁻¹ * iteratedDeriv k H c - ((r : ℂ) ^ k)⁻¹ * TauCeti.sampleDFT N g k =
        ((r : ℂ) ^ k)⁻¹ *
          ((k ! : ℂ)⁻¹ * iteratedDeriv k H c * (r : ℂ) ^ k - TauCeti.sampleDFT N g k) := by
    field_simp [hrk]
  rw [hscale, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
    norm_sub_rev]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)
