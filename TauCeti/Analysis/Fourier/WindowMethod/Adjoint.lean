/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.WindowMethod.BSpline

/-!
# The adjoint window method for nonequispaced Fourier sums

For finitely many nodes `xⱼ ∈ ℝ` with data `fⱼ ∈ ℂ`, the sums `h(k) = ∑ⱼ fⱼ e^{ikxⱼ}` at the
frequencies `k` of a band are the transposed nonequispaced Fourier transform: they are the
product of the transpose of the matrix `(e^{ikxⱼ})` (rows `j`, columns `k`) of the window method
with `f`, and the product of its conjugate transpose with `f` is the complex conjugate of `h` at the
conjugated data. The adjoint window method approximates `h(k)` with a `2π`-periodic window `w` on
a grid of `n'` points: the data are spread onto the grid,
`g'ₗ = ∑ⱼ fⱼ w(xⱼ - 2πl/n')`, a discrete Fourier transform of length `n'` gives
`dₖ = n'⁻¹ ∑_{l < n'} g'ₗ e^{2πikl/n'}`, and `h'(k) = dₖ / cₖ(w)` with the Fourier coefficient
`cₖ(w)` of `w` on `[0, 2π]` (`TauCeti.nfftAdjointApprox`). It is the transpose of the window
method `TauCeti.nfftApprox`: `∑ₖ aₖ h'(k) = ∑ⱼ fⱼ s(xⱼ)` for coefficients `aₖ` on the band
(`TauCeti.sum_mul_nfftAdjointApprox_eq_sum_mul_nfftApprox`), as the exact sums satisfy
`∑ₖ aₖ h(k) = ∑ⱼ fⱼ p(xⱼ)` with the trigonometric polynomial `p(x) = ∑ₖ aₖ e^{ikx}`.

Exchanging the two finite sums, `dₖ` is the combination `∑ⱼ fⱼ Aₖ(xⱼ)` of the grid averages
`Aₖ(x) = n'⁻¹ ∑_{l < n'} e^{2πikl/n'} w(x - 2πl/n')` that the forward window method also uses
(`TauCeti.hasSum_fourierCoeffOn_aliases_and_norm_sub_le`). Each of them differs from
`cₖ(w) e^{ikx}` by at most the sum of the aliases `|c_{k + rn'}(w)|`, `r ≠ 0`, which gives

`|h(k) - h'(k)| ≤ (∑ⱼ |fⱼ|) ∑_{r ≠ 0} |c_{k + rn'}(w)| / |cₖ(w)|`

for every frequency `k` with `cₖ(w) ≠ 0` (`TauCeti.norm_sub_nfftAdjointApprox_le`). For the
periodized B-spline window `φ(x) = M_{2m}(n' x / (2π))` the ratios are estimated as for the forward
transform, and for `n < n'`, `m ≥ 1` and `|k| ≤ n`, in particular on the band `-n ≤ k < n`,

`|h(k) - h'(k)| ≤ 4 (n / (n' - n))^{2m} ∑ⱼ |fⱼ|`

(`TauCeti.norm_sub_nfftAdjointApprox_bsplineWindow_le`), the bound of the forward transform with
the data `fⱼ` in place of the coefficients.

## Main definitions

* `TauCeti.nfftAdjointApprox n' w x f k`: the approximation `h'(k)` of the adjoint window method.

## Main results

* `TauCeti.nfftAdjointApprox_eq_sum`: `h'(k)` is the combination `∑ⱼ fⱼ / cₖ(w) Aₖ(xⱼ)` of the
  grid averages of the window.
* `TauCeti.sum_mul_nfftAdjointApprox_eq_sum_mul_nfftApprox`: the adjoint window method is the
  transpose of the window method.
* `TauCeti.norm_sub_nfftAdjointApprox_le`: the aliasing error bound of the adjoint window method
  for a general window.
* `TauCeti.norm_sub_nfftAdjointApprox_bsplineWindow_le`: the error bound of the adjoint window
  method with the B-spline window.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §7.1, Algorithm 7.3, p. 382, and (7.18)–(7.23), pp. 383–384.
-/

public section

noncomputable section

open Complex Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-! ### The adjoint window method -/

/-- The approximation `h'(k) = dₖ / cₖ(w)` of the adjoint window method of the sum
`h(k) = ∑ⱼ fⱼ e^{ikxⱼ}` over the nodes `xⱼ = x j` with data `fⱼ = f j`, for a window `w` with
Fourier coefficients `cₖ(w)` on `[0, 2π]` and a grid of `n'` points. Here
`dₖ = n'⁻¹ ∑_{l < n'} g'ₗ e^{2πikl/n'}` is the discrete Fourier transform of the data spread onto
the grid, `g'ₗ = ∑ⱼ fⱼ w(xⱼ - 2πl/n')`. A coefficient `cₖ(w) = 0` gives the junk value
`h'(k) = 0`. -/
def nfftAdjointApprox (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) : ℂ :=
  (n' : ℂ)⁻¹ * ∑ l ∈ range n',
      (∑ j, f j * w (x j - 2 * Real.pi * l / n')) * cexp (2 * Real.pi * I * k * l / n') /
    AddCircle.fourierCoeffOn Real.two_pi_pos w k

/-- The defining formula of `nfftAdjointApprox`. -/
theorem nfftAdjointApprox_def (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox n' w x f k = (n' : ℂ)⁻¹ * ∑ l ∈ range n',
        (∑ j, f j * w (x j - 2 * Real.pi * l / n')) * cexp (2 * Real.pi * I * k * l / n') /
      AddCircle.fourierCoeffOn Real.two_pi_pos w k :=
  (rfl)

/-- On the empty grid the approximation of the adjoint window method vanishes. -/
@[simp]
theorem nfftAdjointApprox_zero_grid (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox 0 w x f k = 0 := by
  simp [nfftAdjointApprox_def]

/-- For zero data the approximation of the adjoint window method vanishes. -/
@[simp]
theorem nfftAdjointApprox_zero_data (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (k : ℤ) :
    nfftAdjointApprox n' w x 0 k = 0 := by
  simp [nfftAdjointApprox_def]

/-- The approximation of the adjoint window method is the combination `∑ⱼ fⱼ / cₖ(w) Aₖ(xⱼ)` of
the grid averages `Aₖ(xⱼ) = n'⁻¹ ∑_{l < n'} e^{2πikl/n'} w(xⱼ - 2πl/n')` of the window. -/
theorem nfftAdjointApprox_eq_sum (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox n' w x f k = ∑ j, f j / AddCircle.fourierCoeffOn Real.two_pi_pos w k *
      ((n' : ℂ)⁻¹ * ∑ l ∈ range n',
        cexp (2 * Real.pi * I * k * l / n') * w (x j - 2 * Real.pi * l / n')) := by
  simp only [nfftAdjointApprox_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **The adjoint window method is the transpose of the window method.** For coefficients
`aₖ = fh k` on the band `-n ≤ k < n` and data `fⱼ` at the nodes `xⱼ`, the approximations `h'(k)` of
the adjoint window method and `s(xⱼ)` of the window method satisfy
`∑ₖ aₖ h'(k) = ∑ⱼ fⱼ s(xⱼ)`, as the exact sums satisfy `∑ₖ aₖ h(k) = ∑ⱼ fⱼ p(xⱼ)` with the
trigonometric polynomial `p(x) = ∑ₖ aₖ e^{ikx}`. -/
theorem sum_mul_nfftAdjointApprox_eq_sum_mul_nfftApprox (n n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ)
    (f : ι → ℂ) (fh : ℤ → ℂ) :
    ∑ k ∈ band n, fh k * nfftAdjointApprox n' w x f k = ∑ j, f j * nfftApprox n n' w fh (x j) := by
  simp only [nfftAdjointApprox_eq_sum, nfftApprox_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **The aliasing error of the adjoint window method.** Let the window `w` be `2π`-periodic and
continuous on `[0, 2π]`, with absolutely summable Fourier coefficients `cₘ(w)` on `[0, 2π]`, let
`n' ≥ 1`, and let `k` be a frequency with `cₖ(w) ≠ 0`. Then the approximation `h'(k)` of the
adjoint window method differs from the sum `h(k) = ∑ⱼ fⱼ e^{ikxⱼ}` by at most
`(∑ⱼ ‖fⱼ‖) ∑_{r ≠ 0} ‖c_{k + rn'}(w)‖ / ‖cₖ(w)‖`. -/
theorem norm_sub_nfftAdjointApprox_le (n' : ℕ) (hn' : 0 < n') (w : ℝ → ℂ)
    (hw : ContinuousOn w (Set.Icc 0 (2 * Real.pi))) (hwper : Function.Periodic w (2 * Real.pi))
    (hws : Summable fun k ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos w k‖) (x : ι → ℝ)
    (f : ι → ℂ) {k : ℤ} (hk : AddCircle.fourierCoeffOn Real.two_pi_pos w k ≠ 0) :
    ‖∑ j, f j * cexp (k * x j * I) - nfftAdjointApprox n' w x f k‖ ≤
      (∑ j, ‖f j‖) * ∑' r : ℤ, if r = 0 then 0 else
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos w (k + r * n')‖ /
          ‖AddCircle.fourierCoeffOn Real.two_pi_pos w k‖ := by
  set c := AddCircle.fourierCoeffOn Real.two_pi_pos w
  set A : ℝ → ℂ := fun y ↦ (n' : ℂ)⁻¹ * ∑ l ∈ range n',
    cexp (2 * Real.pi * I * k * l / n') * w (y - 2 * Real.pi * l / n')
  have hdiff : ∑ j, f j * cexp (k * x j * I) - nfftAdjointApprox n' w x f k =
      ∑ j, f j / c k * (c k * cexp (k * x j * I) - A (x j)) := by
    rw [nfftAdjointApprox_eq_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sub, ← mul_assoc (f j / c k) (c k), div_mul_cancel₀ _ hk]
  have hite : (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖ / ‖c k‖) =
      (∑' r : ℤ, if r = 0 then 0 else ‖c (k + r * n')‖) / ‖c k‖ := by
    rw [← tsum_div_const]
    exact tsum_congr fun r ↦ by split_ifs <;> simp
  rw [hdiff, hite, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  have hbound := (hasSum_fourierCoeffOn_aliases_and_norm_sub_le hwper hw hws hn' k (x j)).2
  rw [norm_mul, norm_div, norm_sub_rev, div_mul_eq_mul_div, mul_div_assoc']
  gcongr

/-- **Error of the adjoint window method with the B-spline window.** For `n < n'`, `m ≥ 1` and a
frequency `k` with `|k| ≤ n`, in particular for every `k` on the band `-n ≤ k < n`, the
approximation `h'(k)` of the adjoint window method with the periodized B-spline window
`φ(x) = M_{2m}(n' x / (2π))` differs from the sum `h(k) = ∑ⱼ fⱼ e^{ikxⱼ}` by at most
`4 (n / (n' - n))^{2m} ∑ⱼ ‖fⱼ‖`. In terms of the oversampling factor `σ = n' / (2n)` the bound is
`4 / (2σ - 1)^{2m} ∑ⱼ ‖fⱼ‖`. -/
theorem norm_sub_nfftAdjointApprox_bsplineWindow_le {n n' m : ℕ} (hn : n < n') (hm : 1 ≤ m)
    (x : ι → ℝ) (f : ι → ℂ) {k : ℤ} (hk : |k| ≤ n) :
    ‖∑ j, f j * cexp (k * x j * I) - nfftAdjointApprox n'
        (periodize (2 * Real.pi) fun y ↦ (bsplineWindow n' m y : ℂ)) x f k‖ ≤
      4 * ((n : ℝ) / (n' - n)) ^ (2 * m) * ∑ j, ‖f j‖ := by
  have hn' : n' ≠ 0 := by omega
  have hkn' : |k| < n' := hk.trans_lt (by exact_mod_cast hn)
  have hk' : |(k : ℝ)| ≤ n := by exact_mod_cast hk
  have hnn : (0 : ℝ) < n' - n := sub_pos.2 (by exact_mod_cast hn)
  refine (norm_sub_nfftAdjointApprox_le n' (by omega) _
    (continuous_periodize_bsplineWindow hn' hm).continuousOn (periodic_periodize _ _)
    (summable_norm_fourierCoeffOn_periodize_bsplineWindow hn' hm) x f
    (fourierCoeffOn_periodize_bsplineWindow_ne_zero hm hkn')).trans ?_
  rw [mul_comm]
  gcongr
  refine (tsum_norm_fourierCoeffOn_periodize_bsplineWindow_div_le hm hkn').trans ?_
  gcongr
  exact div_nonneg (abs_nonneg _) (by linarith)

end TauCeti
