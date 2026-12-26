/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.WindowMethod

/-!
# The adjoint of the window method

For real nodes `xⱼ` and data `fⱼ`, the adjoint window method approximates the sums
`h(k) = ∑ⱼ fⱼ e^{ikxⱼ}` at integer frequencies `k`. With a `2π`-periodic window `w`, its Fourier
coefficients `cₖ(w)` on `[0, 2π]` and a grid of `n'` points, it first spreads the data to the grid,
`Gₗ = ∑ⱼ fⱼ w(xⱼ - 2πl/n')`, and then takes a discrete Fourier transform and divides by `cₖ(w)`:
`H(k) = n'⁻¹ ∑_{l < n'} Gₗ e^{2πikl/n'} / cₖ(w)`. It is the transpose of the window method
`TauCeti.nfftApprox`: for coefficients `aₖ` on a band, `∑ⱼ fⱼ s(xⱼ) = ∑ₖ aₖ H(k)`. The sums `h`
are the transposed transform of the data; the adjoint transform is the conjugate of `h` at the
conjugated data.

The error is that of the window method: by the expansion of the grid averages of the window in
aliases (`TauCeti.hasSum_fourierCoeffOn_aliases_and_norm_sub_le`),
`|h(k) - H(k)| ≤ ∑ⱼ |fⱼ| ∑_{r ≠ 0} |c_{k + rn'}(w)| / |cₖ(w)|`.

## Main definitions

* `TauCeti.nfftAdjointApprox n' w x f k`: the approximation `H(k)`.

## Main results

* `TauCeti.sum_mul_nfftApprox_eq_sum_mul_nfftAdjointApprox`: the transpose relation.
* `TauCeti.norm_sub_nfftAdjointApprox_le`: the aliasing error bound for a general window.

## References

* G. Plonka, D. Potts, G. Steidl and M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §7.1, Algorithm 7.3, p. 382, and (7.18)–(7.23), pp. 383–384.
-/

public section

open Complex Real Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The adjoint window method: the approximation
`H(k) = n'⁻¹ ∑_{l < n'} (∑ⱼ fⱼ w(xⱼ - 2πl/n')) e^{2πikl/n'} / cₖ(w)` of `h(k) = ∑ⱼ fⱼ e^{ikxⱼ}`
from the data `fⱼ` at the nodes `xⱼ`, for a window `w` with Fourier coefficients `cₖ(w)` on
`[0, 2π]` and a grid of `n'` points. If `cₖ(w) = 0` it has the junk value `0`. -/
noncomputable def nfftAdjointApprox (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) : ℂ :=
  ((n' : ℂ)⁻¹ * ∑ l ∈ range n',
      (∑ j, f j * w (x j - 2 * π * l / n')) * cexp (2 * π * I * k * l / n')) /
    AddCircle.fourierCoeffOn two_pi_pos w k

/-- The defining formula of `nfftAdjointApprox`. -/
theorem nfftAdjointApprox_def (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox n' w x f k = ((n' : ℂ)⁻¹ * ∑ l ∈ range n',
      (∑ j, f j * w (x j - 2 * π * l / n')) * cexp (2 * π * I * k * l / n')) /
        AddCircle.fourierCoeffOn two_pi_pos w k :=
  (rfl)

/-- On the empty grid the adjoint approximation vanishes. -/
@[simp]
theorem nfftAdjointApprox_zero_grid (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox 0 w x f k = 0 := by
  simp [nfftAdjointApprox_def]

/-- For zero data the adjoint approximation vanishes. -/
@[simp]
theorem nfftAdjointApprox_zero_data (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (k : ℤ) :
    nfftAdjointApprox n' w x 0 k = 0 := by
  simp [nfftAdjointApprox_def]

/-- The adjoint window method is the combination `∑ⱼ fⱼ Aₖ(xⱼ) / cₖ(w)` of the grid averages
`Aₖ(x) = n'⁻¹ ∑_{l < n'} e^{2πikl/n'} w(x - 2πl/n')`. -/
theorem nfftAdjointApprox_eq_sum (n' : ℕ) (w : ℝ → ℂ) (x : ι → ℝ) (f : ι → ℂ) (k : ℤ) :
    nfftAdjointApprox n' w x f k = ∑ j, f j *
      (((n' : ℂ)⁻¹ * ∑ l ∈ range n', cexp (2 * π * I * k * l / n') * w (x j - 2 * π * l / n')) /
        AddCircle.fourierCoeffOn two_pi_pos w k) := by
  simp only [nfftAdjointApprox_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring

/-- **The adjoint window method is the transpose of the window method**: for data `fⱼ` at nodes
`xⱼ` and coefficients `aₖ` on the band, `∑ⱼ fⱼ s(xⱼ) = ∑ₖ aₖ H(k)`. -/
theorem sum_mul_nfftApprox_eq_sum_mul_nfftAdjointApprox (n n' : ℕ) (w : ℝ → ℂ) (fh : ℤ → ℂ)
    (x : ι → ℝ) (f : ι → ℂ) :
    ∑ j, f j * nfftApprox n n' w fh (x j) =
      ∑ k ∈ band n, fh k * nfftAdjointApprox n' w x f k := by
  simp only [nfftApprox_eq_sum, nfftAdjointApprox_eq_sum, Finset.mul_sum (s := band n),
    Finset.mul_sum (s := univ)]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **The aliasing error of the adjoint window method.** Let the window `w` be `2π`-periodic and
continuous on `[0, 2π]`, with absolutely summable Fourier coefficients `cₘ(w)` on `[0, 2π]`, let
`cₖ(w) ≠ 0` and `n' ≥ 1`. Then the adjoint window method differs from `∑ⱼ fⱼ e^{ikxⱼ}` by at most
`∑_{r ≠ 0} ‖c_{k + rn'}(w)‖ / ‖cₖ(w)‖` times `∑ⱼ ‖fⱼ‖`. -/
theorem norm_sub_nfftAdjointApprox_le {n' : ℕ} (hn' : 0 < n') {w : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc 0 (2 * π))) (hwper : Function.Periodic w (2 * π))
    (hws : Summable fun k ↦ ‖AddCircle.fourierCoeffOn two_pi_pos w k‖) {k : ℤ}
    (hk : AddCircle.fourierCoeffOn two_pi_pos w k ≠ 0) (x : ι → ℝ) (f : ι → ℂ) :
    ‖(∑ j, f j * cexp (k * x j * I)) - nfftAdjointApprox n' w x f k‖ ≤
      (∑' r : ℤ, if r = 0 then 0 else
        ‖AddCircle.fourierCoeffOn two_pi_pos w (k + r * n')‖ /
          ‖AddCircle.fourierCoeffOn two_pi_pos w k‖) * ∑ j, ‖f j‖ := by
  rw [nfftAdjointApprox_eq_sum, ← sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [← mul_sub, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_exp_sub_gridAverage_div_fourierCoeffOn_le hn' hw hwper hws hk (x j)) (norm_nonneg _)

end TauCeti
