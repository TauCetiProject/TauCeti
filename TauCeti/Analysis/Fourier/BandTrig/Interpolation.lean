/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
public import TauCeti.Analysis.Fourier.BandTrig.Poly
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Ico

/-!
# Trigonometric interpolation on the half-open band

Let `x_j = πj/N`, `j < 2N`, be the `2N` equispaced nodes of `[0, 2π)`. The half-open band
`-N ≤ k < N` has as many frequencies as there are nodes, and each residue modulo `2N` occurs in
it once. Hence for every `u : ℝ → ℂ` there is exactly one trigonometric polynomial
`∑_{-N ≤ k < N} d_k e^{ikx}` that takes the values `u x_j` at the nodes. Its coefficients are
`(2N)⁻¹ ∑_{j < 2N} u x_j e^{-ik x_j}`, the normalized discrete Fourier transform of the samples.

The symmetric interpolant `TauCeti.trigInterpolant` instead uses the `2N + 1` frequencies
`-N ≤ k ≤ N` and gives the two endpoint frequencies, which agree at the nodes, half the
coefficient each. For `N ≥ 1` the nodal values do not determine the coefficients on that band.

For `N = 0` there are no nodes and no frequencies, and all the objects below are zero.

## Main definitions

* `TauCeti.trigInterpCoeff N u k`: the coefficient `(2N)⁻¹ ∑_{j < 2N} u x_j e^{-ik x_j}`.
* `TauCeti.trigInterp N u`: the interpolant `∑_{-N ≤ k < N} trigInterpCoeff N u k e^{ikx}`.

## Main results

* `TauCeti.trigInterpCoeff_eq_sampleDFT`: for `N ≠ 0` the coefficients are the trapezoidal values
  `sampleDFT (2N) u k`.
* `TauCeti.trigInterp_apply_node`: the interpolant agrees with `u` at the nodes.
* `TauCeti.trigInterpCoeff_bandTrigPoly`: the coefficients of a trigonometric polynomial on the
  band are recovered from its nodal values.
* `TauCeti.trigInterp_interpolates_and_unique`: existence and uniqueness of the interpolant.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.25) and (2.1.28), p. 48.
* The existence and uniqueness statement is adapted from `existsUnique_trigonometric_interpolant`
  in `NASC/DiscreteFourier/SamplingAndTransforms.lean` of B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC>. The proof there uses a Vandermonde determinant; here
  it is the inversion of the discrete Fourier transform.
-/

public section

open Complex Finset
open scoped Real ZMod

namespace TauCeti

/-! ### The coefficients -/

/-- The discrete Fourier coefficient `(2N)⁻¹ ∑_{j < 2N} u x_j e^{-ik x_j}` of `u : ℝ → ℂ` at the
nodes `x_j = πj/N`. -/
noncomputable def trigInterpCoeff (N : ℕ) (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  ((2 * N : ℕ) : ℂ)⁻¹ * ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N) * I))

/-- The defining formula of `trigInterpCoeff`. -/
theorem trigInterpCoeff_def (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N) * I)) :=
  (rfl)

/-- Without nodes, the coefficients vanish. -/
@[simp]
theorem trigInterpCoeff_zero_left (u : ℝ → ℂ) (k : ℤ) : trigInterpCoeff 0 u k = 0 := by
  simp [trigInterpCoeff_def]

/-- The coefficients depend only on the values at the nodes. -/
theorem trigInterpCoeff_congr {N : ℕ} {u v : ℝ → ℂ}
    (h : ∀ j < 2 * N, u (π * j / N) = v (π * j / N)) (k : ℤ) :
    trigInterpCoeff N u k = trigInterpCoeff N v k := by
  rw [trigInterpCoeff_def, trigInterpCoeff_def]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [h j (mem_range.1 hj)]

/-- The Fourier mode `k` at the node `πj/N` is the standard additive character modulo `2N` at
`jk`. -/
private theorem exp_node_eq_stdAddChar {N : ℕ} [NeZero N] (j : ZMod (2 * N)) (k : ℤ) :
    cexp (k * (π * j.val / N : ℝ) * I) = ZMod.stdAddChar (j * (k : ZMod (2 * N))) := by
  rw [← ZMod.fourier_mul_val_div_eq_stdAddChar Real.two_pi_pos.ne' j k,
    AddCircle.fourier_coe_apply]
  congr 1
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  push_cast
  field_simp

/-- The node `2πj/(2N)` of the trapezoidal rule with `2N` points is `πj/N`. -/
private theorem two_pi_mul_div_eq_node (N j : ℕ) :
    2 * π * j / ((2 * N : ℕ) : ℝ) = π * j / N := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- For `N ≠ 0`, the coefficients are the trapezoidal approximations, with `2N` points, of the
Fourier coefficients on `[0, 2π]`. -/
theorem trigInterpCoeff_eq_sampleDFT {N : ℕ} [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = sampleDFT (2 * N) u k := by
  rw [trigInterpCoeff_def, sampleDFT_def, ZMod.dft_apply, ← ZMod.sum_val_eq_sum_range
    (fun j ↦ u (π * j / N) * cexp (-(k * (π * j / N) * I)))]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  have h := exp_node_eq_stdAddChar j (-k)
  push_cast at h
  rw [neg_mul, neg_mul, mul_neg] at h
  rw [two_pi_mul_div_eq_node, smul_eq_mul, mul_comm, h]

/-- **Discrete orthogonality on the band.** The coefficients of a trigonometric polynomial on the
band `-N ≤ k < N` are recovered from its values at the `2N` nodes. -/
@[simp] theorem trigInterpCoeff_bandTrigPoly {N : ℕ} (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    trigInterpCoeff N (bandTrigPoly N d) k = d k := by
  have : NeZero N := ⟨by rintro rfl; simp at hk⟩
  have hres (l : ℤ) (hl : l ∈ band N) : ((l - k : ℤ) : ZMod (2 * N)) = 0 ↔ l = k := by
    rw [mem_band] at hk hl
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd h (abs_lt.2 (by push_cast; omega)))
  calc
    trigInterpCoeff N (bandTrigPoly N d) k
      = ∑ l ∈ band N, ∑ j : ZMod (2 * N), ((2 * N : ℕ) : ℂ)⁻¹ *
          (ZMod.stdAddChar (-(j * (k : ZMod (2 * N)))) *
            (ZMod.stdAddChar (j * (l : ZMod (2 * N))) * d l)) := by
        simp only [trigInterpCoeff_eq_sampleDFT, sampleDFT_def, ZMod.dft_apply,
          two_pi_mul_div_eq_node, bandTrigPoly_def, exp_node_eq_stdAddChar, smul_eq_mul, mul_sum]
        rw [sum_comm]
        simp only [mul_comm (d _)]
    _ = ∑ l ∈ band N, if l = k then d l else 0 :=
        sum_congr rfl fun l hl ↦ by simp only [ZMod.sum_inv_mul_stdAddChar_mul, hres l hl]
    _ = d k := by rw [sum_ite_eq' (band N) k d, ite_eq_left hk]

/-! ### The interpolant -/

/-- The **trigonometric interpolant** of `u : ℝ → ℂ` on the band `-N ≤ k < N`, at the `2N` nodes
`πj/N`, `j < 2N`. -/
noncomputable def trigInterp (N : ℕ) (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (trigInterpCoeff N u)

/-- The interpolant is the trigonometric polynomial on the band with coefficients
`trigInterpCoeff N u`. -/
theorem trigInterp_def (N : ℕ) (u : ℝ → ℂ) :
    trigInterp N u = bandTrigPoly N (trigInterpCoeff N u) :=
  (rfl)

/-- Without nodes, the interpolant vanishes. -/
@[simp]
theorem trigInterp_zero_left (u : ℝ → ℂ) : trigInterp 0 u = 0 := by
  ext x
  simp [trigInterp_def]

/-- With the two nodes `0` and `π`, the interpolant is
`(u 0 + u π) / 2 + (u 0 - u π) / 2 * e^{-ix}`. -/
theorem trigInterp_one (u : ℝ → ℂ) (x : ℝ) :
    trigInterp 1 u x = (u 0 + u π) / 2 + (u 0 - u π) / 2 * cexp (-(x * I)) := by
  have hband : band 1 = {-1, 0} := by
    ext k
    simp only [mem_band, mem_insert, mem_singleton]
    omega
  simp only [trigInterp_def, bandTrigPoly_def, hband, trigInterpCoeff_def, mul_one, Nat.cast_ofNat,
    Nat.cast_one, div_one, sum_range_succ, range_one, sum_singleton, Nat.cast_zero, mul_zero,
    zero_mul, neg_zero, exp_zero, mem_singleton, neg_eq_zero, one_ne_zero, not_false_eq_true,
    sum_insert, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg, exp_pi_mul_I, mul_neg,
    Int.cast_zero]
  ring

/-- **Interpolation.** The interpolant agrees with `u` at each of the `2N` nodes. -/
@[simp]
theorem trigInterp_apply_node {N : ℕ} (u : ℝ → ℂ) {j : ℕ} (hj : j < 2 * N) :
    trigInterp N u (π * j / N) = u (π * j / N) := by
  have : NeZero N := ⟨by omega⟩
  have hval := ZMod.val_natCast_of_lt hj
  let s : ZMod (2 * N) → ℂ := fun z ↦ u (π * z.val / N)
  let t : ZMod (2 * N) → ℂ := fun z ↦
    ((2 * N : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (z * (j : ZMod (2 * N))) * 𝓕 s z)
  calc
    trigInterp N u (π * j / N) = ∑ k ∈ band N, t k := by
      conv_lhs => rw [← hval]
      simp only [trigInterp_def, bandTrigPoly_def, trigInterpCoeff_eq_sampleDFT, sampleDFT_def,
        two_pi_mul_div_eq_node, exp_node_eq_stdAddChar, t, s]
      exact sum_congr rfl fun k _ ↦ by rw [mul_comm (k : ZMod (2 * N))]; ring
    _ = ∑ z, t z := by
      rw [← ZMod.sum_Ico_intCast_eq_sum (-(N : ℤ)) t, band_def]
      congr 2
      push_cast
      ring
    _ = 𝓕⁻ (𝓕 s) (j : ZMod (2 * N)) := by
      simp only [ZMod.invDFT_apply, smul_eq_mul, mul_sum, t]
    _ = u (π * j / N) := by
      rw [LinearEquiv.symm_apply_apply]
      simp only [s, hval]

/-- Interpolation reproduces the trigonometric polynomials on the band. -/
@[simp]
theorem trigInterp_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) :
    trigInterp N (bandTrigPoly N d) = bandTrigPoly N d := by
  ext x
  rw [trigInterp_def, bandTrigPoly_def, bandTrigPoly_def]
  exact sum_congr rfl fun k hk ↦ by rw [trigInterpCoeff_bandTrigPoly d hk]

/-- **Trigonometric interpolation on the half-open band.** The interpolant `trigInterp N u` takes
the values of `u` at the `2N` nodes `πj/N`, and a trigonometric polynomial on the band
`-N ≤ k < N` that does so has the coefficients `trigInterpCoeff N u` on the band. -/
theorem trigInterp_interpolates_and_unique {N : ℕ} (u : ℝ → ℂ) :
    (∀ j < 2 * N, trigInterp N u (π * j / N) = u (π * j / N)) ∧
      ∀ d : ℤ → ℂ, (∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) →
        ∀ k ∈ band N, d k = trigInterpCoeff N u k :=
  ⟨fun _ hj ↦ trigInterp_apply_node u hj, fun d hd k hk ↦ by
    rw [← trigInterpCoeff_congr hd, trigInterpCoeff_bandTrigPoly d hk]⟩

end TauCeti
