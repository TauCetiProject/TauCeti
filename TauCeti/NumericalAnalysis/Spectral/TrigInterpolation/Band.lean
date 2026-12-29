/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
public import TauCeti.Analysis.Fourier.BandTrigPoly
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Trigonometric interpolation on the band

For `N ≥ 1` and a function `u : ℝ → ℂ`, the trigonometric interpolant of `u` at the `2N`
equispaced nodes `xⱼ = πj/N`, `j < 2N`, is the trigonometric polynomial
`I_N u (x) = ∑_{-N ≤ k < N} aₖ e^{ikx}` on the band `TauCeti.band N` with the discrete Fourier
coefficients `aₖ = (2N)⁻¹ ∑_{j < 2N} u(xⱼ) e^{-ikxⱼ}`. It interpolates `u` at the nodes, and it
is the only trigonometric polynomial on the band that does: a trigonometric polynomial on the band
is determined by its values at the nodes, and its coefficients are recovered by the discrete
coefficients of these values.

The coefficients `aₖ` are the trapezoidal values `TauCeti.sampleDFT (2N) u k` of the Fourier
coefficients of `u` on `[0, 2π]`. When `u` is continuous on `[0, 2π]` and its Fourier
coefficients `cₙ(u)` on `[0, 2π]` are absolutely summable, the aliasing formula expresses them
as the sums of the aliases `c_{k + 2Nr}(u)`, `r ∈ ℤ`; this is how the interpolation error is
estimated.

Both interpolation and uniqueness are discrete Fourier inversion on `ZMod (2N)`: at the nodes
the exponentials `e^{ikx}` are the characters of `ZMod (2N)`, and the band `-N ≤ k < N` is a
system of `2N` consecutive integers, hence of representatives of the residues modulo `2N`.

This is not the interpolant `TauCeti.trigInterpolant` of
`TauCeti.NumericalAnalysis.Spectral.TrigInterpolation.Basic`, which lives on `AddCircle (2π)`
and uses the symmetric band `-N, …, N` with halved endpoint coefficients. The two agree at the
nodes but in general not elsewhere; the uniqueness here is within the half-open band
`-N ≤ k < N`.

## Main definitions

* `TauCeti.trigInterpCoeff N u k`: the discrete coefficient `aₖ`.
* `TauCeti.trigInterp N u`: the trigonometric interpolant `I_N u` on the band.

## Main results

* `TauCeti.trigInterpCoeff_bandTrigPoly`: the discrete coefficients of a trigonometric polynomial
  on the band are its coefficients.
* `TauCeti.trigInterp_apply_node`: `I_N u` interpolates `u` at the nodes `πj/N`, `j < 2N`.
* `TauCeti.trigInterp_interpolates_and_unique`: interpolation and uniqueness together.
* `TauCeti.trigInterp_bandTrigPoly`: `I_N` reproduces trigonometric polynomials on the band.
* `TauCeti.fourierCoeffOn_trigInterp`: the Fourier coefficients of `I_N u` on `[0, 2π]` are the
  discrete coefficients on the band and vanish off it.
* `TauCeti.fourierCoeffOn_sub_trigInterp`: the Fourier coefficients of the error `u - I_N u`.
* `TauCeti.hasSum_trigInterpCoeff`: the aliasing formula for the coefficients of `I_N u`.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.25) and (2.1.28), p. 48.
* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82, Springer,
  2014, §11.3, p. 204.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorems (2.3.1.5) and (2.3.1.9), pp. 76–77.
-/

public section

open Complex Real Finset

namespace TauCeti

/-- The discrete Fourier coefficient `aₖ = (2N)⁻¹ ∑_{j < 2N} u(xⱼ) e^{-ikxⱼ}` of `u` at the
`2N` nodes `xⱼ = πj/N`. -/
noncomputable def trigInterpCoeff (N : ℕ) (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  ((2 * N : ℕ) : ℂ)⁻¹ * ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N : ℝ) * I))

/-- The defining formula of `trigInterpCoeff`. -/
theorem trigInterpCoeff_def (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N : ℝ) * I)) :=
  (rfl)

/-- The trigonometric interpolant `I_N u = ∑_{k ∈ band N} aₖ e^{ikx}` of `u` at the `2N` nodes
`πj/N`, `j < 2N`. -/
noncomputable def trigInterp (N : ℕ) (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (trigInterpCoeff N u)

/-- The defining formula of `trigInterp`. -/
theorem trigInterp_def (N : ℕ) (u : ℝ → ℂ) :
    trigInterp N u = bandTrigPoly N (trigInterpCoeff N u) :=
  (rfl)

/-- Without nodes, the coefficients vanish. -/
@[simp]
theorem trigInterpCoeff_zero_left (u : ℝ → ℂ) (k : ℤ) : trigInterpCoeff 0 u k = 0 := by
  simp [trigInterpCoeff_def]

/-- The trigonometric interpolant is continuous. -/
@[fun_prop]
theorem continuous_trigInterp (N : ℕ) (u : ℝ → ℂ) : Continuous (trigInterp N u) :=
  continuous_bandTrigPoly N _

/-- The discrete coefficients depend on `u` only through its values at the nodes. -/
theorem trigInterpCoeff_congr {N : ℕ} {u v : ℝ → ℂ}
    (h : ∀ j < 2 * N, u (π * j / N) = v (π * j / N)) (k : ℤ) :
    trigInterpCoeff N u k = trigInterpCoeff N v k := by
  simp_rw [trigInterpCoeff_def]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [h j (mem_range.1 hj)]

/-- The node `πx/N` written as `2πx/(2N)`, the node of `ZMod (2N)`. -/
private theorem pi_mul_div_eq (N : ℕ) (x : ℝ) :
    π * x / N = 2 * π * x / (2 * N : ℕ) := by
  push_cast
  rw [mul_assoc 2, mul_div_mul_left _ _ two_ne_zero]

/-- At the node `πj/N`, `j < 2N`, the exponential `e^{imx}` is the standard additive character
of `ZMod (2N)` at `jm`: `ZMod.cexp_mul_val_div_eq_stdAddChar` at modulus `2N`. -/
private theorem cexp_mul_node (N : ℕ) [NeZero N] (j : ZMod (2 * N)) (m : ℤ) :
    cexp (m * (π * j.val / N : ℝ) * I) = ZMod.stdAddChar (j * (m : ZMod (2 * N))) := by
  rw [pi_mul_div_eq, ZMod.cexp_mul_val_div_eq_stdAddChar]

/-- The discrete coefficients are the normalized discrete Fourier transform of the node
values. -/
private theorem trigInterpCoeff_eq_dft (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ZMod.dft (fun j : ZMod (2 * N) ↦ u (π * j.val / N)) (k : ZMod (2 * N)) := by
  rw [trigInterpCoeff_def, ZMod.dft_apply,
    ← ZMod.sum_val_eq_sum_range fun j ↦ u (π * j / N) * cexp (-(k * (π * j / N : ℝ) * I))]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm, ← neg_mul, ← neg_mul, ← Int.cast_neg, cexp_mul_node, Int.cast_neg,
    mul_neg]

/-- The discrete coefficients of `u` are the trapezoidal values of its Fourier coefficients on
`[0, 2π]` from the `2N` samples `u (2πj/(2N))`. -/
theorem trigInterpCoeff_eq_sampleDFT (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = sampleDFT (2 * N) u k := by
  simp_rw [trigInterpCoeff_eq_dft, sampleDFT_def, pi_mul_div_eq]

/-- The discrete coefficients are periodic in the frequency with period `2N`. -/
@[simp]
theorem trigInterpCoeff_add_mul_two_mul (N : ℕ) (u : ℝ → ℂ) (k l : ℤ) :
    trigInterpCoeff N u (k + l * (2 * N)) = trigInterpCoeff N u k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  simpa only [trigInterpCoeff_eq_sampleDFT, Nat.cast_mul, Nat.cast_ofNat] using
    sampleDFT_add_mul_natCast (2 * N) u k l

/-- The interpolant depends on `u` only through its values at the nodes. -/
theorem trigInterp_congr {N : ℕ} {u v : ℝ → ℂ}
    (h : ∀ j < 2 * N, u (π * j / N) = v (π * j / N)) :
    trigInterp N u = trigInterp N v := by
  rw [trigInterp_def, trigInterp_def, funext (trigInterpCoeff_congr h)]

/-- Without nodes, the interpolant vanishes. -/
@[simp]
theorem trigInterp_zero_left (u : ℝ → ℂ) : trigInterp 0 u = 0 := by
  ext x
  simp [trigInterp_def]

/-- With the two nodes `0` and `π`, the interpolant is
`(u 0 + u π) / 2 + (u 0 - u π) / 2 * e^{-ix}`. -/
theorem trigInterp_one_left (u : ℝ → ℂ) (x : ℝ) :
    trigInterp 1 u x = (u 0 + u π) / 2 + (u 0 - u π) / 2 * cexp (-(x * I)) := by
  have hband : band 1 = {-1, 0} := by
    ext k
    simp only [mem_band, mem_insert, mem_singleton]
    omega
  simp [trigInterp_def, bandTrigPoly_def, hband, trigInterpCoeff_def, sum_range_succ,
    exp_pi_mul_I]
  ring

/-! ### Interpolation and uniqueness -/

/-- **Discrete orthogonality.** The discrete coefficients of a trigonometric polynomial on the
band are its coefficients: `aₖ = dₖ` for `u = ∑_{k' ∈ band N} dₖ' e^{ik'x}` and `k` in the band. -/
@[simp]
theorem trigInterpCoeff_bandTrigPoly {N : ℕ} (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    trigInterpCoeff N (bandTrigPoly N d) k = d k := by
  rw [mem_band] at hk
  have : NeZero N := ⟨by omega⟩
  -- orthogonality of the characters keeps exactly the frequencies `k' ≡ k (mod 2N)`
  have hsum : trigInterpCoeff N (bandTrigPoly N d) k = ∑ k' ∈ band N,
      if ((k' - k : ℤ) : ZMod (2 * N)) = 0 then d k' else 0 := by
    simp_rw [← ZMod.sum_inv_mul_stdAddChar_mul, trigInterpCoeff_eq_dft, ZMod.dft_apply,
      bandTrigPoly_def, cexp_mul_node, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_eq_single_of_mem k (mem_band.2 hk) fun k' hk' hne ↦ ite_eq_right fun h0 ↦ hne ?_,
    sub_self, Int.cast_zero, ite_eq_left rfl]
  rw [mem_band] at hk'
  refine ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (n := 2 * N) (by omega) ?_
  rwa [Int.cast_sub, sub_eq_zero] at h0

/-- **Interpolation.** The trigonometric interpolant `I_N u` takes the value `u (πj/N)` at each
node `πj/N`, `j < 2N`. -/
@[simp]
theorem trigInterp_apply_node {N : ℕ} (u : ℝ → ℂ) {j : ℕ} (hj : j < 2 * N) :
    trigInterp N u (π * j / N) = u (π * j / N) := by
  have : NeZero N := ⟨by omega⟩
  have hval := ZMod.val_natCast_of_lt hj
  have htop : -(N : ℤ) + ↑(2 * N) = (N : ℤ) := by omega
  -- discrete Fourier inversion with the frequencies on the band
  have h := ZMod.sum_Ico_inv_smul_stdAddChar_smul_dft
    (fun j : ZMod (2 * N) ↦ u (π * j.val / N)) (-(N : ℤ)) (j : ZMod (2 * N))
  rw [htop, hval] at h
  conv_lhs => rw [← hval]
  rw [trigInterp_def, bandTrigPoly_def, band_def, ← h]
  exact sum_congr rfl fun k _ ↦ by rw [trigInterpCoeff_eq_dft, cexp_mul_node, smul_eq_mul,
    smul_eq_mul, mul_assoc, mul_comm (ZMod.dft _ _)]

/-- **Uniqueness.** A trigonometric polynomial on the band that agrees with `u` at the `2N` nodes
`πj/N`, `j < 2N`, has the discrete coefficients of `u` as its coefficients on the band. -/
theorem eq_trigInterpCoeff_of_bandTrigPoly_apply_node {N : ℕ} {u : ℝ → ℂ} {d : ℤ → ℂ}
    (h : ∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) {k : ℤ}
    (hk : k ∈ band N) :
    d k = trigInterpCoeff N u k := by
  rw [← trigInterpCoeff_bandTrigPoly d hk, trigInterpCoeff_congr h]

/-- **Trigonometric interpolation.** The interpolant `I_N u` interpolates `u` at the `2N` nodes
`πj/N`, `j < 2N`, and every trigonometric polynomial on the band `-N ≤ k < N` that interpolates
`u` there has the coefficients of `I_N u`. -/
theorem trigInterp_interpolates_and_unique (N : ℕ) (u : ℝ → ℂ) :
    (∀ j < 2 * N, trigInterp N u (π * j / N) = u (π * j / N)) ∧
      ∀ d : ℤ → ℂ, (∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) →
        ∀ k ∈ band N, d k = trigInterpCoeff N u k :=
  ⟨fun _ hj ↦ trigInterp_apply_node u hj,
    fun _ h _ hk ↦ eq_trigInterpCoeff_of_bandTrigPoly_apply_node h hk⟩

/-- The interpolant of a trigonometric polynomial on the band is the polynomial itself. -/
@[simp]
theorem trigInterp_bandTrigPoly (N : ℕ) (d : ℤ → ℂ) :
    trigInterp N (bandTrigPoly N d) = bandTrigPoly N d := by
  ext x
  simp_rw [trigInterp_def, bandTrigPoly_def]
  exact sum_congr rfl fun k hk ↦ by rw [trigInterpCoeff_bandTrigPoly d hk]

/-- The Fourier coefficients on `[0, 2π]` of the interpolant `I_N u` are the discrete
coefficients of `u` on the band and vanish off it. -/
@[simp]
theorem fourierCoeffOn_trigInterp (N : ℕ) (u : ℝ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeffOn two_pi_pos (trigInterp N u) k =
      if k ∈ band N then trigInterpCoeff N u k else 0 := by
  rw [trigInterp_def, fourierCoeffOn_bandTrigPoly]

/-- For `u` interval integrable on `[0, 2π]`, the Fourier coefficients on `[0, 2π]` of the
interpolation error `u - I_N u` are those of `u` minus the discrete coefficients on the band,
and those of `u` off it. -/
theorem fourierCoeffOn_sub_trigInterp (N : ℕ) {u : ℝ → ℂ}
    (hu : IntervalIntegrable u MeasureTheory.volume 0 (2 * π)) (k : ℤ) :
    AddCircle.fourierCoeffOn two_pi_pos (u - trigInterp N u) k =
      AddCircle.fourierCoeffOn two_pi_pos u k -
        if k ∈ band N then trigInterpCoeff N u k else 0 := by
  rw [Pi.sub_def, fourierCoeffOn_sub two_pi_pos hu
    ((continuous_trigInterp N u).intervalIntegrable _ _), fourierCoeffOn_trigInterp]

/-- **Aliasing of the interpolation coefficients.** If `u` is continuous on `[0, 2π]` with
absolutely summable Fourier coefficients `cₙ` on `[0, 2π]`, then the discrete coefficient `aₖ`
is the sum of the aliases `c_{k + 2Nr}` over `r ∈ ℤ`. -/
theorem hasSum_trigInterpCoeff {N : ℕ} [NeZero N] {u : ℝ → ℂ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * π)))
    (hs : Summable fun n ↦ ‖AddCircle.fourierCoeffOn two_pi_pos u n‖) (k : ℤ) :
    HasSum (fun r : ℤ ↦ AddCircle.fourierCoeffOn two_pi_pos u (k + r * (2 * N : ℕ)))
      (trigInterpCoeff N u k) := by
  rw [trigInterpCoeff_eq_sampleDFT]
  exact (hasSum_sampleDFT_and_norm_sub_le u hu hs k).1

end TauCeti
