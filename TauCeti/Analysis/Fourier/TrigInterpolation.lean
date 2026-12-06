/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.Data.ZMod.Ico

/-!
# Trigonometric interpolation

For `N ≥ 1`, the `2N` equispaced nodes `xⱼ = πj/N`, `j < 2N`, of `[0, 2π)` and the band
`-N ≤ k < N` of `2N` frequencies, every function `u : ℝ → ℂ` has exactly one interpolating
trigonometric polynomial `∑_{k ∈ band} dₖ exp (ikx)`. Its coefficients are the trapezoidal values
`ũₖ = (2N)⁻¹ ∑_{j < 2N} u(xⱼ) exp (-ikxⱼ)`, that is `sampleDFT (2N) u k`; the interpolant is
`I_N u = ∑_{k ∈ band} ũₖ exp (ikx)`.

The coefficients are `(2N)⁻¹` times the discrete Fourier transform of the samples, and the
frequencies of the band represent each residue modulo `2N` once, so the interpolant at the nodes
is the inverse transform of the transform. Conversely, the trapezoidal values of a trigonometric
polynomial on the band are its coefficients, by the orthogonality of the characters modulo `2N`.
The band is half-open: the symmetric band `-N ≤ k ≤ N` has `2N + 1` frequencies, and
`exp (iNx) - exp (-iNx)` vanishes at every node.

## Main definitions

* `TauCeti.band N`: the band `-N ≤ k < N` of `2N` frequencies.
* `TauCeti.bandTrigPoly N d`: the trigonometric polynomial `x ↦ ∑_{k ∈ band N} dₖ exp (ikx)`.
* `TauCeti.trigInterpCoeff N u k`: the coefficient `ũₖ = sampleDFT (2N) u k`.
* `TauCeti.trigInterp N u`: the trigonometric interpolant `I_N u`.

## Main results

* `TauCeti.trigInterpCoeff_eq_sum`: `ũₖ = (2N)⁻¹ ∑_{j < 2N} u(πj/N) exp (-ikπj/N)`.
* `TauCeti.trigInterpCoeff_bandTrigPoly`: the coefficients of a trigonometric polynomial on the
  band are recovered from its values at the nodes.
* `TauCeti.trigInterp_interpolates_and_unique`: `I_N u` interpolates `u` at the `2N` nodes, and it
  is the only trigonometric polynomial on the band that does.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.25) and (2.1.28), p. 48.
* R. Kress, *Numerical Analysis*, Springer GTM 181, 1998, §11.3, p. 204.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorems (2.3.1.5) and (2.3.1.9), pp. 76–77.
-/

public section

open Complex Real Finset

namespace TauCeti

/-! ### The band and its trigonometric polynomials -/

/-- The band `-N ≤ k < N` of `2N` frequencies. -/
def band (N : ℕ) : Finset ℤ := Finset.Ico (-(N : ℤ)) N

/-- The defining formula of `band`. -/
theorem band_def (N : ℕ) : band N = Finset.Ico (-(N : ℤ)) N := (rfl)

/-- Membership in the band. -/
@[simp]
theorem mem_band {N : ℕ} {k : ℤ} : k ∈ band N ↔ -(N : ℤ) ≤ k ∧ k < N := by
  rw [band_def, Finset.mem_Ico]

/-- The band has `2N` frequencies. -/
@[simp]
theorem card_band (N : ℕ) : (band N).card = 2 * N := by
  rw [band_def, Int.card_Ico]
  omega

/-- The trigonometric polynomial `x ↦ ∑_{k ∈ band N} dₖ exp (ikx)` with coefficients `d` on the
band; the values of `d` off the band do not enter. -/
noncomputable def bandTrigPoly (N : ℕ) (d : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band N, d k * cexp (k * x * I)

/-- The defining formula of `bandTrigPoly`. -/
theorem bandTrigPoly_def (N : ℕ) (d : ℤ → ℂ) (x : ℝ) :
    bandTrigPoly N d x = ∑ k ∈ band N, d k * cexp (k * x * I) := (rfl)

/-! ### The interpolant -/

/-- The interpolation coefficient `ũₖ = (2N)⁻¹ ∑_{j < 2N} u(πj/N) exp (-ikπj/N)`, the trapezoidal
value `sampleDFT (2N) u k` of the `k`-th Fourier coefficient from the `2N` nodes `πj/N`. -/
noncomputable def trigInterpCoeff (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) : ℂ :=
  sampleDFT (2 * N) u k

/-- The defining formula of `trigInterpCoeff`. -/
theorem trigInterpCoeff_def (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = sampleDFT (2 * N) u k := (rfl)

/-- The trigonometric interpolant `I_N u = ∑_{k ∈ band N} ũₖ exp (ikx)` of `u` at the `2N` nodes
`πj/N`. -/
noncomputable def trigInterp (N : ℕ) [NeZero N] (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (trigInterpCoeff N u)

/-- The defining formula of `trigInterp`. -/
theorem trigInterp_def (N : ℕ) [NeZero N] (u : ℝ → ℂ) :
    trigInterp N u = bandTrigPoly N (trigInterpCoeff N u) := (rfl)

/-- The node `2πj/(2N)` of `sampleDFT (2N)` is `πj/N`. -/
private theorem node_eq (N j : ℕ) : 2 * π * j / ((2 * N : ℕ) : ℝ) = π * j / N := by
  rw [mul_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

/-- At the node `πj/N`, the mode `exp (ikx)` is the standard character `stdAddChar (j k)` modulo
`2N`. -/
private theorem cexp_node (N : ℕ) [NeZero N] (j : ZMod (2 * N)) (k : ℤ) :
    cexp (k * (π * j.val / N : ℝ) * I) = ZMod.stdAddChar (j * (k : ZMod (2 * N))) := by
  rw [← ZMod.fourier_mul_val_div_eq_stdAddChar (T := 2 * π) (by positivity) j k,
    AddCircle.fourier_coe_apply, ← node_eq]
  congr 1
  push_cast
  field_simp

/-- **The interpolation coefficients as a sum**: `ũₖ = (2N)⁻¹ ∑_{j < 2N} u(πj/N) exp (-ikπj/N)`. -/
theorem trigInterpCoeff_eq_sum (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N) * I)) := by
  rw [trigInterpCoeff_def, sampleDFT_def, ZMod.dft_apply,
    ← ZMod.sum_val_eq_sum_range fun j ↦ u (π * j / N) * cexp (-(k * (π * j / N) * I))]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  have h := cexp_node N j (-k)
  push_cast at h
  rw [smul_eq_mul, node_eq, mul_comm, ← mul_neg, ← h]
  congr 2
  ring

/-- At the node `πj/N`, a trigonometric polynomial on the band is a sum of characters modulo
`2N`. -/
private theorem bandTrigPoly_node (N : ℕ) [NeZero N] (d : ℤ → ℂ) (j : ZMod (2 * N)) :
    bandTrigPoly N d (π * j.val / N) =
      ∑ k ∈ band N, d k * ZMod.stdAddChar (j * (k : ZMod (2 * N))) := by
  rw [bandTrigPoly_def]
  exact sum_congr rfl fun k _ ↦ by rw [cexp_node]

/-- **Recovering the coefficients**: for `N ≥ 1`, the interpolation coefficients of a
trigonometric polynomial on the band are its coefficients there. -/
theorem trigInterpCoeff_bandTrigPoly (N : ℕ) [NeZero N] (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    trigInterpCoeff N (bandTrigPoly N d) k = d k := by
  have h (j : ZMod (2 * N)) : ((2 * N : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (-(j * (k : ZMod (2 * N)))) *
      bandTrigPoly N d (2 * π * j.val / ((2 * N : ℕ) : ℝ))) =
      ∑ l ∈ band N, ((2 * N : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (-(j * (k : ZMod (2 * N)))) *
        (ZMod.stdAddChar (j * (l : ZMod (2 * N))) * d l)) := by
    rw [node_eq, bandTrigPoly_node, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [trigInterpCoeff_def, sampleDFT_def, ZMod.dft_apply, mul_sum]
  simp only [smul_eq_mul]
  rw [sum_congr rfl fun j _ ↦ h j, sum_comm]
  simp_rw [ZMod.sum_inv_mul_stdAddChar_mul]
  rw [sum_eq_single_of_mem k hk fun l hl hlk ↦ ?_]
  · simp
  -- two frequencies of the band differ by less than `2N`, so they are distinct modulo `2N`
  rw [ite_eq_right_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  rw [mem_band] at hk hl
  refine absurd (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨?_, ?_⟩))) hlk <;>
    push_cast <;> omega

/-- At the nodes the interpolant is the inverse discrete Fourier transform of the transform of
the samples, that is the samples. -/
private theorem trigInterp_node (N : ℕ) [NeZero N] (u : ℝ → ℂ) (j : ZMod (2 * N)) :
    trigInterp N u (π * j.val / N) = u (π * j.val / N) := by
  set Φ : ZMod (2 * N) → ℂ := fun i ↦ u (2 * π * i.val / ((2 * N : ℕ) : ℝ)) with hΦ
  -- the band represents each residue modulo `2N` once
  have hband : band N = Ico (-(N : ℤ)) (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) := by
    rw [band_def]
    congr 1
    push_cast
    ring
  have h := congrFun (ZMod.dft.symm_apply_apply Φ) j
  have hj : Φ j = u (π * j.val / N) := congrArg u (node_eq N j.val)
  rw [ZMod.invDFT_apply, smul_eq_mul, mul_sum, hj] at h
  rw [trigInterp_def, bandTrigPoly_node, hband]
  simp_rw [trigInterpCoeff_def, sampleDFT_def]
  rw [← hΦ]
  -- reindex the band by the residues modulo `2N`; the summand is a function of the residue
  refine (ZMod.sum_Ico_intCast_eq_sum (-(N : ℤ)) fun x : ZMod (2 * N) ↦
    ((2 * N : ℕ) : ℂ)⁻¹ * ZMod.dft Φ x * ZMod.stdAddChar (j * x)).trans ?_
  rw [← h]
  exact sum_congr rfl fun x _ ↦ by
    rw [smul_eq_mul, mul_comm x j, mul_assoc, mul_comm (ZMod.dft Φ x)]

/-- **Trigonometric interpolation**: for `N ≥ 1`, the interpolant `I_N u` agrees with `u` at the
`2N` nodes `πj/N`, `j < 2N`, and every trigonometric polynomial on the band `-N ≤ k < N` that
agrees with `u` at the nodes has the coefficients `ũₖ` of `I_N u`. -/
theorem trigInterp_interpolates_and_unique {N : ℕ} [NeZero N] (u : ℝ → ℂ) :
    (∀ j < 2 * N, trigInterp N u (π * j / N) = u (π * j / N)) ∧
      ∀ d : ℤ → ℂ, (∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) →
        ∀ k ∈ band N, d k = trigInterpCoeff N u k := by
  refine ⟨fun j hj ↦ ?_, fun d hd k hk ↦ ?_⟩
  · have h := trigInterp_node N u (j : ZMod (2 * N))
    rwa [ZMod.val_natCast_of_lt hj] at h
  · rw [← trigInterpCoeff_bandTrigPoly N d hk, trigInterpCoeff_eq_sum, trigInterpCoeff_eq_sum]
    refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
    rw [hd j (mem_range.1 hj)]

end TauCeti
