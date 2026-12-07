/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.Algebra.CharP.Interval
import TauCeti.Data.ZMod.Ico

/-!
# Trigonometric interpolation

For `N ≥ 1`, the `2N` equispaced nodes `xⱼ = πj/N`, `j < 2N`, of `[0, 2π)` and the band
`-N ≤ k < N` of `2N` frequencies, every function `u : ℝ → ℂ` has exactly one interpolating
trigonometric polynomial `∑_{k ∈ band} dₖ exp (ikx)`. Its coefficients are the trapezoidal values
`cₖ = (2N)⁻¹ ∑_{j < 2N} u(xⱼ) exp (-ikxⱼ)`, that is `sampleDFT (2N) u k`; the interpolant is
`I_N u = ∑_{k ∈ band} cₖ exp (ikx)`.

The coefficients are `(2N)⁻¹` times the discrete Fourier transform of the samples, and the
frequencies of the band represent each residue modulo `2N` once, so the interpolant at the nodes
is the inverse transform of the transform, using Mathlib's `ZMod.dft` and its inverse law
`ZMod.dft.symm_apply_apply`. Conversely, the trapezoidal values of a trigonometric
polynomial on the band are its coefficients, by Tau Ceti's averaged character orthogonality
`ZMod.sum_inv_mul_stdAddChar_mul` modulo `2N`.
The band is half-open: the symmetric band `-N ≤ k ≤ N` has `2N + 1` frequencies, and
`exp (iNx) - exp (-iNx)` vanishes at every node.

## Main definitions

* `TauCeti.band N`: the band `-N ≤ k < N` of `2N` frequencies.
* `TauCeti.bandTrigPoly N d`: the trigonometric polynomial `x ↦ ∑_{k ∈ band N} dₖ exp (ikx)`.
* `TauCeti.trigInterp N u`: the trigonometric interpolant `I_N u`.

## Main results

* `TauCeti.sampleDFT_two_mul_eq_sum`: `cₖ = (2N)⁻¹ ∑_{j < 2N} u(πj/N) exp (-ikπj/N)`.
* `TauCeti.sampleDFT_bandTrigPoly`: the coefficients of a trigonometric polynomial on the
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

/-- The trigonometric polynomial with zero coefficients vanishes. -/
@[simp]
theorem bandTrigPoly_zero (N : ℕ) : bandTrigPoly N 0 = 0 := by
  funext x
  simp [bandTrigPoly_def]

/-- Trigonometric polynomials are additive in their coefficients. -/
theorem bandTrigPoly_add (N : ℕ) (d e : ℤ → ℂ) :
    bandTrigPoly N (d + e) = bandTrigPoly N d + bandTrigPoly N e := by
  funext x
  simp [bandTrigPoly_def, add_mul, sum_add_distrib]

/-- Trigonometric polynomials are homogeneous in their coefficients. -/
theorem bandTrigPoly_smul (N : ℕ) (c : ℂ) (d : ℤ → ℂ) :
    bandTrigPoly N (c • d) = c • bandTrigPoly N d := by
  funext x
  simp [bandTrigPoly_def, smul_eq_mul, mul_assoc, mul_sum]

/-! ### The interpolant -/

/-- The trigonometric interpolant `I_N u = ∑_{k ∈ band N} cₖ exp (ikx)` of `u` at the `2N` nodes
`πj/N`. -/
noncomputable def trigInterp (N : ℕ) [NeZero N] (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (sampleDFT (2 * N) u)

/-- The defining formula of `trigInterp`. -/
theorem trigInterp_def (N : ℕ) [NeZero N] (u : ℝ → ℂ) :
    trigInterp N u = bandTrigPoly N (sampleDFT (2 * N) u) := (rfl)

/-- Interpolation of the zero function vanishes. -/
@[simp]
theorem trigInterp_zero (N : ℕ) [NeZero N] : trigInterp N 0 = 0 := by
  have h : sampleDFT (2 * N) 0 = 0 := funext (sampleDFT_zero (2 * N))
  simp only [trigInterp_def, h, bandTrigPoly_zero]

/-- Trigonometric interpolation is additive. -/
theorem trigInterp_add (N : ℕ) [NeZero N] (u v : ℝ → ℂ) :
    trigInterp N (u + v) = trigInterp N u + trigInterp N v := by
  have h : sampleDFT (2 * N) (u + v) = sampleDFT (2 * N) u + sampleDFT (2 * N) v :=
    funext (sampleDFT_add (2 * N) u v)
  rw [trigInterp_def, trigInterp_def, trigInterp_def, h, bandTrigPoly_add]

/-- Trigonometric interpolation is homogeneous. -/
theorem trigInterp_smul (N : ℕ) [NeZero N] (c : ℂ) (u : ℝ → ℂ) :
    trigInterp N (c • u) = c • trigInterp N u := by
  have h : sampleDFT (2 * N) (c • u) = c • sampleDFT (2 * N) u :=
    funext (sampleDFT_smul (2 * N) c u)
  rw [trigInterp_def, trigInterp_def, h, bandTrigPoly_smul]

/-- The node `2πj/(2N)` of `sampleDFT (2N)` is `πj/N`. -/
private theorem node_eq (N j : ℕ) : 2 * π * j / ((2 * N : ℕ) : ℝ) = π * j / N := by
  rw [mul_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ two_ne_zero]

/-- The interpolation coefficients as an explicit sum over the nodes `πj/N`. -/
theorem sampleDFT_two_mul_eq_sum (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    sampleDFT (2 * N) u k = ((2 * N : ℕ) : ℂ)⁻¹ *
      ∑ j ∈ range (2 * N), u (π * j / N) * cexp (-(k * (π * j / N : ℝ) * I)) := by
  simpa only [node_eq] using sampleDFT_eq_sum (2 * N) u k

/-- Interpolation depends only on the values at the sampling nodes. -/
theorem trigInterp_congr (N : ℕ) [NeZero N] {u v : ℝ → ℂ}
    (h : ∀ j < 2 * N, u (π * j / N) = v (π * j / N)) :
    trigInterp N u = trigInterp N v := by
  rw [trigInterp_def, trigInterp_def,
    sampleDFT_congr (2 * N) (by simpa only [node_eq] using h)]

/-- At the node `πj/N`, a trigonometric polynomial on the band is a sum of characters modulo
`2N`. -/
private theorem bandTrigPoly_node (N : ℕ) [NeZero N] (d : ℤ → ℂ) (j : ZMod (2 * N)) :
    bandTrigPoly N d (π * j.val / N) =
      ∑ k ∈ band N, d k * ZMod.stdAddChar (j * (k : ZMod (2 * N))) := by
  rw [bandTrigPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [ZMod.stdAddChar_mul_intCast, Real.fourierChar_apply]
  congr 2
  push_cast
  field_simp

/-- **Recovering the coefficients**: for `N ≥ 1`, the interpolation coefficients of a
trigonometric polynomial on the band are its coefficients there. -/
@[simp]
theorem sampleDFT_bandTrigPoly (N : ℕ) [NeZero N] (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    sampleDFT (2 * N) (bandTrigPoly N d) k = d k := by
  have h (j : ZMod (2 * N)) : ((2 * N : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (-(j * (k : ZMod (2 * N)))) *
      bandTrigPoly N d (2 * π * j.val / ((2 * N : ℕ) : ℝ))) =
      ∑ l ∈ band N, ((2 * N : ℕ) : ℂ)⁻¹ * (ZMod.stdAddChar (-(j * (k : ZMod (2 * N)))) *
        (ZMod.stdAddChar (j * (l : ZMod (2 * N))) * d l)) := by
    rw [node_eq, bandTrigPoly_node, mul_sum, mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  rw [sampleDFT_def, ZMod.dft_apply, mul_sum]
  simp only [smul_eq_mul]
  rw [sum_congr rfl fun j _ ↦ h j, sum_comm]
  simp_rw [ZMod.sum_inv_mul_stdAddChar_mul]
  rw [sum_eq_single_of_mem k hk fun l hl hlk ↦ ?_]
  · simp
  rw [ite_eq_right_iff]
  intro hcast
  have hinj := (CharP.intCast_injOn_Ico_iff (ZMod (2 * N)) (2 * N) (-(N : ℤ)) N).2
    (by omega)
  exact (hlk (hinj (mem_band.1 hl) (mem_band.1 hk)
    (sub_eq_zero.1 (by simpa only [Int.cast_sub] using hcast)))).elim

/-- Interpolation reproduces every trigonometric polynomial on the band. -/
@[simp]
theorem trigInterp_bandTrigPoly (N : ℕ) [NeZero N] (d : ℤ → ℂ) :
    trigInterp N (bandTrigPoly N d) = bandTrigPoly N d := by
  funext x
  rw [trigInterp_def, bandTrigPoly_def, bandTrigPoly_def]
  exact sum_congr rfl fun k hk ↦ by rw [sampleDFT_bandTrigPoly N d hk]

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
  simp_rw [sampleDFT_def]
  rw [← hΦ]
  -- reindex the band by the residues modulo `2N`; the summand is a function of the residue
  refine (Int.sum_Ico_intCast_eq_sum_zmod (-(N : ℤ)) fun x : ZMod (2 * N) ↦
    ((2 * N : ℕ) : ℂ)⁻¹ * ZMod.dft Φ x * ZMod.stdAddChar (j * x)).trans ?_
  rw [← h]
  exact sum_congr rfl fun x _ ↦ by
    rw [smul_eq_mul, mul_comm x j, mul_assoc, mul_comm (ZMod.dft Φ x)]

/-- **Trigonometric interpolation**: for `N ≥ 1`, the interpolant `I_N u` agrees with `u` at the
`2N` nodes `πj/N`, `j < 2N`, and every trigonometric polynomial on the band `-N ≤ k < N` that
agrees with `u` at the nodes has the coefficients `cₖ` of `I_N u`. -/
theorem trigInterp_interpolates_and_unique {N : ℕ} [NeZero N] (u : ℝ → ℂ) :
    (∀ j < 2 * N, trigInterp N u (π * j / N) = u (π * j / N)) ∧
      ∀ d : ℤ → ℂ, (∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) →
        ∀ k ∈ band N, d k = sampleDFT (2 * N) u k := by
  refine ⟨fun j hj ↦ ?_, fun d hd k hk ↦ ?_⟩
  · have h := trigInterp_node N u (j : ZMod (2 * N))
    rwa [ZMod.val_natCast_of_lt hj] at h
  · rw [← sampleDFT_bandTrigPoly N d hk,
      sampleDFT_congr (2 * N) (by simpa only [node_eq] using hd)]

end TauCeti
