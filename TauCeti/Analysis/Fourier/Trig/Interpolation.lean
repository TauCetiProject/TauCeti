/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Trig.Sampling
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
polynomial on the band are its coefficients: finite aliasing groups frequencies modulo `2N`,
and `ZMod.dft.apply_symm_apply` recovers the grouped coefficients.
The band is half-open: the symmetric band `-N ≤ k ≤ N` has `2N + 1` frequencies, and
`exp (iNx) - exp (-iNx)` vanishes at every node.

The band `TauCeti.band` and its synthesis operator `TauCeti.bandTrigPoly` come from
`TauCeti.Analysis.Fourier.Trig.Polynomial`.

## Main definitions

* `TauCeti.trigInterp N u`: the trigonometric interpolant `I_N u`.

## Main results

* `TauCeti.sampleDFT_two_mul_eq_sum`: `cₖ = (2N)⁻¹ ∑_{j < 2N} u(πj/N) exp (-ikπj/N)`.
* `TauCeti.trigInterp_apply_node`: the interpolant agrees with the function at every node.
* `TauCeti.sampleDFT_bandTrigPoly`: the coefficients of a trigonometric polynomial on the
  band are recovered from its values at the nodes.
* `TauCeti.trigInterp_interpolates_and_unique`: `I_N u` interpolates `u` at the `2N` nodes, and it
  is the only trigonometric polynomial on the band that does.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.25) and (2.1.28), p. 48.
* R. Kress, *Linear Integral Equations*, 3rd ed., Applied Mathematical Sciences 82,
  Springer, 2014, §11.3, pp. 204–205.
* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorems (2.3.1.5) and (2.3.1.9), pp. 76–77.
-/

public section

open Complex Real Finset

namespace TauCeti

/-! ### The band as a residue system -/

/-- Distinct frequencies in the interpolation band remain distinct modulo `2N`. -/
theorem injOn_intCast_band (N : ℕ) :
    Set.InjOn (Int.cast : ℤ → ZMod (2 * N)) ↑(band N) := by
  by_cases hN : N = 0
  · simp [hN, band_def]
  · have : NeZero N := ⟨hN⟩
    simpa only [band_def, coe_Ico] using
      (CharP.intCast_injOn_Ico_iff (ZMod (2 * N)) (2 * N) (-(N : ℤ)) N).2 (by omega)

/-- Summing a function of the residue over the interpolation band sums each residue once. -/
theorem sum_band_intCast_eq_sum_zmod (N : ℕ) [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod (2 * N) → M) : ∑ k ∈ band N, f k = ∑ r : ZMod (2 * N), f r := by
  have h : -(N : ℤ) + (2 * N : ℕ) = N := by omega
  simpa only [band_def, h] using Int.sum_Ico_intCast_eq_sum_zmod (-(N : ℤ)) f

/-! ### The interpolant -/

/-- The trigonometric interpolant `I_N u = ∑_{k ∈ band N} cₖ exp (ikx)` of `u` at the `2N` nodes
`πj/N`. -/
noncomputable def trigInterp (N : ℕ) [NeZero N] (u : ℝ → ℂ) : ℝ → ℂ :=
  bandTrigPoly N (sampleDFT (2 * N) u)

/-- The defining formula of `trigInterp`. -/
theorem trigInterp_def (N : ℕ) [NeZero N] (u : ℝ → ℂ) :
    trigInterp N u = bandTrigPoly N (sampleDFT (2 * N) u) := (rfl)

/-- The trigonometric interpolant is continuous for every sampled function. -/
@[fun_prop]
theorem continuous_trigInterp (N : ℕ) [NeZero N] (u : ℝ → ℂ) :
    Continuous (trigInterp N u) := by
  rw [trigInterp_def]
  exact continuous_bandTrigPoly _ _

/-- Interpolation of the zero function vanishes. -/
@[simp]
theorem trigInterp_zero (N : ℕ) [NeZero N] : trigInterp N 0 = 0 := by
  have h : sampleDFT (2 * N) 0 = 0 := funext (sampleDFT_zero (2 * N))
  simp only [trigInterp_def, bandTrigPoly_def, h, trigPoly_zero]

/-- Trigonometric interpolation is additive. -/
theorem trigInterp_add (N : ℕ) [NeZero N] (u v : ℝ → ℂ) :
    trigInterp N (u + v) = trigInterp N u + trigInterp N v := by
  have h : sampleDFT (2 * N) (u + v) = sampleDFT (2 * N) u + sampleDFT (2 * N) v :=
    funext (sampleDFT_add (2 * N) u v)
  simp only [trigInterp_def, bandTrigPoly_def, h, trigPoly_add]

/-- Trigonometric interpolation is homogeneous. -/
theorem trigInterp_smul (N : ℕ) [NeZero N] (c : ℂ) (u : ℝ → ℂ) :
    trigInterp N (c • u) = c • trigInterp N u := by
  have h : sampleDFT (2 * N) (c • u) = c • sampleDFT (2 * N) u :=
    funext (sampleDFT_smul (2 * N) c u)
  simp only [trigInterp_def, bandTrigPoly_def, h, trigPoly_smul]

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

/-- **Recovering the coefficients**: for `N ≥ 1`, the interpolation coefficients of a
trigonometric polynomial on the band are its coefficients there. -/
@[simp]
theorem sampleDFT_bandTrigPoly (N : ℕ) [NeZero N] (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    sampleDFT (2 * N) (bandTrigPoly N d) k = d k := by
  rw [bandTrigPoly_def, sampleDFT_trigPoly]
  rw [sum_eq_single_of_mem k hk]
  · simp
  · intro l hl hlk
    exact ite_eq_right fun h ↦ hlk (injOn_intCast_band N hl hk h)

/-- Interpolation reproduces every trigonometric polynomial on the band. -/
@[simp]
theorem trigInterp_bandTrigPoly (N : ℕ) [NeZero N] (d : ℤ → ℂ) :
    trigInterp N (bandTrigPoly N d) = bandTrigPoly N d := by
  rw [trigInterp_def, bandTrigPoly_def, bandTrigPoly_def]
  apply trigPoly_congr
  intro k hk
  simpa only [bandTrigPoly_def] using sampleDFT_bandTrigPoly N d hk

/-- Repeated interpolation on the same grid leaves the interpolant unchanged. -/
@[simp]
theorem trigInterp_idem (N : ℕ) [NeZero N] (u : ℝ → ℂ) :
    trigInterp N (trigInterp N u) = trigInterp N u := by
  rw [trigInterp_def N u, trigInterp_bandTrigPoly]

/-- At the nodes the interpolant is the inverse discrete Fourier transform of the transform of
the samples, that is the samples. -/
private theorem trigInterp_node (N : ℕ) [NeZero N] (u : ℝ → ℂ) (j : ZMod (2 * N)) :
    trigInterp N u (π * j.val / N) = u (π * j.val / N) := by
  set Φ : ZMod (2 * N) → ℂ := fun i ↦ u (2 * π * i.val / ((2 * N : ℕ) : ℝ)) with hΦ
  have hcoeff : (fun r : ZMod (2 * N) ↦ ∑ l ∈ band N,
      if (l : ZMod (2 * N)) = r then sampleDFT (2 * N) u l else 0) =
      ((2 * N : ℕ) : ℂ)⁻¹ • ZMod.dft Φ := by
    funext r
    simp only [sampleDFT_def, ← hΦ]
    simpa +contextual [Pi.single_apply, eq_comm, smul_eq_mul] using
      sum_band_intCast_eq_sum_zmod N
        (Pi.single r (((2 * N : ℕ) : ℂ)⁻¹ * ZMod.dft Φ r))
  rw [trigInterp_def, bandTrigPoly_def, ← node_eq, trigPoly_apply_node, hcoeff]
  simp [map_smul, smul_eq_mul, mul_assoc, hΦ, NeZero.ne]

/-- The interpolant agrees with the sampled function at every sampling node. -/
@[simp]
theorem trigInterp_apply_node (N : ℕ) [NeZero N] (u : ℝ → ℂ) {j : ℕ} (hj : j < 2 * N) :
    trigInterp N u (π * j / N) = u (π * j / N) := by
  have h := trigInterp_node N u (j : ZMod (2 * N))
  rwa [ZMod.val_natCast_of_lt hj] at h

/-- **Trigonometric interpolation**: for `N ≥ 1`, the interpolant `I_N u` agrees with `u` at the
`2N` nodes `πj/N`, `j < 2N`, and every trigonometric polynomial on the band `-N ≤ k < N` that
agrees with `u` at the nodes has the coefficients `cₖ` of `I_N u`. -/
theorem trigInterp_interpolates_and_unique {N : ℕ} [NeZero N] (u : ℝ → ℂ) :
    (∀ j < 2 * N, trigInterp N u (π * j / N) = u (π * j / N)) ∧
      ∀ d : ℤ → ℂ, (∀ j < 2 * N, bandTrigPoly N d (π * j / N) = u (π * j / N)) →
        ∀ k ∈ band N, d k = sampleDFT (2 * N) u k := by
  refine ⟨fun _ hj ↦ trigInterp_apply_node N u hj, fun d hd k hk ↦ ?_⟩
  rw [← sampleDFT_bandTrigPoly N d hk,
    sampleDFT_congr (2 * N) (by simpa only [node_eq] using hd)]

end TauCeti
