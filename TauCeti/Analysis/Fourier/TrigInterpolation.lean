/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Aliasing
public import TauCeti.Analysis.Fourier.BandTrigPoly
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp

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
coefficients of `u` on `[0, 2π]`, so the aliasing formula expresses them as the sums of the
aliases `c_{k + 2Nr}(u)`, `r ∈ ℤ`; this is how the interpolation error is estimated.

## Main definitions

* `TauCeti.trigInterpCoeff N u k`: the discrete coefficient `aₖ`.
* `TauCeti.trigInterp N u`: the trigonometric interpolant `I_N u` on the band.

## Main results

* `TauCeti.trigInterpCoeff_bandTrigPoly`: the discrete coefficients of a trigonometric polynomial
  on the band are its coefficients.
* `TauCeti.trigInterp_apply_node`: `I_N u` interpolates `u` at the nodes `πj/N`, `j < 2N`.
* `TauCeti.trigInterp_interpolates_and_unique`: interpolation and uniqueness together.
* `TauCeti.trigInterp_bandTrigPoly`: `I_N` reproduces trigonometric polynomials on the band.
* `TauCeti.hasSum_trigInterpCoeff`: the aliasing formula for the coefficients of `I_N u`.

## References

* C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods: Fundamentals in
  Single Domains*, Springer, 2006, (2.1.25) and (2.1.28), p. 48.
* R. Kress, *Numerical Analysis*, Springer, 1998, §11.3, p. 204.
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

/-- The discrete coefficients depend on `u` only through its values at the nodes. -/
theorem trigInterpCoeff_congr {N : ℕ} {u v : ℝ → ℂ}
    (h : ∀ j < 2 * N, u (π * j / N) = v (π * j / N)) (k : ℤ) :
    trigInterpCoeff N u k = trigInterpCoeff N v k := by
  simp_rw [trigInterpCoeff_def]
  congr 1
  exact sum_congr rfl fun j hj ↦ by rw [h j (mem_range.1 hj)]

/-- The discrete coefficients of `u` are the trapezoidal values of its Fourier coefficients on
`[0, 2π]` from the `2N` samples `u (2πj/(2N))`. -/
theorem trigInterpCoeff_eq_sampleDFT (N : ℕ) [NeZero N] (u : ℝ → ℂ) (k : ℤ) :
    trigInterpCoeff N u k = sampleDFT (2 * N) u k := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [trigInterpCoeff_def, sampleDFT_def, ZMod.dft_apply]
  congr 1
  refine sum_nbij' (fun j ↦ (j : ZMod (2 * N))) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun i _ ↦ mem_range.2 (ZMod.val_lt i)) (fun j hj ↦ ZMod.val_cast_of_lt (mem_range.1 hj))
    (fun i _ ↦ ZMod.natCast_zmod_val i) fun j hj ↦ ?_
  rw [ZMod.val_cast_of_lt (mem_range.1 hj), smul_eq_mul, mul_comm,
    show -((j : ZMod (2 * N)) * (k : ZMod (2 * N))) = ((-(j * k) : ℤ) : ZMod (2 * N)) by
      push_cast; ring,
    ZMod.stdAddChar_coe]
  congr 2 <;> push_cast <;> field_simp

/-! ### Orthogonality of the exponentials at the nodes and on the band -/

/-- The sum of `e^{imxⱼ}` over the `2N` nodes `xⱼ = πj/N` is `2N` if `2N ∣ m` and `0`
otherwise. -/
private theorem sum_range_exp_node (N : ℕ) (m : ℤ) :
    ∑ j ∈ range (2 * N), cexp (m * (π * j / N : ℝ) * I) =
      if ((2 * N : ℕ) : ℤ) ∣ m then ((2 * N : ℕ) : ℂ) else 0 := by
  rw [← sum_range_exp_two_pi_I_add_mul_div (2 * N) 0 m]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  congr 1
  push_cast
  field_simp
  ring

/-- The sum of `e^{ikπm/N}` over the band `-N ≤ k < N` is `2N` if `2N ∣ m` and `0` otherwise. -/
private theorem sum_band_exp (N : ℕ) (m : ℤ) :
    ∑ k ∈ band N, cexp (k * (π * m / N : ℝ) * I) =
      if ((2 * N : ℕ) : ℤ) ∣ m then ((2 * N : ℕ) : ℂ) else 0 := by
  rw [← sum_range_exp_two_pi_I_add_mul_div (2 * N) (-N) m]
  refine (sum_nbij' (fun k ↦ (k + N).toNat) (fun r : ℕ ↦ (r : ℤ) + -(N : ℤ)) (fun k hk ↦ ?_)
    (fun r hr ↦ ?_) (fun k hk ↦ ?_) (fun r _ ↦ ?_) fun k hk ↦ ?_)
  · rw [mem_band] at hk
    rw [mem_range]
    omega
  · rw [mem_band]
    have := mem_range.1 hr
    omega
  · rw [mem_band] at hk
    omega
  · simp
  · rw [mem_band] at hk
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hk' : (((k + N).toNat : ℕ) : ℤ) = k + N := Int.toNat_of_nonneg (by omega)
    congr 1
    rw [show ((((k + N).toNat : ℕ) : ℝ)) = ((k + N : ℤ) : ℝ) by exact_mod_cast hk']
    push_cast
    field_simp
    ring

/-! ### Interpolation and uniqueness -/

/-- **Discrete orthogonality.** The discrete coefficients of a trigonometric polynomial on the
band are its coefficients: `aₖ = dₖ` for `u = ∑_{k' ∈ band N} dₖ' e^{ik'x}` and `k` in the band. -/
theorem trigInterpCoeff_bandTrigPoly {N : ℕ} (d : ℤ → ℂ) {k : ℤ} (hk : k ∈ band N) :
    trigInterpCoeff N (bandTrigPoly N d) k = d k := by
  have h2N : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by rw [mem_band] at hk; omega)
  -- the sum over the nodes of `e^{i(k' - k)xⱼ}` vanishes unless `k' = k`
  have hnode (k' : ℤ) (hk' : k' ∈ band N) :
      ∑ j ∈ range (2 * N), cexp (k' * (π * j / N : ℝ) * I) * cexp (-(k * (π * j / N : ℝ) * I)) =
        if k' = k then ((2 * N : ℕ) : ℂ) else 0 := by
    have hiff : ((2 * N : ℕ) : ℤ) ∣ k' - k ↔ k' = k := by
      rw [mem_band] at hk hk'
      refine ⟨fun hd ↦ sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd ?_), fun h ↦ by simp [h]⟩
      rw [abs_lt]
      push_cast
      omega
    refine (sum_congr rfl fun j _ ↦ ?_).trans
      ((sum_range_exp_node N (k' - k)).trans (if_congr hiff rfl rfl))
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hsum : ∑ j ∈ range (2 * N), bandTrigPoly N d (π * j / N) *
      cexp (-(k * (π * j / N : ℝ) * I)) = ∑ k' ∈ band N, d k' *
        if k' = k then ((2 * N : ℕ) : ℂ) else 0 := by
    refine Eq.trans ?_ (sum_congr rfl fun k' hk' ↦ congrArg (d k' * ·) (hnode k' hk'))
    simp_rw [bandTrigPoly_def, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [trigInterpCoeff_def, hsum, Finset.sum_eq_single_of_mem k hk fun k' _ hk' ↦ by simp [hk']]
  simp only [↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ h2N, mul_one]

/-- **Interpolation.** The trigonometric interpolant `I_N u` takes the value `u (πj/N)` at each
node `πj/N`, `j < 2N`. -/
theorem trigInterp_apply_node {N : ℕ} (u : ℝ → ℂ) {j : ℕ} (hj : j < 2 * N) :
    trigInterp N u (π * j / N) = u (π * j / N) := by
  have h2N : ((2 * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the sum over the band of `e^{ik(xⱼ - xⱼ')}` vanishes unless `j' = j`
  have hband (j' : ℕ) (hj' : j' < 2 * N) :
      ∑ k ∈ band N, cexp (-(k * (π * j' / N : ℝ) * I)) * cexp (k * (π * j / N : ℝ) * I) =
        if j' = j then ((2 * N : ℕ) : ℂ) else 0 := by
    have hiff : ((2 * N : ℕ) : ℤ) ∣ (j - j' : ℤ) ↔ j' = j := by
      refine ⟨fun hd ↦ ?_, fun h ↦ by simp [h]⟩
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; push_cast; omega)
      omega
    refine (sum_congr rfl fun k _ ↦ ?_).trans
      ((sum_band_exp N (j - j')).trans (if_congr hiff rfl rfl))
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have hsum : ∑ k ∈ band N, trigInterpCoeff N u k * cexp (k * (π * j / N : ℝ) * I) =
      ((2 * N : ℕ) : ℂ)⁻¹ * ∑ j' ∈ range (2 * N), u (π * j' / N) *
        if j' = j then ((2 * N : ℕ) : ℂ) else 0 := by
    refine Eq.trans ?_ (congrArg _ (sum_congr rfl fun j' hj' ↦
      congrArg (u (π * j' / N) * ·) (hband j' (mem_range.1 hj'))))
    simp_rw [trigInterpCoeff_def, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [trigInterp_def, bandTrigPoly_def, hsum,
    Finset.sum_eq_single_of_mem j (mem_range.2 hj) fun j' _ hj' ↦ by simp [hj']]
  simp only [↓reduceIte]
  rw [mul_left_comm, inv_mul_cancel₀ h2N, mul_one]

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
