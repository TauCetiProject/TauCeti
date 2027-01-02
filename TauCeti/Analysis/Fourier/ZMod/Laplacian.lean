/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LatticeGreen
public import TauCeti.Analysis.Fourier.ZMod.Pi

import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The lattice Laplacian on the discrete torus

On the discrete torus `(ℤ/N)^d`, the type `Fin d → ZMod N`, the lattice Laplacian acts on the
character with frequency `k` as multiplication by the symbol `E(p) = 2 ∑ⱼ (1 - cos pⱼ)` at the dual
point `p = (2π / N) k`. In terms of the quadratic form, the discrete Fourier transform `ZMod.piDFT`
diagonalizes the squared differences of neighbours:

`∑ₓ ∑ⱼ (φ_x - φ_{x + e_j})² = N^{-d} ∑ₖ E((2π / N) k) |φ̂(k)|²`.

## Main declarations

* `TauCeti.torusSymbol k`: the symbol of the lattice Laplacian at the dual point `(2π / N) k`. It is
  `∑ⱼ |e^{i pⱼ} - 1|²` (`TauCeti.torusSymbol_eq_sum_norm_sq`), and it vanishes only at `k = 0`
  (`TauCeti.torusSymbol_eq_zero_iff`).
* `TauCeti.torusSymbol_two_mul_modulus`: for the modulus `2 L` the dual point is `(π / L) k`.
* `TauCeti.torusSymbol_natCast_self`: the value `4 d` at the dual point `(π, …, π)`.
* `TauCeti.sum_sum_sq_sub_eq_sum_torusSymbol_mul`: the diagonal form of the squared differences.
-/

public section

noncomputable section

open Finset

namespace TauCeti

variable {d N : ℕ}

/-- The **symbol of the lattice Laplacian on the dual torus**: the value
`E(p) = 2 ∑ⱼ (1 - cos pⱼ)` at the dual point `p = (2π / N) k`. -/
def torusSymbol (k : Fin d → ZMod N) : ℝ :=
  latticeLaplacianSymbol fun j ↦ 2 * Real.pi * (k j).val / N

theorem torusSymbol_eq_latticeLaplacianSymbol (k : Fin d → ZMod N) :
    torusSymbol k = latticeLaplacianSymbol fun j ↦ 2 * Real.pi * (k j).val / N := by
  rw [torusSymbol]

/-- For the modulus `2 L`, the symbol is taken at the dual point `p = (π / L) k`. -/
theorem torusSymbol_two_mul_modulus {L : ℕ} (k : Fin d → ZMod (2 * L)) :
    torusSymbol k = latticeLaplacianSymbol fun j ↦ Real.pi * (k j).val / L := by
  simp only [torusSymbol, Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
    mul_div_mul_left _ _ (two_ne_zero (α := ℝ))]

theorem torusSymbol_def (k : Fin d → ZMod N) :
    torusSymbol k = 2 * ∑ j, (1 - Real.cos (2 * Real.pi * (k j).val / N)) := by
  rw [torusSymbol, latticeLaplacianSymbol_def]

theorem torusSymbol_nonneg (k : Fin d → ZMod N) : 0 ≤ torusSymbol k := by
  rw [torusSymbol]
  exact latticeLaplacianSymbol_nonneg _

@[simp]
theorem torusSymbol_zero : torusSymbol (0 : Fin d → ZMod N) = 0 := by
  simp only [torusSymbol_def, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div,
    Real.cos_zero, sub_self, sum_const_zero]

variable [NeZero N]

/-- The symbol as a sum of squared chords of the unit circle, `E(p) = ∑ⱼ |e^{i pⱼ} - 1|²`. -/
theorem torusSymbol_eq_sum_norm_sq (k : Fin d → ZMod N) :
    torusSymbol k = ∑ j, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 := by
  simp only [torusSymbol_def, mul_sum, ZMod.norm_stdAddChar_sub_one_sq]

omit [NeZero N] in
@[simp]
theorem torusSymbol_neg (k : Fin d → ZMod N) : torusSymbol (-k) = torusSymbol k := by
  rcases eq_zero_or_neZero N with rfl | _
  · simp only [torusSymbol_def, Nat.cast_zero, div_zero]
  have h (z : ℂ) : ‖starRingEnd ℂ z - 1‖ = ‖z - 1‖ := by
    rw [← Complex.norm_conj (z - 1), map_sub, map_one]
  simp only [torusSymbol_eq_sum_norm_sq, Pi.neg_apply, AddChar.map_neg_eq_conj, h]

/-- On the dual torus the symbol of the lattice Laplacian vanishes only at `0`. -/
@[simp]
theorem torusSymbol_eq_zero_iff {k : Fin d → ZMod N} : torusSymbol k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, torusSymbol_zero]⟩
  rw [torusSymbol_eq_sum_norm_sq, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  funext j
  have hj : ZMod.stdAddChar (k j) = 1 :=
    sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (h j (mem_univ j))))
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N)),
    ZMod.injective_stdAddChar.eq_iff] at hj
  exact hj

theorem torusSymbol_pos {k : Fin d → ZMod N} (hk : k ≠ 0) : 0 < torusSymbol k :=
  (torusSymbol_nonneg k).lt_of_ne' (torusSymbol_eq_zero_iff.not.mpr hk)

/-- At the dual point `(π, …, π)` the symbol of the lattice Laplacian is `4 d`. -/
theorem torusSymbol_natCast_self (d L : ℕ) [NeZero L] :
    torusSymbol (fun _ : Fin d ↦ ((L : ℕ) : ZMod (2 * L))) = 4 * d := by
  have h : ‖(-1 : ℂ) - 1‖ = 2 := by
    have h2 : (-1 : ℂ) - 1 = -2 := by norm_num
    rw [h2, norm_neg, Complex.norm_ofNat]
  simp only [torusSymbol_eq_sum_norm_sq, ZMod.stdAddChar_natCast_self, h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The discrete Fourier transform diagonalizes the squared differences.** For a real function `φ`
on the torus `T = (ℤ/N)^d`, `∑ₓ ∑ⱼ (φ_x - φ_{x + e_j})² = |T|⁻¹ ∑ₖ E(k) |φ̂(k)|²`. -/
theorem sum_sum_sq_sub_eq_sum_torusSymbol_mul (φ : (Fin d → ZMod N) → ℝ) :
    ∑ x, ∑ j, (φ x - φ (x + Pi.single j 1)) ^ 2 =
      (Fintype.card (Fin d → ZMod N) : ℝ)⁻¹ *
        ∑ k, torusSymbol k * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
  have hcard : (Fintype.card (Fin d → ZMod N) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hj (j : Fin d) : (N : ℝ) ^ Fintype.card (Fin d) *
      ∑ x, (φ x - φ (x + Pi.single j 1)) ^ 2 =
        ∑ k, ‖ZMod.stdAddChar (k j) - 1‖ ^ 2 * ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 := by
    have h := ZMod.sum_norm_sub_comp_add_right_sq (fun x ↦ (φ x : ℂ)) (Pi.single j 1)
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      single_one_dotProduct] using h
  rw [eq_inv_mul_iff_mul_eq₀ hcard, Fintype.card_fun, ZMod.card, Nat.cast_pow, sum_comm, mul_sum]
  simp only [hj, torusSymbol_eq_sum_norm_sq, sum_mul]
  exact sum_comm

end TauCeti
