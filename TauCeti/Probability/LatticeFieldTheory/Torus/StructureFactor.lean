/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Torus.Basic

/-!
# The structure factor of a lattice field on the discrete torus

The structure factor of the periodic Gibbs measure on `T_L = (ℤ/2Lℤ)^d` is the Fourier transform of
its two-point function,

`S_L(p) = ∑ₓ e^{i p·x} ⟨φ_0 φ_x⟩`, at the dual point `p = (π / L) k`, `k ∈ T_L`.

The two-point function is even in `x`, so the sum is real, and it is defined here with cosines. If
the spins are square integrable, translation invariance gives

`S_L(p) = |T_L|⁻¹ ⟨|∑ₓ φ_x e^{-i p·x}|²⟩`.

So the structure factor is nonnegative, and at `p = 0` it is `|T_L|⁻¹ ⟨(∑ₓ φ_x)²⟩`. For an
admissible single-site measure `ρ` the square integrability is
`IsAdmissible.memLp_eval_gibbsMeasure`. It cannot be dropped: independent spins with nonzero mean
and infinite second moment have `⟨φ_0 φ_x⟩ = ⟨φ_0⟩²` for `x ≠ 0`, and the integral `⟨φ_0²⟩` has the
value `0` by convention, so the sum is negative at every `p ≠ 0`.

## Main declarations

* `TauCeti.LatticeFieldTheory.structureFactor d L J ρ k`: the structure factor at `(π / L) k`.
* `TauCeti.LatticeFieldTheory.ofReal_structureFactor`: it is the sum with the complex characters.
* `TauCeti.LatticeFieldTheory.structureFactor_neg`: it is even in `k`.
* `TauCeti.LatticeFieldTheory.ofReal_structureFactor_eq_piDFT`: it is the transform `ZMod.piDFT` of
  the two-point function, so `ZMod.piDFT_symm_apply` recovers the two-point function from it.
* `TauCeti.LatticeFieldTheory.structureFactor_eq_integral_norm_sq`: it is the normalized second
  moment of the Fourier transform of the field.
* `TauCeti.LatticeFieldTheory.structureFactor_nonneg` and
  `TauCeti.LatticeFieldTheory.structureFactor_zero`: positivity, and the value at `0`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (5.5)–(5.8).
* R. Peled, Y. Spinka, *Lectures on the spin and loop O(n) models*, Section 2.7.1.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace TauCeti.LatticeFieldTheory

variable {d L : ℕ} [NeZero L]

/-- The **structure factor** of the periodic Gibbs measure at the dual point `p = (π / L) k`: the
Fourier transform `∑ₓ e^{i p·x} ⟨φ_0 φ_x⟩` of the two-point function, written with cosines because
the two-point function is even in `x`. -/
def structureFactor (d L : ℕ) [NeZero L] (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) : ℝ :=
  ∑ x : Fin d → ZMod (2 * L), Real.cos (Real.pi * (∑ j, ((k j).val : ℝ) * (x j).val) / L) *
    ∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ

/-- The defining formula of the structure factor. -/
theorem structureFactor_def (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) :
    structureFactor d L J ρ k =
      ∑ x : Fin d → ZMod (2 * L), Real.cos (Real.pi * (∑ j, ((k j).val : ℝ) * (x j).val) / L) *
        ∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ := by
  rw [structureFactor]

/-- The structure factor with the real parts of the characters of the torus. -/
private theorem structureFactor_eq_sum_re (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) :
    structureFactor d L J ρ k =
      ∑ x, (ZMod.stdAddChar (x ⬝ᵥ k)).re * ∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ := by
  -- With the modulus `2 L`, the angle `2π v / N` is `π v / L`.
  have h (v : ℝ) : 2 * Real.pi * v / ((2 * L : ℕ) : ℝ) = Real.pi * v / L := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_div_mul_left _ _ two_ne_zero]
  simp only [structureFactor_def, dotProduct_comm _ k, ZMod.re_stdAddChar_dotProduct, h]

/-- **The structure factor is real.** The Fourier transform `∑ₓ e^{i p·x} ⟨φ_0 φ_x⟩` of the
two-point function, with complex exponentials, is the real number `structureFactor d L J ρ k`. No
integrability is needed. -/
theorem ofReal_structureFactor (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) :
    (structureFactor d L J ρ k : ℂ) =
      ∑ x, ZMod.stdAddChar (x ⬝ᵥ k) * ((∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ : ℝ) : ℂ) := by
  set Z : ℂ := ∑ x, ZMod.stdAddChar (x ⬝ᵥ k) * ((∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ : ℝ) : ℂ)
    with hZ
  have hre : Z.re = structureFactor d L J ρ k := by
    rw [hZ, structureFactor_eq_sum_re, Complex.re_sum]
    exact sum_congr rfl fun x _ ↦ Complex.re_mul_ofReal _ _
  -- Substituting `-x` for `x` conjugates the characters and preserves the two-point function.
  have hconj : conj Z = Z := by
    calc conj Z = ∑ x, ZMod.stdAddChar (-x ⬝ᵥ k) *
          ((∫ φ, φ 0 * φ (-x) ∂torusGibbs d L J ρ : ℝ) : ℂ) := by
          rw [hZ, map_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, neg_dotProduct,
            integral_zero_mul_neg_torusGibbs]
      _ = Z := Fintype.sum_equiv (Equiv.neg _) _ _ fun x ↦ by rw [Equiv.neg_apply]
  rw [← hre]
  exact Complex.conj_eq_iff_re.mp hconj

/-- The structure factor is even on the dual torus. -/
@[simp]
theorem structureFactor_neg (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) :
    structureFactor d L J ρ (-k) = structureFactor d L J ρ k := by
  simp only [structureFactor_eq_sum_re, dotProduct_neg, AddChar.map_neg_eq_conj, Complex.conj_re]

/-- **The structure factor is the discrete Fourier transform of the two-point function.** The sign
of the frequency does not matter, because the structure factor is even. -/
theorem ofReal_structureFactor_eq_piDFT (J : ℝ) (ρ : Measure ℝ) (k : Fin d → ZMod (2 * L)) :
    (structureFactor d L J ρ k : ℂ) =
      ZMod.piDFT (fun x ↦ ((∫ φ, φ 0 * φ x ∂torusGibbs d L J ρ : ℝ) : ℂ)) k := by
  simp only [← structureFactor_neg J ρ k, ofReal_structureFactor, ZMod.piDFT_apply, dotProduct_neg,
    smul_eq_mul]

/-- **The structure factor as a second moment.** If the spins are square integrable, the structure
factor is `|T_L|⁻¹ ⟨|∑ₓ φ_x e^{-i p·x}|²⟩`. For an admissible `ρ` the hypothesis is
`IsAdmissible.memLp_eval_gibbsMeasure`. -/
theorem structureFactor_eq_integral_norm_sq {J : ℝ} {ρ : Measure ℝ}
    (h : MemLp (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ 0) 2 (torusGibbs d L J ρ))
    (k : Fin d → ZMod (2 * L)) :
    structureFactor d L J ρ k = (Fintype.card (Fin d → ZMod (2 * L)) : ℝ)⁻¹ *
      ∫ φ, ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 ∂torusGibbs d L J ρ := by
  have hcard : (Fintype.card (Fin d → ZMod (2 * L)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint (x y : Fin d → ZMod (2 * L)) : Integrable
      (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦
        (ZMod.stdAddChar ((y - x) ⬝ᵥ k)).re * (φ x * φ y)) (torusGibbs d L J ρ) :=
    ((memLp_eval_torusGibbs h x).integrable_mul (memLp_eval_torusGibbs h y)).const_mul _
  rw [eq_inv_mul_iff_mul_eq₀ hcard]
  symm
  calc ∫ φ, ‖ZMod.piDFT (fun x ↦ (φ x : ℂ)) k‖ ^ 2 ∂torusGibbs d L J ρ
      = ∫ φ, ∑ x, ∑ y, (ZMod.stdAddChar ((y - x) ⬝ᵥ k)).re * (φ x * φ y)
          ∂torusGibbs d L J ρ := by
        simp only [ZMod.norm_sq_piDFT_ofReal]
    _ = ∑ x, ∑ y, (ZMod.stdAddChar ((y - x) ⬝ᵥ k)).re *
          ∫ φ, φ x * φ y ∂torusGibbs d L J ρ := by
        rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [integral_finsetSum _ fun y _ ↦ hint x y]
        exact sum_congr rfl fun y _ ↦ integral_const_mul _ _
    _ = ∑ x, ∑ y, (ZMod.stdAddChar ((y - x) ⬝ᵥ k)).re *
          ∫ φ, φ 0 * φ (y - x) ∂torusGibbs d L J ρ :=
        sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
          rw [integral_mul_torusGibbs J ρ x y]
    _ = ∑ _x : Fin d → ZMod (2 * L), structureFactor d L J ρ k := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [structureFactor_eq_sum_re]
        exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun y ↦ by rw [Equiv.subRight_apply]
    _ = Fintype.card (Fin d → ZMod (2 * L)) * structureFactor d L J ρ k := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Positivity of the structure factor**, for square integrable spins. -/
theorem structureFactor_nonneg {J : ℝ} {ρ : Measure ℝ}
    (h : MemLp (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ 0) 2 (torusGibbs d L J ρ))
    (k : Fin d → ZMod (2 * L)) : 0 ≤ structureFactor d L J ρ k := by
  rw [structureFactor_eq_integral_norm_sq h]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- At the zero frequency, for square integrable spins, the structure factor is the normalized
second moment of the total spin, `S_L(0) = |T_L|⁻¹ ⟨(∑ₓ φ_x)²⟩`. -/
theorem structureFactor_zero {J : ℝ} {ρ : Measure ℝ}
    (h : MemLp (fun φ : (Fin d → ZMod (2 * L)) → ℝ ↦ φ 0) 2 (torusGibbs d L J ρ)) :
    structureFactor d L J ρ 0 = (Fintype.card (Fin d → ZMod (2 * L)) : ℝ)⁻¹ *
      ∫ φ, (∑ x, φ x) ^ 2 ∂torusGibbs d L J ρ := by
  rw [structureFactor_eq_integral_norm_sq h]
  simp only [ZMod.piDFT_apply_zero, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

end TauCeti.LatticeFieldTheory
