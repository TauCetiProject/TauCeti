/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.DedekindEta.Scaled.Kronecker
import TauCeti.NumberTheory.ModularForms.JacobiTheta.EtaQuotient
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale

/-!
# The theta multiplier on `Γ₀(4)`

For `θ(z) = jacobiTheta (2 * z)` on the upper half-plane `ℍ` and `γ = (a b; c d) ∈ Γ₀(4)`,
this file defines Shimura's phase `thetaMultiplierPhase d` (`ε_d = 1` for `d ≡ 1 (mod 4)`, `i`
for `d ≡ 3 (mod 4)`, and `0` for even `d`), defines the theta automorphy factor
`thetaAutomorphy γ z = θ(γ • z) / θ(z)`, and proves its explicit formula and square law:
* `thetaAutomorphy γ z = (thetaMultiplierPhase d)⁻¹ * (c / d) * √(c z + d)` for every
  `γ ∈ Γ₀(4)` (with the principal square root and `TauCeti.kroneckerSym`);
* `thetaAutomorphy γ z ^ 2 = χ₄(d) * (c z + d)` for every `γ ∈ Γ₀(4)`.

The proof writes `θ(z) = η(2z)⁵ / (η(z)² η(4z)²)` as a level-four eta quotient
(`TauCeti.jacobiTheta_two_mul_eq_etaQuotient`), applies its transformation law
`TauCeti.ModularForm.etaQuotient_smul`, and evaluates the three conjugate eta multipliers via the
Kronecker-symbol form `TauCeti.ModularForm.etaMultiplier_conjScaleGamma0_of_c_nonneg_of_odd_d`.
Passing from `γ` to `-γ` extends the formula from `c ≥ 0` to negative `c`.

## Main definitions

* `TauCeti.thetaMultiplierPhase`: the phase `ε_d` (`1` for `d ≡ 1 (mod 4)`, `i` for
  `d ≡ 3 (mod 4)`, and `0` for even `d`).
* `TauCeti.thetaAutomorphy`: the ratio `jacobiTheta (2 * (γ • z)) / jacobiTheta (2 * z)`.

## Main results

* `TauCeti.thetaMultiplierPhase_sq`, `TauCeti.inv_thetaMultiplierPhase_sq`:
  `ε_d² = ε_d⁻² = χ₄(d)` (using Lean's `0⁻¹ = 0` convention when `d` is even).
* `TauCeti.jacobiTheta_two_mul_smul`, `TauCeti.thetaAutomorphy_ne_zero`,
  `TauCeti.mdifferentiable_thetaAutomorphy`, `TauCeti.thetaAutomorphy_T`: ratio elimination,
  nonvanishing, and holomorphy of `thetaAutomorphy γ` for `γ : SL(2, ℤ)`, and the unit value
  `thetaAutomorphy ModularGroup.T z = 1`.
* `TauCeti.thetaAutomorphy_eq_of_mem_Gamma0`, `TauCeti.jacobiTheta_two_mul_smul_of_mem_Gamma0`:
  Shimura's formula for `j(γ, z)` and `θ(γ • z)` on `Γ₀(4)`.
* `TauCeti.thetaAutomorphy_sq_of_mem_Gamma0`: the square law `j(γ, z)² = χ₄(d) (c z + d)`.
* `TauCeti.norm_thetaAutomorphy_sq_of_mem_Gamma0`: its absolute value `|j(γ, z)|² = |c z + d|`.
* `TauCeti.jacobiThetaThree_sq_smul_of_mem_Gamma_two`,
  `TauCeti.jacobiThetaThree_sq_smul_of_mem_Gamma_four`: since `θ₃(0|τ) = θ(τ/2)`, conjugating by
  `diag(2, 1)` turns the square law into the weight-one law `θ₃(0|γ τ)² = χ₄(d) (c τ + d) θ₃(0|τ)²`
  for `γ ∈ Γ(2)`; on `Γ(4)` the character is trivial.

## References

* G. Shimura, *On modular forms of half integral weight*, Ann. of Math. **97** (1973),
  (1.9)–(1.11).
* H. Iwaniec, *Fourier coefficients of modular forms of half-integral weight*, Invent. Math. **87**
  (1987), §2, pp. 387–389.
-/

public section

open Complex CongruenceSubgroup
open scoped Manifold Real UpperHalfPlane MatrixGroups ModularForm

namespace TauCeti

/-! ### Shimura's phase `ε_d` -/

/-- **Shimura's theta multiplier phase** `ε_d`: `1` when `d ≡ 1 (mod 4)`, `i` when
`d ≡ 3 (mod 4)`, and `0` when `d` is even. -/
noncomputable def thetaMultiplierPhase (d : ℤ) : ℂ :=
  if d % 4 = 1 then 1 else if d % 4 = 3 then I else 0

/-- The defining formula of `TauCeti.thetaMultiplierPhase`. -/
theorem thetaMultiplierPhase_def (d : ℤ) :
    thetaMultiplierPhase d = if d % 4 = 1 then 1 else if d % 4 = 3 then I else 0 :=
  (rfl)

/-- `ε_d = 1` when `d ≡ 1 (mod 4)`. -/
theorem thetaMultiplierPhase_of_emod_eq_one {d : ℤ} (hd : d % 4 = 1) :
    thetaMultiplierPhase d = 1 := by
  simp [thetaMultiplierPhase_def, hd]

/-- `ε_d = i` when `d ≡ 3 (mod 4)`. -/
theorem thetaMultiplierPhase_of_emod_eq_three {d : ℤ} (hd : d % 4 = 3) :
    thetaMultiplierPhase d = I := by
  simp [thetaMultiplierPhase_def, hd]

/-- `ε_d = 0` when `d` is even. -/
theorem thetaMultiplierPhase_eq_zero_of_even {d : ℤ} (hd : Even d) :
    thetaMultiplierPhase d = 0 := by
  obtain ⟨k, rfl⟩ := hd
  rw [thetaMultiplierPhase_def]
  have h1 : (k + k) % 4 ≠ 1 := by omega
  have h3 : (k + k) % 4 ≠ 3 := by omega
  simp [h1, h3]

/-- `ε_0 = 0`. -/
@[simp]
theorem thetaMultiplierPhase_zero : thetaMultiplierPhase 0 = 0 :=
  thetaMultiplierPhase_eq_zero_of_even Even.zero

/-- `ε_1 = 1`. -/
@[simp]
theorem thetaMultiplierPhase_one : thetaMultiplierPhase 1 = 1 :=
  thetaMultiplierPhase_of_emod_eq_one (by norm_num)

/-- `ε_{-1} = i`. -/
@[simp]
theorem thetaMultiplierPhase_neg_one : thetaMultiplierPhase (-1) = I :=
  thetaMultiplierPhase_of_emod_eq_three (by norm_num)

/-- `thetaMultiplierPhase` depends only on `d` modulo `4`. -/
theorem thetaMultiplierPhase_congr {d d' : ℤ} (h : d ≡ d' [ZMOD 4]) :
    thetaMultiplierPhase d = thetaMultiplierPhase d' := by
  simp only [thetaMultiplierPhase_def, h.eq]

/-- `ε_d` vanishes exactly when `d` is even. -/
@[simp]
theorem thetaMultiplierPhase_eq_zero_iff {d : ℤ} :
    thetaMultiplierPhase d = 0 ↔ Even d := by
  refine ⟨fun h ↦ ?_, thetaMultiplierPhase_eq_zero_of_even⟩
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  have hmod := Int.odd_iff.mp hodd
  rw [thetaMultiplierPhase_def] at h
  split_ifs at h with h₁ h₃
  · exact one_ne_zero h
  · exact I_ne_zero h
  · omega

/-- `ε_d ≠ 0` exactly when `d` is odd. -/
theorem thetaMultiplierPhase_ne_zero_iff {d : ℤ} :
    thetaMultiplierPhase d ≠ 0 ↔ Odd d := by
  simp [ne_eq, ← Int.not_even_iff_odd]

/-- For odd `d`, `ε_d ≠ 0`. -/
theorem thetaMultiplierPhase_ne_zero {d : ℤ} (hd : Odd d) :
    thetaMultiplierPhase d ≠ 0 :=
  thetaMultiplierPhase_ne_zero_iff.mpr hd

/-- For every integer `d`, `ε_d² = χ₄(d)`. -/
@[simp]
theorem thetaMultiplierPhase_sq (d : ℤ) :
    thetaMultiplierPhase d ^ 2 = (ZMod.χ₄ (d : ZMod 4) : ℂ) := by
  rw [thetaMultiplierPhase_def, ZMod.χ₄_int_eq_if_mod_four]
  rcases Int.even_or_odd d with hd | hd
  · have h2 : d % 2 = 0 := Int.dvd_iff_emod_eq_zero.mp (even_iff_two_dvd.mp hd)
    have h1 : d % 4 ≠ 1 := by omega
    have h3 : d % 4 ≠ 3 := by omega
    simp [h2, h1, h3]
  · have hmod := Int.odd_iff.mp hd
    have h2 : d % 2 ≠ 0 := by omega
    have h4 : d % 4 = 1 ∨ d % 4 = 3 := by omega
    rcases h4 with h | h <;> simp [h2, h]

/-- For odd `d`, `‖ε_d‖ = 1`. -/
@[simp]
theorem norm_thetaMultiplierPhase {d : ℤ} (hd : Odd d) : ‖thetaMultiplierPhase d‖ = 1 := by
  have hmod := Int.odd_iff.mp hd
  rw [thetaMultiplierPhase_def]
  split_ifs with h₁ h₃
  · simp
  · simp
  · omega

/-- For odd `d`, `ε_d⁻¹` is `1` when `d ≡ 1 (mod 4)` and `-i` when `d ≡ 3 (mod 4)`. -/
theorem inv_thetaMultiplierPhase {d : ℤ} (hd : Odd d) :
    (thetaMultiplierPhase d)⁻¹ = if d % 4 = 1 then 1 else -I := by
  have hmod := Int.odd_iff.mp hd
  rw [thetaMultiplierPhase_def]
  split_ifs with h₁ h₃ <;> simp [inv_I]
  omega

/-- For every integer `d`, `(ε_d⁻¹)² = χ₄(d)` (using `0⁻¹ = 0` when `d` is even). -/
theorem inv_thetaMultiplierPhase_sq (d : ℤ) :
    (thetaMultiplierPhase d)⁻¹ ^ 2 = (ZMod.χ₄ (d : ZMod 4) : ℂ) := by
  rw [inv_pow, thetaMultiplierPhase_sq]
  rcases ZMod.isQuadratic_χ₄ (d : ZMod 4) with h | h | h <;> simp [h]

/-- For every integer `d`, `ε_{-d} = i ε_d⁻¹` (using `0⁻¹ = 0` when `d` is even). -/
theorem thetaMultiplierPhase_neg (d : ℤ) :
    thetaMultiplierPhase (-d) = I * (thetaMultiplierPhase d)⁻¹ := by
  rcases Int.even_or_odd d with hd | hd
  · rw [thetaMultiplierPhase_eq_zero_of_even hd.neg, thetaMultiplierPhase_eq_zero_of_even hd,
      inv_zero, mul_zero]
  · have hmod := Int.odd_iff.mp hd
    rw [inv_thetaMultiplierPhase hd, thetaMultiplierPhase_def]
    split_ifs with h₁ h₃ h₄ <;> simp <;> omega

/-- For odd `d`, `ε_d ε_{-d} = i`. -/
theorem thetaMultiplierPhase_mul_neg {d : ℤ} (hd : Odd d) :
    thetaMultiplierPhase d * thetaMultiplierPhase (-d) = I := by
  rw [thetaMultiplierPhase_neg, ← mul_assoc, mul_comm (thetaMultiplierPhase d) I, mul_assoc,
    mul_inv_cancel₀ (thetaMultiplierPhase_ne_zero hd), mul_one]

/-- For every integer `d`, `(ε_{-d})⁻¹ = -i (-1 / d) ε_d⁻¹` (using `0⁻¹ = 0` when `d` is even). -/
theorem inv_thetaMultiplierPhase_neg (d : ℤ) :
    (thetaMultiplierPhase (-d))⁻¹ =
      -I * (kroneckerSym (-1) d : ℂ) * (thetaMultiplierPhase d)⁻¹ := by
  rcases Int.even_or_odd d with hd | hd
  · rw [thetaMultiplierPhase_eq_zero_of_even hd.neg, thetaMultiplierPhase_eq_zero_of_even hd,
      inv_zero, mul_zero]
  · rw [thetaMultiplierPhase_neg, mul_inv, inv_I, inv_inv, kroneckerSym_neg_one_left_of_odd hd,
      mul_assoc]
    congr 1
    exact (eq_mul_inv_iff_mul_eq₀ (thetaMultiplierPhase_ne_zero hd)).mpr
      (by rw [← sq, thetaMultiplierPhase_sq])

/-! ### The theta automorphy factor on `Γ₀(4)` -/

/-- **The theta automorphy factor** `j(γ, z) = θ(γ • z) / θ(z)` on `ℍ`, where
`θ(z) = jacobiTheta (2 * z)`. -/
noncomputable def thetaAutomorphy (γ : SL(2, ℤ)) (z : ℍ) : ℂ :=
  jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) / jacobiTheta (2 * (z : ℂ))

/-- The defining ratio of `TauCeti.thetaAutomorphy`. -/
theorem thetaAutomorphy_def (γ : SL(2, ℤ)) (z : ℍ) :
    thetaAutomorphy γ z =
      jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) / jacobiTheta (2 * (z : ℂ)) :=
  (rfl)

/-- Transformation of `jacobiTheta (2 * z)` in terms of `TauCeti.thetaAutomorphy`. -/
theorem jacobiTheta_two_mul_smul (γ : SL(2, ℤ)) (z : ℍ) :
    jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) = thetaAutomorphy γ z * jacobiTheta (2 * (z : ℂ)) := by
  rw [thetaAutomorphy_def, div_mul_cancel₀ _ (jacobiTheta_two_mul_ne_zero z)]

/-- `thetaAutomorphy γ z ≠ 0` for every `γ ∈ SL(2, ℤ)` and `z ∈ ℍ`. -/
@[simp]
theorem thetaAutomorphy_ne_zero (γ : SL(2, ℤ)) (z : ℍ) : thetaAutomorphy γ z ≠ 0 := by
  rw [thetaAutomorphy_def]
  exact div_ne_zero (jacobiTheta_two_mul_ne_zero (γ • z)) (jacobiTheta_two_mul_ne_zero z)

/-- For every `γ : SL(2, ℤ)`, `thetaAutomorphy γ` is holomorphic on `ℍ`. -/
theorem mdifferentiable_thetaAutomorphy (γ : SL(2, ℤ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (thetaAutomorphy γ) := by
  have hsmul : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ γ • z) :=
    UpperHalfPlane.mdifferentiable_smul
      (by simp : (0 : ℝ) < (Matrix.SpecialLinearGroup.mapGL ℝ γ).det.val)
  exact MDifferentiable.div (mdifferentiable_jacobiTheta_two_mul.comp hsmul)
    mdifferentiable_jacobiTheta_two_mul fun z ↦ jacobiTheta_two_mul_ne_zero z

/-- At the identity matrix, `j(1, z) = 1`. -/
@[simp]
theorem thetaAutomorphy_one (z : ℍ) : thetaAutomorphy 1 z = 1 := by
  rw [thetaAutomorphy_def, one_smul]
  exact div_self (jacobiTheta_two_mul_ne_zero z)

/-- At the translation matrix `T`, `j(T, z) = 1`. -/
@[simp]
theorem thetaAutomorphy_T (z : ℍ) : thetaAutomorphy ModularGroup.T z = 1 := by
  rw [thetaAutomorphy_def, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd,
    Complex.ofReal_one, mul_add, mul_one, jacobiTheta_two_add]
  exact div_self (jacobiTheta_two_mul_ne_zero z)

/-- Negating the matrix does not change the theta automorphy factor: `j(-γ, z) = j(γ, z)`. -/
@[simp]
theorem thetaAutomorphy_neg (γ : SL(2, ℤ)) (z : ℍ) :
    thetaAutomorphy (-γ) z = thetaAutomorphy γ z := by
  rw [thetaAutomorphy_def, ModularGroup.SL_neg_smul, ← thetaAutomorphy_def]

/-- The cocycle law for the theta automorphy factor:
`j(γ₁ * γ₂, z) = j(γ₁, γ₂ • z) * j(γ₂, z)`. -/
theorem thetaAutomorphy_mul (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    thetaAutomorphy (γ₁ * γ₂) z =
      thetaAutomorphy γ₁ (γ₂ • z) * thetaAutomorphy γ₂ z := by
  simp only [thetaAutomorphy_def, mul_smul]
  rw [div_mul_div_cancel₀ (jacobiTheta_two_mul_ne_zero (γ₂ • z))]

/-- Inversion law for the theta automorphy factor:
`j(γ⁻¹, γ • z) = j(γ, z)⁻¹`. -/
theorem thetaAutomorphy_inv_smul (γ : SL(2, ℤ)) (z : ℍ) :
    thetaAutomorphy γ⁻¹ (γ • z) = (thetaAutomorphy γ z)⁻¹ := by
  rw [thetaAutomorphy_def, thetaAutomorphy_def, inv_smul_smul, inv_div]

private theorem kroneckerSym_two_mul_e24 {d : ℤ} (hd : Odd d) :
    (kroneckerSym 2 d : ℂ) * ModularForm.e24 (3 * d - 3) = (thetaMultiplierPhase d)⁻¹ := by
  rw [kroneckerSym_two_left d, ZMod.χ₈_int_eq_if_mod_eight, inv_thetaMultiplierPhase hd]
  have h2 : d % 2 ≠ 0 := by
    obtain ⟨k, rfl⟩ := hd
    omega
  have hmod : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
    obtain ⟨k, rfl⟩ := hd
    omega
  rcases hmod with h | h | h | h
  · have he : 3 * d - 3 ≡ 0 [ZMOD 24] := by rw [Int.ModEq]; omega
    have h4 : d % 4 = 1 := by omega
    rw [ModularForm.e24_congr he, ModularForm.e24_zero]
    simp [h2, h, h4]
  · have he : 3 * d - 3 ≡ 6 [ZMOD 24] := by rw [Int.ModEq]; omega
    have h8 : d % 8 ≠ 1 ∧ d % 8 ≠ 7 := by omega
    have h4 : d % 4 ≠ 1 := by omega
    rw [ModularForm.e24_congr he, ModularForm.e24_six]
    simp [h2, h8, h4]
  · have he : 3 * d - 3 ≡ 12 * (1 : ℕ) [ZMOD 24] := by rw [Int.ModEq]; omega
    have h8 : d % 8 ≠ 1 ∧ d % 8 ≠ 7 := by omega
    have h4 : d % 4 = 1 := by omega
    rw [ModularForm.e24_congr he, ModularForm.e24_twelve_mul]
    simp [h2, h8, h4]
  · have he : 3 * d - 3 ≡ 12 * (1 : ℕ) + 6 [ZMOD 24] := by rw [Int.ModEq]; omega
    have h4 : d % 4 ≠ 1 := by omega
    rw [ModularForm.e24_congr he, ModularForm.e24_add, ModularForm.e24_twelve_mul,
      ModularForm.e24_six]
    simp [h2, h, h4]

private theorem prod_kroneckerSym_thetaEtaExp (t d : ℤ) :
    ∏ δ ∈ (4 : ℕ).divisors, (kroneckerSym ((4 / δ : ℕ) * t) d : ℂ) ^ thetaEtaExp δ =
      kroneckerSym 2 d * kroneckerSym (4 * t) d := by
  by_cases hcop : IsCoprime (4 * t) d
  · rw [prod_zpow_thetaEtaExp]
    simp only [Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat, one_mul]
    have hcop4 : (4 * t).gcd d = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
    have hcopt : t.gcd d = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (hcop.of_isCoprime_of_dvd_left (dvd_mul_left t 4))
    have hcop2 : (2 * t).gcd d = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (hcop.of_isCoprime_of_dvd_left ⟨2, by ring⟩)
    have hcop2d : (2 : ℤ).gcd d = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp (hcop.of_isCoprime_of_dvd_left ⟨2 * t, by ring⟩)
    have h4sq : (kroneckerSym (4 * t) d : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one hcop4
    have htsq : (kroneckerSym t d : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one hcopt
    have h2pow : (kroneckerSym (2 * t) d : ℂ) ^ 5 = (kroneckerSym (2 * t) d : ℂ) := by
      have hsq : (kroneckerSym (2 * t) d : ℂ) ^ 2 = 1 := sq_intCast_kroneckerSym_eq_one hcop2
      calc (kroneckerSym (2 * t) d : ℂ) ^ 5
          = ((kroneckerSym (2 * t) d : ℂ) ^ 2) ^ 2 * (kroneckerSym (2 * t) d : ℂ) := by ring
        _ = (kroneckerSym (2 * t) d : ℂ) := by rw [hsq, one_pow, one_mul]
    simp only [h4sq, htsq, h2pow, one_mul, div_one]
    rcases eq_or_ne d (-1) with rfl | hd1
    · have h4_neg : 4 * t < 0 ↔ 2 * t < 0 := by omega
      simp [kroneckerSym_neg_one_right, h4_neg]
    · have h2t : kroneckerSym (2 * t) d = kroneckerSym 2 d * kroneckerSym t d :=
        kroneckerSym_mul_left_of_ne_neg_one hd1 2 t
      have h4t : kroneckerSym (4 * t) d = kroneckerSym t d := by
        have hsq : 4 * t = t * 2 ^ 2 := by ring
        rw [hsq, kroneckerSym_mul_sq two_ne_zero hcop2d]
      rw [h2t, h4t, Int.cast_mul]
  · have hdvd (a : ℤ) (ha : ¬ IsCoprime a d) (h2t : a ∣ 2 * t) (h4t : a ∣ 4 * t) :
        kroneckerSym (2 * t) d = 0 ∧ kroneckerSym (4 * t) d = 0 :=
      ⟨kroneckerSym_eq_zero_iff.mpr fun h ↦
          ha ((Int.isCoprime_iff_gcd_eq_one.mpr h).of_isCoprime_of_dvd_left h2t),
       kroneckerSym_eq_zero_iff.mpr fun h ↦
          ha ((Int.isCoprime_iff_gcd_eq_one.mpr h).of_isCoprime_of_dvd_left h4t)⟩
    have hnot : ¬ IsCoprime (2 : ℤ) d ∨ ¬ IsCoprime t d :=
      not_and_or.mp fun ⟨h2, ht⟩ ↦
        hcop ((show (4 : ℤ) * t = 2 * (2 * t) by ring) ▸ h2.mul_left (h2.mul_left ht))
    obtain ⟨h2t, h4t⟩ := hnot.elim (fun h ↦ hdvd 2 h ⟨t, by ring⟩ ⟨2 * t, by ring⟩)
      (fun h ↦ hdvd t h ⟨2, by ring⟩ ⟨4, by ring⟩)
    rw [prod_zpow_thetaEtaExp]
    simp only [Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat, one_mul, h2t, h4t]
    simp

private theorem etaQuotientMultiplier_thetaEtaExp_of_nonneg {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 4) (hc : 0 ≤ γ 1 0) :
    ModularForm.etaQuotientMultiplier 4 thetaEtaExp ⟨γ, hγ⟩ =
      (thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) := by
  obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
  have ht' : γ 1 0 = 4 * t := by simpa using ht
  have hdo : Odd (γ 1 1) := CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0 (by decide) hγ
  have hE :
      ∑ δ ∈ (4 : ℕ).divisors,
        thetaEtaExp δ * ((γ 0 0 + γ 1 1) * ((4 / δ : ℕ) * t) -
          γ 0 1 * δ * γ 1 1 * (((4 / δ : ℕ) * t) ^ 2 - 1) + 3 * γ 1 1 - 3 -
          3 * ((4 / δ : ℕ) * t) * γ 1 1) =
        3 * γ 1 1 - 3 := by
    refine (sum_mul_thetaEtaExp (R := ℤ) _).trans ?_
    simp only [Nat.reduceDiv, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [ModularForm.etaQuotientMultiplier_eq_prod thetaEtaExp ⟨γ, hγ⟩ fun δ hδ ↦
      ModularForm.etaMultiplier_conjScaleGamma0_of_c_nonneg_of_odd_d
        (Nat.dvd_of_mem_divisors hδ) hγ ht' hc hdo,
    ModularForm.prod_mul_e24_zpow, hE, prod_kroneckerSym_thetaEtaExp, ← ht',
    mul_right_comm, kroneckerSym_two_mul_e24 hdo]

private theorem thetaAutomorphy_eq_of_mem_Gamma0_of_nonneg {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4)
    (hc : 0 ≤ γ 1 0) (z : ℍ) :
    thetaAutomorphy γ z =
      (thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
        Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) := by
  have hsmul := ModularForm.etaQuotient_smul 4 thetaEtaExp ⟨γ, hγ⟩ z
  simp only [sum_thetaEtaExp, zpow_one,
    etaQuotientMultiplier_thetaEtaExp_of_nonneg hγ hc] at hsmul
  rw [thetaAutomorphy_def, jacobiTheta_two_mul_eq_etaQuotient (γ • z).im_pos,
    jacobiTheta_two_mul_eq_etaQuotient z.im_pos, hsmul, mul_div_assoc,
    div_self (ModularForm.etaQuotient_ne_zero 4 thetaEtaExp z.im_pos), mul_one]

/-- **Shimura's theta multiplier formula on `Γ₀(4)`** (Shimura (1973), (1.9)–(1.10); Iwaniec
(1987), §2, p. 388): for every `γ = (a b; c d) ∈ Γ₀(4)` and `z ∈ ℍ`,
`j(γ, z) = θ(γ • z) / θ(z) = ε_d⁻¹ (c / d) √(c z + d)`, with the principal square root
and the Kronecker symbol `TauCeti.kroneckerSym`. Holds for every sign of `c` and `d`. -/
theorem thetaAutomorphy_eq_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    thetaAutomorphy γ z =
      (thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
        Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rcases le_or_gt 0 (γ 1 0) with hc | hc
  · exact thetaAutomorphy_eq_of_mem_Gamma0_of_nonneg hγ hc z
  · -- For `c < 0`, pass to `-γ ∈ Γ₀(4)`, which acts identically on `ℍ` and has `-c > 0`.
    have hγneg : -γ ∈ Gamma0 4 := mem_Gamma0_iff_dvd.mpr (by
      rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      exact dvd_neg.mpr (mem_Gamma0_iff_dvd.mp hγ))
    have hcneg : 0 ≤ (-γ) 1 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      omega
    have hmain := thetaAutomorphy_eq_of_mem_Gamma0_of_nonneg hγneg hcneg z
    rw [thetaAutomorphy_neg] at hmain
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at hmain
    have hsqrt : Complex.sqrt (-(γ 1 0 : ℂ) * z + -(γ 1 1 : ℂ)) =
        I * Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) := by
      have hneg : -(γ 1 0 : ℂ) * z + -(γ 1 1 : ℂ) = -((γ 1 0 : ℂ) * z + γ 1 1) := by ring
      have him : ((γ 1 0 : ℂ) * z + γ 1 1).im < 0 := by
        simpa using mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc) z.im_pos
      rw [hneg, Complex.sqrt_neg, ite_eq_right (by rintro (h | ⟨h, _⟩) <;> linarith)]
    have hsym_sq : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 = 1 :=
      sq_intCast_kroneckerSym_eq_one (by simp)
    rw [hmain, inv_thetaMultiplierPhase_neg, kroneckerSym_neg_neg_of_left_neg hc, Int.cast_mul,
      hsqrt]
    calc -I * (kroneckerSym (-1) (γ 1 1) : ℂ) * (thetaMultiplierPhase (γ 1 1))⁻¹ *
          ((kroneckerSym (-1) (γ 1 1) : ℂ) * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ)) *
          (I * Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1))
        = -(I * I) * (kroneckerSym (-1) (γ 1 1) : ℂ) ^ 2 *
            ((thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
              Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1)) := by ring
      _ = (thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
            Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) := by
          rw [I_mul_I, neg_neg, hsym_sq, one_mul, one_mul]

/-- Variant of `thetaAutomorphy_eq_of_mem_Gamma0` expressing the transformation directly in terms
of `jacobiTheta (2 * z)`. -/
theorem jacobiTheta_two_mul_smul_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    jacobiTheta (2 * ((γ • z : ℍ) : ℂ)) =
      (thetaMultiplierPhase (γ 1 1))⁻¹ * (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) *
        Complex.sqrt ((γ 1 0 : ℂ) * z + γ 1 1) * jacobiTheta (2 * (z : ℂ)) := by
  rw [jacobiTheta_two_mul_smul, thetaAutomorphy_eq_of_mem_Gamma0 hγ z]

/-- **The theta multiplier square law** on `Γ₀(4)` (Shimura (1973), (1.11)):
`j(γ, z)² = χ₄(d) (c z + d)` for every `γ = (a b; c d) ∈ Γ₀(4)` and `z ∈ ℍ`. -/
theorem thetaAutomorphy_sq_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    thetaAutomorphy γ z ^ 2 =
      (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) * ((γ 1 0 : ℂ) * z + γ 1 1) := by
  have hsym : (kroneckerSym (γ 1 0) (γ 1 1) : ℂ) ^ 2 = 1 :=
    sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp (γ.isCoprime_row 1))
  rw [thetaAutomorphy_eq_of_mem_Gamma0 hγ z, mul_pow, mul_pow,
    inv_thetaMultiplierPhase_sq, hsym, mul_one, Complex.sq_sqrt]

/-- The theta multiplier square law written with the Kronecker symbol `(-1 / d)`. -/
theorem thetaAutomorphy_sq_eq_kroneckerSym_mul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    thetaAutomorphy γ z ^ 2 =
      (kroneckerSym (-1) (γ 1 1) : ℂ) * ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [thetaAutomorphy_sq_of_mem_Gamma0 hγ z, ← kroneckerSym_neg_one_left_of_odd
    (CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0 (by decide) hγ)]

/-- **The absolute value of the theta multiplier** on `Γ₀(4)`: `|j(γ, z)|² = |c z + d|` for every
`γ = (a b; c d) ∈ Γ₀(4)` and `z ∈ ℍ`, since `χ₄(d) = ±1` for the odd entry `d`. -/
theorem norm_thetaAutomorphy_sq_of_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 4) (z : ℍ) :
    ‖thetaAutomorphy γ z‖ ^ 2 = ‖(γ 1 0 : ℂ) * z + γ 1 1‖ := by
  have hd := Int.odd_iff.mp (CongruenceSubgroup.odd_apply_one_one_of_mem_Gamma0 (by decide) hγ)
  rw [← norm_pow, thetaAutomorphy_sq_of_mem_Gamma0 hγ, norm_mul, ZMod.χ₄_int_eq_if_mod_four]
  split_ifs <;> first | omega | simp

/-! ### The weight-one law for `θ₃(0|τ)²` on `Γ(2)` -/

/-- For `γ = (a b; c d) ∈ Γ(2)` the entry `d` is odd, so `χ₄(d) = ±1` and `χ₄(d)² = 1`. -/
theorem χ₄_apply_one_one_sq_of_mem_Gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) :
    (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) ^ 2 = 1 := by
  have hd : γ 1 1 % 2 = 1 % 2 :=
    (ZMod.intCast_eq_intCast_iff' (γ 1 1) 1 2).mp (by exact_mod_cast (Gamma_mem.mp hγ).2.2.2)
  rw [ZMod.χ₄_int_eq_if_mod_four]
  split_ifs <;> first | omega | simp

/-- For `γ = (a b; c d) ∈ Γ(4)` the character value `χ₄(d)` is `1`. -/
theorem χ₄_apply_one_one_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) :
    (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) = 1 := by
  simp [(Gamma_mem.mp hγ).2.2.2]

/-- **The weight-one law for `θ₃²` on `Γ(2)`**: for `γ = (a b; c d) ∈ Γ(2)`,
`θ₃(0|γ τ)² = χ₄(d) (c τ + d) θ₃(0|τ)²`. Since `θ₃(0|τ) = θ(τ/2)`, this is the square law
`TauCeti.thetaAutomorphy_sq_of_mem_Gamma0` for the conjugate `(a, b/2; 2c, d) ∈ Γ₀(4)` at `τ/2`. -/
theorem jacobiThetaThree_sq_smul_of_mem_Gamma_two {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 2) (z : ℍ) :
    jacobiThetaThree 0 ((γ • z : ℍ) : ℂ) ^ 2 =
      (ZMod.χ₄ (γ 1 1 : ZMod 4) : ℂ) * UpperHalfPlane.denom γ z * jacobiThetaThree 0 z ^ 2 := by
  have hγm := Gamma_mem.mp hγ
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 0 1) 2).mp hγm.2.1
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 2).mp hγm.2.2.1
  let δ := conjInvScale 2 γ b hb
  let w : ℍ := (scaleGL 2)⁻¹ • z
  have hδ : δ ∈ Gamma0 4 := by
    rw [Gamma0_mem]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr ⟨c, ?_⟩
    rw [conjInvScale_apply_one_zero, hc]
    push_cast
    ring
  have hθ := jacobiTheta_two_mul_smul δ w
  have hj := thetaAutomorphy_sq_of_mem_Gamma0 hδ w
  have hlinear : (δ 1 0 : ℂ) * w + δ 1 1 = UpperHalfPlane.denom γ z := by
    simp only [δ, w, coe_inv_scaleGL_smul]
    simp [UpperHalfPlane.denom, conjInvScale_apply_one_zero]
    ring
  have hd : δ 1 1 = γ 1 1 := by simp [δ]
  rw [hlinear, hd] at hj
  rw [conjInvScale_smul_inv_scaleGL_smul, coe_inv_scaleGL_smul, coe_inv_scaleGL_smul] at hθ
  simp only [jacobiThetaThree_zero]
  have hθ' : jacobiTheta ((γ • z : ℍ) : ℂ) = thetaAutomorphy δ w * jacobiTheta (z : ℂ) := by
    rw [show ((γ • z : ℍ) : ℂ) = 2 * (((γ • z : ℍ) : ℂ) / 2) by ring,
      show (z : ℂ) = 2 * ((z : ℂ) / 2) by ring]
    exact hθ
  rw [hθ', mul_pow, hj]

/-- **The weight-one law for `θ₃²` on `Γ(4)`**: for `γ = (a b; c d) ∈ Γ(4)`,
`θ₃(0|γ τ)² = (c τ + d) θ₃(0|τ)²`. -/
theorem jacobiThetaThree_sq_smul_of_mem_Gamma_four {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 4) (z : ℍ) :
    jacobiThetaThree 0 ((γ • z : ℍ) : ℂ) ^ 2 =
      UpperHalfPlane.denom γ z * jacobiThetaThree 0 z ^ 2 := by
  rw [jacobiThetaThree_sq_smul_of_mem_Gamma_two (Gamma_le_Gamma_of_dvd (by norm_num) hγ),
    χ₄_apply_one_one_of_mem_Gamma_four hγ, one_mul]

end TauCeti
