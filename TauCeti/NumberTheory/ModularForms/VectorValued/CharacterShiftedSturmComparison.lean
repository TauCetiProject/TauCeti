/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm.SturmBound
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import Mathlib.Algebra.Order.Floor.Div

/-!
# Character-shifted Sturm comparison

This file packages the coefficient arithmetic and the scalar Sturm argument needed to compare
vector-valued weak modular forms after diagonalising translation.  Width enlargement retains
the exact residue class of a shifted Laurent expansion; multiplication by the discriminant then
turns explicit all-cusp pole bounds into the boundedness required by the native Sturm theorem.
-/

open Function Matrix UpperHalfPlane Filter Topology
open ModularForm CongruenceSubgroup
open scoped LaurentSeries Manifold MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.CharacterShiftedSturmComparison

public noncomputable section

/-- A normalized finite-order character has a unique integral residue representative. -/
theorem exists_unique_normalized_shift (t : ℕ+) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * r) ^ (t : ℕ) = 1) :
    ∃! u : ℤ, (t : ℝ) * r = u ∧ 0 ≤ u ∧ u < t := by
  obtain ⟨z, hzr⟩ :=
    Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ) r h
  refine ⟨z, ⟨hzr, ?_, ?_⟩, ?_⟩
  -- Establish the residue bounds in ℝ using the exponential criterion, then transfer
  -- them to ℤ with `exact_mod_cast`; the typed goals fix the coercion before rewriting.
  · exact_mod_cast (show (0 : ℝ) ≤ z by rw [← hzr]; positivity)
  · exact_mod_cast (show (z : ℝ) < t by rw [← hzr]; nlinarith [show (0 : ℝ) < t by positivity])
  · intro y hy
    exact_mod_cast hy.1.symm.trans hzr

/-- The independently supplied congruence kernel forces the width-`w` monodromy to have
order dividing `t` when its `t`-th power is `T^N`. -/
theorem translation_monodromy_pow_eq_one
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N) :
    ρ Tw ^ (t : ℕ) = 1 := by
  have hTN : ModularGroup.T ^ N ∈ Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
  let TN : Γ := ⟨ModularGroup.T ^ N, hΓ hTN⟩
  have hpow : Tw ^ (t : ℕ) = TN := by
    apply Subtype.ext
    exact hTw
  rw [← map_pow, hpow]
  exact hker TN hTN

private theorem diagonal_entry_pow_eq_one
    {d : ℕ} (R P : GL (Fin d) ℂ) (r : Fin d → ℝ) (n : ℕ)
    (hdiag : (P : Matrix (Fin d) (Fin d) ℂ) * R.val *
        (P⁻¹ : GL (Fin d) ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (hpow : R ^ n = 1) (j : Fin d) :
    Complex.exp (2 * Real.pi * Complex.I * r j) ^ n = 1 := by
  let e : Fin d → ℂˣ := fun i ↦
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * r i)) (Complex.exp_ne_zero _)
  let D : GL (Fin d) ℂ := Matrix.GeneralLinearGroup.diagonal e
  have hD : P * R * P⁻¹ = D := by
    apply Units.ext
    simpa [D, e] using hdiag
  have hepow : e j ^ n = 1 :=
    Matrix.GeneralLinearGroup.diagonal_entry_pow_eq_one R P e n hD hpow j
  exact congrArg Units.val hepow

/-- The independent congruence kernel and diagonalized width monodromy determine the unique
normalized integral residue of every actual character. -/
theorem exists_unique_normalized_shifts_of_kernel
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N)
    (P : GL (Fin d) ℂ) (r : Fin d → ℝ)
    (hdiag : (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val *
        (P⁻¹ : GL (Fin d) ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) (j : Fin d) :
    ∃! u : ℤ, ((t : ℕ) : ℝ) * r j = u ∧ 0 ≤ u ∧ u < t := by
  apply exists_unique_normalized_shift t (r j) (hr0 j) (hr1 j)
  exact diagonal_entry_pow_eq_one (ρ Tw) P r t
    hdiag (translation_monodromy_pow_eq_one ρ hΓ hker t Tw hTw) j

/-- The canonical integral representative of a normalized shift. -/
def normalizedShift (t : ℕ+) (r : ℝ) : ℤ := ⌊((t : ℕ) : ℝ) * r⌋

/-- Kernel monodromy proves that the canonical shifted exponent is exact and normalized. -/
theorem normalizedShift_spec_of_kernel
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N)
    (P : GL (Fin d) ℂ) (r : Fin d → ℝ)
    (hdiag : (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val *
        (P⁻¹ : GL (Fin d) ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1) (j : Fin d) :
    ((t : ℕ) : ℝ) * r j = normalizedShift t (r j) ∧
      0 ≤ normalizedShift t (r j) ∧ normalizedShift t (r j) < t := by
  obtain ⟨u, hu, _⟩ := exists_unique_normalized_shifts_of_kernel
    ρ hΓ hker t Tw hTw P r hdiag hr0 hr1 j
  have hfloor : normalizedShift t (r j) = u := by
    simp [normalizedShift, hu.1]
  simpa [hfloor] using hu

/-- The lower endpoint is the exact integer ceiling, not a truncation at zero. -/
@[expose] def lowerCutoff (m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  -(((m : ℤ) * (N : ℤ) + u) / t)

/-- The upper endpoint is the exact Euclidean floor. -/
@[expose] def upperCutoff (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  Int.ediv ((B : ℤ) - (m : ℤ) * (N : ℤ) - u) t

/-- Number of integral shifted coefficients in the closed comparison window.  `Int.toNat`
implements the required truncation only after the two exact integer endpoints have been formed. -/
@[expose] def testLength (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℕ :=
  (upperCutoff B m N u t - lowerCutoff m N u t + 1).toNat

/-- A supported residue-class index lies in the scalar Sturm window exactly when its original
shifted index lies between the two explicit cutoffs. -/
theorem supported_index_mem_window_iff (B m N : ℕ) (t : ℕ+) (u n : ℤ) :
    -((m : ℤ) * (N : ℤ)) ≤ (t : ℤ) * n + u ∧
        (t : ℤ) * n + u ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) ↔
      lowerCutoff m N u t ≤ n ∧ n ≤ upperCutoff B m N u t := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    -- Expose just the lower-cutoff definition in the hypothesis for Euclidean division.
    · dsimp [lowerCutoff]
      rw [neg_le]
      apply Int.le_ediv_of_mul_le (by exact_mod_cast t.pos)
      calc
        -n * (t : ℤ) = -((t : ℤ) * n) := by ring
        _ ≤ (m : ℤ) * (N : ℤ) + u := by omega
    · apply Int.le_ediv_of_mul_le (by exact_mod_cast t.pos)
      calc
        n * (t : ℤ) = (t : ℤ) * n := by ring
        _ ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) - u := by omega
  · rintro ⟨hl, hu⟩
    constructor
    · rw [show lowerCutoff m N u t = -(((m : ℤ) * (N : ℤ) + u) / t) by rfl,
        neg_le] at hl
      have h := Int.mul_le_of_le_ediv (by exact_mod_cast t.pos) hl
      have h' : -((t : ℤ) * n) ≤ (m : ℤ) * (N : ℤ) + u := by
        calc
          -((t : ℤ) * n) = -n * (t : ℤ) := by ring
          _ ≤ _ := h
      omega
    · have h := Int.mul_le_of_le_ediv (by exact_mod_cast t.pos) hu
      dsimp [upperCutoff] at hu
      have h' : (t : ℤ) * n ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) - u := by
        simpa [mul_comm] using h
      omega

/-- A residue-class window never asks for more coefficients than the full scalar Sturm window.
This includes the empty interval and does not assume that the residue `u` is normalized. -/
theorem testLength_le_sturmLength (B m N : ℕ) (t : ℕ+) (u : ℤ) :
    testLength B m N u t ≤ B + 1 := by
  by_cases hempty : upperCutoff B m N u t < lowerCutoff m N u t
  · simp only [testLength]
    omega
  · have hLU : lowerCutoff m N u t ≤ upperCutoff B m N u t := by omega
    have hleft := (supported_index_mem_window_iff B m N t u
      (lowerCutoff m N u t)).mpr ⟨le_rfl, hLU⟩
    have hright := (supported_index_mem_window_iff B m N t u
      (upperCutoff B m N u t)).mpr ⟨hLU, le_rfl⟩
    have ht : (1 : ℤ) ≤ t := by exact_mod_cast t.pos
    have hscaled : (t : ℤ) *
        (upperCutoff B m N u t - lowerCutoff m N u t) ≤ (B : ℤ) := by
      nlinarith [hleft.1, hright.2]
    have hspan : upperCutoff B m N u t - lowerCutoff m N u t ≤ (B : ℤ) := by
      calc
        upperCutoff B m N u t - lowerCutoff m N u t =
            1 * (upperCutoff B m N u t - lowerCutoff m N u t) := by ring
        _ ≤ (t : ℤ) * (upperCutoff B m N u t - lowerCutoff m N u t) :=
          Int.mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hLU)
        _ ≤ (B : ℤ) := hscaled
    -- Compare the integer interval lengths before applying the monotone `Int.toNat` map.
    simpa [testLength] using Int.toNat_le_toNat (show
      upperCutoff B m N u t - lowerCutoff m N u t + 1 ≤ (B : ℤ) + 1 by omega)

/-- A coordinate after the fixed invertible change of basis. -/
@[expose] def mixedComponent {d : ℕ} (P : GL (Fin d) ℂ) (F : ℍ → Fin d → ℂ)
    (j : Fin d) (τ : ℍ) : ℂ :=
  ((P : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ) j

/-- Remove the normalized translation character from a mixed coordinate at width `w`. -/
@[expose] def characterGauge {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (τ : ℍ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (r / (w : ℝ)) * (τ : ℂ)) *
    mixedComponent P F j τ

/-- Evaluate a mixed coordinate using the underlying matrix action. -/
theorem mixedComponent_apply {d : ℕ} (P : GL (Fin d) ℂ) (F : ℍ → Fin d → ℂ)
    (j : Fin d) (τ : ℍ) :
    mixedComponent P F j τ = ((P : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ) j := rfl

/-- The identity change of basis returns the original coordinate. -/
@[simp] theorem mixedComponent_one {d : ℕ} (F : ℍ → Fin d → ℂ) (j : Fin d) :
    mixedComponent 1 F j = fun τ ↦ F τ j := by
  funext τ
  simp [mixedComponent]

/-- Mixing preserves the zero vector-valued function. -/
@[simp] theorem mixedComponent_zero {d : ℕ} (P : GL (Fin d) ℂ) (j : Fin d) :
    mixedComponent P 0 j = 0 := by
  funext τ
  simp [mixedComponent]

/-- Mixing preserves pointwise addition. -/
theorem mixedComponent_add {d : ℕ} (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d) :
    mixedComponent P (F + G) j = mixedComponent P F j + mixedComponent P G j := by
  funext τ
  simp [mixedComponent, Matrix.mulVec_add]

/-- Mixing preserves pointwise subtraction. -/
theorem mixedComponent_sub {d : ℕ} (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d) :
    mixedComponent P (F - G) j = mixedComponent P F j - mixedComponent P G j := by
  funext τ
  simp [mixedComponent, Matrix.mulVec_sub]

/-- Evaluate the character gauge as the exponential factor times the mixed coordinate. -/
theorem characterGauge_apply {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (τ : ℍ) :
    characterGauge w r P F j τ =
      Complex.exp (-2 * Real.pi * Complex.I * (r / (w : ℝ)) * (τ : ℂ)) *
        mixedComponent P F j τ := rfl

/-- The identity basis gauges the original coordinate by the exponential character factor. -/
@[simp] theorem characterGauge_one {d : ℕ} (w : ℕ+) (r : ℝ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGauge w r 1 F j = fun τ : ℍ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (r / (w : ℝ)) * (τ : ℂ)) * F τ j := by
  funext τ
  simp [characterGauge, mixedComponent]

/-- A zero character shift leaves the mixed coordinate unchanged. -/
@[simp] theorem characterGauge_zero_shift {d : ℕ} (w : ℕ+) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGauge w 0 P F j = mixedComponent P F j := by
  funext τ
  simp [characterGauge]

/-- Gauging preserves the zero function. -/
@[simp] theorem characterGauge_zero {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (j : Fin d) : characterGauge w r P 0 j = 0 := by
  funext τ
  simp [characterGauge]

/-- Gauging preserves pointwise addition. -/
theorem characterGauge_add {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGauge w r P (F + G) j =
      characterGauge w r P F j + characterGauge w r P G j := by
  funext τ
  simp [characterGauge, mixedComponent_add, mul_add]

/-- Gauging preserves pointwise subtraction. -/
theorem characterGauge_sub {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGauge w r P (F - G) j =
      characterGauge w r P F j - characterGauge w r P G j := by
  funext τ
  simp [characterGauge, mixedComponent_sub, mul_sub]

/-- Diagonalized translation covariance of an actual mixed coordinate. -/
theorem mixedComponent_vadd_width
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γ →* GL (Fin d) ℂ) (w : ℕ+) (Tw : Γ)
    (hTw : (Tw : SL(2, ℤ)) = ModularGroup.T ^ (w : ℕ))
    (P : GL (Fin d) ℂ) (r : Fin d → ℝ)
    (hdiag : (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val *
        (P⁻¹ : GL (Fin d) ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (F : ℍ → Fin d → ℂ)
    (haut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) =
        ((ρ γ).val *ᵥ F τ) j)
    (j : Fin d) (τ : ℍ) :
    mixedComponent P F j ((w : ℝ) +ᵥ τ) =
      Complex.exp (2 * Real.pi * Complex.I * r j) * mixedComponent P F j τ := by
  have hv : F ((w : ℝ) +ᵥ τ) = (ρ Tw).val *ᵥ F τ := by
    funext i
    have hi := haut Tw τ i
    rw [hTw, ← zpow_natCast, TauCeti.ModularForm.slash_T_zpow_apply,
      Int.cast_natCast] at hi
    exact hi
  have hcomm : (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val =
      Matrix.diagonal (fun i ↦ Complex.exp (2 * Real.pi * Complex.I * r i)) * P := by
    calc
      (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val =
          ((P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val *
            (P⁻¹ : GL (Fin d) ℂ).val) * P := by
              simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Complex.exp (2 * Real.pi * Complex.I * r i)) * P := by
        rw [hdiag]
  rw [mixedComponent, hv, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  rfl

/-- The actual character gauge is periodic with the original translation width. -/
theorem periodic_characterGauge_comp_ofComplex_of_vadd
    {d : ℕ} (w : ℕ+) (r : Fin d → ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ)
    (hshift : ∀ (j : Fin d) (τ : ℍ), mixedComponent P F j ((w : ℝ) +ᵥ τ) =
      Complex.exp (2 * Real.pi * Complex.I * r j) * mixedComponent P F j τ)
    (j : Fin d) : Periodic (characterGauge w (r j) P F j ∘ ofComplex) (w : ℝ) := by
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast w.ne_zero
  have harg (τ : ℍ) :
      -2 * Real.pi * Complex.I * ((r j / (w : ℝ) : ℝ) : ℂ) *
          (((w : ℝ) : ℂ) + (τ : ℂ)) +
          2 * Real.pi * Complex.I * (r j : ℂ) =
        -2 * Real.pi * Complex.I * ((r j / (w : ℝ) : ℝ) : ℂ) * (τ : ℂ) := by
    push_cast [div_eq_mul_inv]
    field_simp [hw]
    ring
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [characterGauge, characterGauge, coe_vadd, hshift]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simpa only [Complex.ofReal_div] using harg τ

private theorem mdifferentiable_characterGauge
    {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : MDiff (mixedComponent P F j)) :
    MDiff (characterGauge w r P F j) := by
  apply MDifferentiable.mul ?_ hF
  apply Complex.differentiable_exp.mdifferentiable.comp
  exact mdifferentiable_const.mul mdifferentiable_const |>.mul mdifferentiable_const |>.mul
    mdifferentiable_coe

private theorem isBigO_characterGauge_exp
    {d : ℕ} (w : ℕ+) (r C : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : mixedComponent P F j =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (C * τ.im)) :
    characterGauge w r P F j =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((2 * Real.pi * (r / (w : ℝ)) + C) * τ.im) := by
  have hexp :
      (fun τ : ℍ ↦ Complex.exp
        (-2 * Real.pi * Complex.I * (r / (w : ℝ)) * (τ : ℂ))) =O[atImInfty]
        fun τ : ℍ ↦ Real.exp ((2 * Real.pi * (r / (w : ℝ))) * τ.im) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, .of_forall fun τ ↦ ?_⟩
    rw [one_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    norm_num [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
  refine (hexp.mul hF).congr' (Eventually.of_forall fun τ ↦ rfl)
    (Eventually.of_forall fun τ ↦ ?_)
  -- Convert only the pointwise product of the two real exponential functions.
  change Real.exp ((2 * Real.pi * (r / (w : ℝ))) * τ.im) *
      Real.exp (C * τ.im) = _
  rw [← Real.exp_add]
  congr 2
  ring

/-- Exponential growth of the actual mixed coordinate makes its periodic character gauge
meromorphic in the native width-`w` local parameter. -/
theorem meromorphicAt_cuspFunction_characterGauge
    {d : ℕ} {N : ℕ} {k : ℤ}
    (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : IsWeakForm (Gamma N) k (mixedComponent P F j))
    (hper : Periodic (characterGauge w r P F j ∘ ofComplex) (w : ℝ)) :
    MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0 := by
  obtain ⟨C, hC⟩ := hF.exists_isBigO_exp 1
  have hmix : mixedComponent P F j =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (C * τ.im) := by
    simpa only [SlashAction.slash_one] using hC
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp
    (by exact_mod_cast w.pos) hper
    (.of_forall fun τ ↦ mdifferentiable_characterGauge w r P F j hF.mdifferentiable τ)
    (isBigO_characterGauge_exp w r C P F j hmix)

/-- The native width-`w` Laurent series of an actual character gauge. -/
@[expose] def characterGaugeSeries {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) : LaurentSeries ℂ :=
  UpperHalfPlane.laurentQExpansion (w : ℝ) (characterGauge w r P F j)

/-- An actual character-shifted Laurent coefficient. -/
@[expose] def characterGaugeCoeff {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) : ℂ :=
  (characterGaugeSeries w r P F j).coeff n

/-- The gauge series is the Laurent expansion in the original width parameter. -/
theorem characterGaugeSeries_def {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGaugeSeries w r P F j =
      UpperHalfPlane.laurentQExpansion (w : ℝ) (characterGauge w r P F j) := rfl

/-- Coefficient extraction from the gauge series is the character-gauge coefficient. -/
@[simp] theorem characterGaugeSeries_coeff {d : ℕ} (w : ℕ+) (r : ℝ)
    (P : GL (Fin d) ℂ) (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) :
    (characterGaugeSeries w r P F j).coeff n = characterGaugeCoeff w r P F j n := rfl

/-- The coefficient is extracted directly from the Laurent expansion of the gauge. -/
theorem characterGaugeCoeff_def {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) :
    characterGaugeCoeff w r P F j n =
      (UpperHalfPlane.laurentQExpansion (w : ℝ) (characterGauge w r P F j)).coeff n := rfl

/-- The zero vector-valued function has zero gauge series. -/
@[simp] theorem characterGaugeSeries_zero {d : ℕ} (w : ℕ+) (r : ℝ)
    (P : GL (Fin d) ℂ) (j : Fin d) : characterGaugeSeries w r P 0 j = 0 := by
  simp [characterGaugeSeries]

/-- Every coefficient of the zero vector-valued function vanishes. -/
@[simp] theorem characterGaugeCoeff_zero {d : ℕ} (w : ℕ+) (r : ℝ)
    (P : GL (Fin d) ℂ) (j : Fin d) (n : ℤ) :
    characterGaugeCoeff w r P 0 j n = 0 := by
  simp [characterGaugeCoeff]

/-- Gauge series preserve addition when both scalar gauges are meromorphic at the cusp. -/
theorem characterGaugeSeries_add {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0)
    (hG : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P G j)) 0) :
    characterGaugeSeries w r P (F + G) j =
      characterGaugeSeries w r P F j + characterGaugeSeries w r P G j := by
  simp only [characterGaugeSeries, characterGauge_add,
    UpperHalfPlane.laurentQExpansion_add hF hG]

/-- Gauge series preserve subtraction under the same meromorphy hypotheses. -/
theorem characterGaugeSeries_sub {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0)
    (hG : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P G j)) 0) :
    characterGaugeSeries w r P (F - G) j =
      characterGaugeSeries w r P F j - characterGaugeSeries w r P G j := by
  simp only [characterGaugeSeries, characterGauge_sub,
    UpperHalfPlane.laurentQExpansion_sub hF hG]

/-- Coefficients of a sum are sums of coefficients when the scalar gauges are meromorphic. -/
theorem characterGaugeCoeff_add {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0)
    (hG : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P G j)) 0) (n : ℤ) :
    characterGaugeCoeff w r P (F + G) j n =
      characterGaugeCoeff w r P F j n + characterGaugeCoeff w r P G j n := by
  simp only [characterGaugeCoeff, characterGaugeSeries_add w r P F G j hF hG,
    HahnSeries.coeff_add]

/-- Coefficients preserve subtraction under the same meromorphy hypotheses. -/
theorem characterGaugeCoeff_sub {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ) (j : Fin d)
    (hF : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0)
    (hG : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P G j)) 0) (n : ℤ) :
    characterGaugeCoeff w r P (F - G) j n =
      characterGaugeCoeff w r P F j n - characterGaugeCoeff w r P G j n := by
  simp only [characterGaugeCoeff, characterGaugeSeries_sub w r P F G j hF hG,
    HahnSeries.coeff_sub]

/-- The trivial character specializes to the Laurent series of the mixed coordinate. -/
@[simp] theorem characterGaugeSeries_zero_shift {d : ℕ} (w : ℕ+)
    (P : GL (Fin d) ℂ) (F : ℍ → Fin d → ℂ) (j : Fin d) :
    characterGaugeSeries w 0 P F j =
      UpperHalfPlane.laurentQExpansion (w : ℝ) (mixedComponent P F j) := by
  simp [characterGaugeSeries]

/-- With the identity basis and trivial character, the coefficient is the original one. -/
@[simp] theorem characterGaugeCoeff_one_zero_shift {d : ℕ} (w : ℕ+)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) :
    characterGaugeCoeff w 0 1 F j n =
      (UpperHalfPlane.laurentQExpansion (w : ℝ) (fun τ ↦ F τ j)).coeff n := by
  simp [characterGaugeCoeff, characterGaugeSeries]

/-- Undoing the gauge places the actual mixed coordinate in residue class `u` at width `t*w`. -/
theorem qParam_zpow_mul_characterGauge
    {d : ℕ} (w t : ℕ+) (r : ℝ) (u : ℤ)
    (hu : ((t : ℕ) : ℝ) * r = u) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (τ : ℍ) :
    Function.Periodic.qParam (((t : ℕ) : ℝ) * ((w : ℕ) : ℝ)) τ ^ u *
      characterGauge w r P F j τ = mixedComponent P F j τ := by
  rw [Function.Periodic.qParam, ← Complex.exp_intCast_mul, characterGauge,
    ← mul_assoc, ← Complex.exp_add]
  have ht : ((t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
  have hw : ((w : ℕ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have huC : ((t : ℕ) : ℂ) * (r : ℂ) = (u : ℂ) := by exact_mod_cast hu
  have harg :
      (u : ℂ) * (2 * Real.pi * Complex.I * (τ : ℂ) /
          (((t : ℕ) : ℂ) * ((w : ℕ) : ℂ))) +
        -2 * Real.pi * Complex.I *
          ((r : ℂ) / ((w : ℕ) : ℂ)) * (τ : ℂ) = 0 := by
    field_simp
    rw [← huC]
    norm_num
  push_cast
  rw [harg, Complex.exp_zero, one_mul]

/-- The actual mixed-coordinate Laurent expansion is the exact residue-class enlargement of its
native character-gauge series. -/
theorem laurentQExpansion_mixedComponent_eq_shifted_expand
    {d : ℕ} (w t : ℕ+) (r : ℝ) (u : ℤ)
    (hu : ((t : ℕ) : ℝ) * r = u) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d)
    (hper : Periodic (characterGauge w r P F j ∘ ofComplex) (w : ℝ))
    (hmer : MeromorphicAt (cuspFunction (w : ℝ) (characterGauge w r P F j)) 0) :
    UpperHalfPlane.laurentQExpansion
        (((t : ℕ) : ℝ) * ((w : ℕ) : ℝ)) (mixedComponent P F j) =
      HahnSeries.single u 1 *
        LaurentSeries.expand ℂ t (characterGaugeSeries w r P F j) := by
  have hfun : mixedComponent P F j = fun τ : ℍ ↦
      Function.Periodic.qParam (((t : ℕ) : ℝ) * ((w : ℕ) : ℝ)) τ ^ u *
        characterGauge w r P F j τ := by
    funext τ
    exact (qParam_zpow_mul_characterGauge w t r u hu P F j τ).symm
  rw [hfun]
  have htw : 0 < (t : ℕ) * ((w : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast t.pos) (by exact_mod_cast w.pos)
  have hq := UpperHalfPlane.analyticAt_cuspFunction_qParam
    ((t : ℕ) * ((w : ℕ) : ℝ))
  have hg' := UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul
    (by exact_mod_cast w.pos) hper hmer t
  -- This exposes function multiplication so the native Laurent product theorem applies.
  change UpperHalfPlane.laurentQExpansion ((t : ℕ) * ((w : ℕ) : ℝ))
      (((fun τ : ℍ ↦ Periodic.qParam ((t : ℕ) * ((w : ℕ) : ℝ)) τ) ^ u) *
        characterGauge w r P F j) = _
  rw [UpperHalfPlane.laurentQExpansion_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_zpow hq.meromorphicAt u) hg',
    UpperHalfPlane.laurentQExpansion_zpow hq.meromorphicAt,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hq,
    UpperHalfPlane.qExpansion_qParam htw,
    UpperHalfPlane.laurentQExpansion_pnat_mul hper hmer,
    HahnSeries.ofPowerSeries_X]
  exact congrArg (fun x : LaurentSeries ℂ ↦
    x * LaurentSeries.expand ℂ t (characterGaugeSeries w r P F j))
      (RatFunc.single_zpow (F := ℂ) u).symm

/-- Independent congruence-kernel containment turns each actual coordinate into a native scalar
weak form.  In particular, finite image or finite order of translation is not used. -/
private theorem isWeakForm_coordinate_of_kernel
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} {k : ℤ}
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (F : ℍ → Fin d → ℂ)
    (hhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (haut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) =
        ((ρ γ).val *ᵥ F τ) j)
    (hgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (j : Fin d) : IsWeakForm (Gamma N) k (fun τ ↦ F τ j) := by
  refine ⟨hhol j, ?_, hgrowth j⟩
  intro γ hγ
  funext τ
  let γΓ : Γ := ⟨γ, hΓ hγ⟩
  simpa [γΓ, hker γΓ hγ] using haut γΓ τ j

/-- A constant finite change of coordinates preserves the native scalar weak-form predicate. -/
private theorem isWeakForm_mixedComponent
    {d N : ℕ} {k : ℤ} (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ)
    (hF : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ F τ i)) (j : Fin d) :
    IsWeakForm (Gamma N) k (mixedComponent P F j) := by
  classical
  have hsum : ∀ s : Finset (Fin d), IsWeakForm (Gamma N) k
      (∑ i ∈ s, (P : Matrix (Fin d) (Fin d) ℂ) j i • (fun τ ↦ F τ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (isWeakForm_zero : IsWeakForm (Gamma N) k 0)
    | @insert i s hi hs =>
        simpa [hi] using
          ((hF i).smul ((P : Matrix (Fin d) (Fin d) ℂ) j i)).add hs
  convert hsum Finset.univ using 1
  funext τ
  simp [mixedComponent, Matrix.mulVec_apply, dotProduct, smul_eq_mul]

/-- End-to-end finite-window comparison once the analytically derived width-change identities
have identified each actual mixed component with its shifted Laurent series.  The pole hypotheses
are on the actual cusp slashes and are converted to boundedness inside the proof. -/
theorem eq_of_character_shifted_coefficients
    {d : ℕ} {N : ℕ} [NeZero N] (k : ℤ) (m B : ℕ)
    (hB : B = ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12)
    (t : ℕ+) (u : Fin d → ℤ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ)
    (aF aG : Fin d → LaurentSeries ℂ)
    (hFweak : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P F j))
    (hGweak : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P G j))
    (hFtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P F j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aF j))
    (hGtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P G j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aG j))
    (p : Fin d → SL(2, ℤ) → ℕ)
    (hpole : ∀ j γ, ((-(p j γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((mixedComponent P F j - mixedComponent P G j) ∣[k] γ)).orderTop)
    (hclear : ∀ j γ, p j γ ≤ m * N)
    (hcoeff : ∀ j n,
      lowerCutoff m N (u j) t ≤ n → n ≤ upperCutoff B m N (u j) t →
        (aF j).coeff n = (aG j).coeff n) :
    F = G := by
  have hmixed : ∀ j, mixedComponent P F j = mixedComponent P G j := by
    intro j
    let f := mixedComponent P F j
    let g := mixedComponent P G j
    have hf : IsWeakForm (Gamma N) k f := hFweak j
    have hg : IsWeakForm (Gamma N) k g := hGweak j
    have hfg : IsWeakForm (Gamma N) k (f - g) := hf.sub hg
    have hbounded := hfg.isBoundedAtImInfty_discriminant_pow_mul_of_pole_bounds
      m (p j) (hpole j) (hclear j)
    have hzero : f - g = 0 := by
      apply hfg.eq_zero_of_sturm_bound m hbounded
      intro ell hl hu
      rw [UpperHalfPlane.laurentQExpansion_sub
        hf.meromorphicAt_cuspFunction_level hg.meromorphicAt_cuspFunction_level,
        HahnSeries.coeff_sub]
      have coeff_shift (a : LaurentSeries ℂ) :
          (HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t a).coeff ell =
            if (t : ℤ) ∣ ell - u j then a.coeff ((ell - u j) / t) else 0 := by
        rw [HahnSeries.coeff_single_mul, one_mul]
        split_ifs with h
        · obtain ⟨n, hn⟩ := h
          rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
          simp
        · exact LaurentSeries.coeff_expand_of_not_dvd t a h
      rw [hFtransport j, hGtransport j, coeff_shift, coeff_shift]
      split_ifs with hdiv
      · have ht : (t : ℤ) * ((ell - u j) / t) + u j = ell := by
          obtain ⟨n, hn⟩ := hdiv
          rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
          omega
        have hwindow := (supported_index_mem_window_iff B m N t (u j)
          ((ell - u j) / t)).mp (by
            simpa [ht, hB, Int.cast_natCast] using And.intro hl hu)
        rw [hcoeff j _ hwindow.1 hwindow.2]
        exact sub_self _
      · exact sub_self _
    exact sub_eq_zero.mp hzero
  funext τ j
  have hv : (P : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ =
      (P : Matrix (Fin d) (Fin d) ℂ) *ᵥ G τ := by
    funext i
    exact congrFun (hmixed i) τ
  have := congrArg (fun v ↦ (↑P⁻¹ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) hv
  simpa [Matrix.mulVec_mulVec] using congrFun this j

/-- Actual-function endpoint: holomorphy, scalar-slash covariance, cusp growth, and the
independently supplied congruence kernel derive the mixed scalar weak forms consumed by the
character-shifted comparison theorem. -/
theorem eq_of_actual_character_shifted_coefficients
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} [NeZero N] (k : ℤ) (m B : ℕ)
    (hB : B = ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12)
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (u : Fin d → ℤ) (P : GL (Fin d) ℂ)
    (F G : ℍ → Fin d → ℂ)
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (hGgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (aF aG : Fin d → LaurentSeries ℂ)
    (hFtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P F j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aF j))
    (hGtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P G j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aG j))
    (p : Fin d → SL(2, ℤ) → ℕ)
    (hpole : ∀ j γ, ((-(p j γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((mixedComponent P F j - mixedComponent P G j) ∣[k] γ)).orderTop)
    (hclear : ∀ j γ, p j γ ≤ m * N)
    (hcoeff : ∀ j n,
      lowerCutoff m N (u j) t ≤ n → n ≤ upperCutoff B m N (u j) t →
        (aF j).coeff n = (aG j).coeff n) :
    F = G := by
  have hFw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ F τ i) :=
    isWeakForm_coordinate_of_kernel ρ hΓ hker F hFhol hFaut hFgrowth
  have hGw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ G τ i) :=
    isWeakForm_coordinate_of_kernel ρ hΓ hker G hGhol hGaut hGgrowth
  exact eq_of_character_shifted_coefficients k m B hB t u P F G aF aG
    (isWeakForm_mixedComponent P F hFw) (isWeakForm_mixedComponent P G hGw)
    hFtransport hGtransport p hpole hclear hcoeff

/-- Fully actual character-shifted comparison.  Periodicity, meromorphy, residue transport, and
the canonical integral shifts are all derived from the supplied automorphy and congruence kernel. -/
theorem eq_of_actual_character_gauge_coefficients
    {d : ℕ} {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (k : ℤ) (m B : ℕ)
    (hB : B = ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12)
    (ρ : Γ →* GL (Fin d) ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (w t : ℕ+) (hN : N = (t : ℕ) * (w : ℕ)) (Tw : Γ)
    (hTw : (Tw : SL(2, ℤ)) = ModularGroup.T ^ (w : ℕ))
    (P : GL (Fin d) ℂ) (r : Fin d → ℝ)
    (hdiag : (P : Matrix (Fin d) (Fin d) ℂ) * (ρ Tw).val *
        (P⁻¹ : GL (Fin d) ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j < 1)
    (F G : ℍ → Fin d → ℂ)
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : Fin d),
      (((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (hGgrowth : ∀ (j : Fin d) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (p : Fin d → SL(2, ℤ) → ℕ)
    (hpole : ∀ j γ, ((-(p j γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((mixedComponent P F j - mixedComponent P G j) ∣[k] γ)).orderTop)
    (hclear : ∀ j γ, p j γ ≤ m * N)
    (hcoeff : ∀ j n,
      lowerCutoff m N (normalizedShift t (r j)) t ≤ n →
      n ≤ upperCutoff B m N (normalizedShift t (r j)) t →
      characterGaugeCoeff w (r j) P F j n = characterGaugeCoeff w (r j) P G j n) :
    F = G := by
  have : NeZero N := ⟨by rw [hN]; exact Nat.mul_ne_zero t.ne_zero w.ne_zero⟩
  have hTwPow : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N := by
    calc
      (Tw : SL(2, ℤ)) ^ (t : ℕ) =
          (ModularGroup.T ^ (w : ℕ)) ^ (t : ℕ) := by rw [hTw]
      _ = ModularGroup.T ^ ((w : ℕ) * (t : ℕ)) := by rw [← pow_mul]
      _ = ModularGroup.T ^ N := by rw [hN, Nat.mul_comm]
  have hu : ∀ j, ((t : ℕ) : ℝ) * r j = normalizedShift t (r j) := fun j ↦
    (normalizedShift_spec_of_kernel ρ hΓ hker t Tw hTwPow P r hdiag hr0 hr1 j).1
  have hFw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ F τ i) :=
    isWeakForm_coordinate_of_kernel ρ hΓ hker F hFhol hFaut hFgrowth
  have hGw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ G τ i) :=
    isWeakForm_coordinate_of_kernel ρ hΓ hker G hGhol hGaut hGgrowth
  have hFmixed : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P F j) :=
    isWeakForm_mixedComponent P F hFw
  have hGmixed : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P G j) :=
    isWeakForm_mixedComponent P G hGw
  have hFshift := mixedComponent_vadd_width ρ w Tw hTw P r hdiag F hFaut
  have hGshift := mixedComponent_vadd_width ρ w Tw hTw P r hdiag G hGaut
  have hFper : ∀ j, Periodic (characterGauge w (r j) P F j ∘ ofComplex) (w : ℝ) :=
    periodic_characterGauge_comp_ofComplex_of_vadd w r P F hFshift
  have hGper : ∀ j, Periodic (characterGauge w (r j) P G j ∘ ofComplex) (w : ℝ) :=
    periodic_characterGauge_comp_ofComplex_of_vadd w r P G hGshift
  have hFmer : ∀ j, MeromorphicAt
      (cuspFunction (w : ℝ) (characterGauge w (r j) P F j)) 0 := fun j ↦
    meromorphicAt_cuspFunction_characterGauge w (r j) P F j (hFmixed j) (hFper j)
  have hGmer : ∀ j, MeromorphicAt
      (cuspFunction (w : ℝ) (characterGauge w (r j) P G j)) 0 := fun j ↦
    meromorphicAt_cuspFunction_characterGauge w (r j) P G j (hGmixed j) (hGper j)
  refine eq_of_actual_character_shifted_coefficients k m B hB ρ hΓ hker t
    (fun j ↦ normalizedShift t (r j)) P F G hFhol hGhol hFaut hGaut hFgrowth hGgrowth
    (fun j ↦ characterGaugeSeries w (r j) P F j)
    (fun j ↦ characterGaugeSeries w (r j) P G j) ?_ ?_ p hpole hclear ?_
  · intro j
    rw [hN]
    push_cast
    exact laurentQExpansion_mixedComponent_eq_shifted_expand
      w t (r j) _ (hu j) P F j (hFper j) (hFmer j)
  · intro j
    rw [hN]
    push_cast
    exact laurentQExpansion_mixedComponent_eq_shifted_expand
      w t (r j) _ (hu j) P G j (hGper j) (hGmer j)
  · simpa only [characterGaugeCoeff] using hcoeff

end

end TauCeti.CharacterShiftedSturmComparison
