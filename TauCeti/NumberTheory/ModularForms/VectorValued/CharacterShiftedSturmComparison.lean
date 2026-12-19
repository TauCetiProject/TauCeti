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
public import TauCeti.NumberTheory.ModularForms.WeakForm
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
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp (by
    rw [← Complex.exp_natCast_mul] at h
    convert h using 1)
  have hfac : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hzr : (t : ℝ) * r = z := by
    have hzr' : ((t : ℝ) * r : ℂ) = (z : ℂ) := mul_left_cancel₀ hfac (by
      calc
        2 * (Real.pi : ℂ) * Complex.I * ((t : ℂ) * (r : ℂ)) =
            (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
              convert hz using 1; ring
        _ = 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) := by ring)
    apply Complex.ofReal_injective
    simpa using hzr'
  refine ⟨z, ⟨hzr, ?_, ?_⟩, ?_⟩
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
  have hconj : ∀ q : ℕ, (P * R * P⁻¹) ^ q = P * R ^ q * P⁻¹ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [pow_succ, pow_succ, ih]
        group
  have hDpow : D ^ n = 1 := by
    rw [← hD, hconj, hpow]
    simp
  have hepow : e ^ n = 1 := by
    apply Matrix.GeneralLinearGroup.diagonal_injective
    simpa [D] using hDpow
  exact congrArg Units.val (congrFun hepow j)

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
def lowerCutoff (m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  -(((m : ℤ) * (N : ℤ) + u) / t)

/-- The upper endpoint is the exact Euclidean floor. -/
def upperCutoff (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  Int.ediv ((B : ℤ) - (m : ℤ) * (N : ℤ) - u) t

/-- Number of integral shifted coefficients in the closed comparison window.  `Int.toNat`
implements the required truncation only after the two exact integer endpoints have been formed. -/
def testLength (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℕ :=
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
    simpa [testLength] using Int.toNat_le_toNat (show
      upperCutoff B m N u t - lowerCutoff m N u t + 1 ≤ (B : ℤ) + 1 by omega)

/-- An explicit common exponent simultaneously clears a uniform pole bound and makes the
cleared scalar weight nonnegative. -/
def uniformClearingExponent (k : ℤ) (N pmax : ℕ) : ℕ :=
  max ((pmax + N - 1) / N) (((-k).toNat + 12 - 1) / 12)

/-- The explicit uniform exponent clears every pole of size at most `pmax` and makes the
discriminant-shifted weight nonnegative. -/
theorem uniformClearingExponent_spec (k : ℤ) (N pmax : ℕ) (hN : 0 < N) :
    pmax ≤ uniformClearingExponent k N pmax * N ∧
      0 ≤ k + 12 * (uniformClearingExponent k N pmax : ℤ) := by
  have hpceil : pmax ≤ N * ((pmax + N - 1) / N) := by
    rw [← Nat.ceilDiv_eq_add_pred_div]
    exact (ceilDiv_le_iff_le_mul hN).mp le_rfl
  have hkceil : (-k).toNat ≤ 12 * (((-k).toNat + 12 - 1) / 12) := by
    rw [← Nat.ceilDiv_eq_add_pred_div]
    exact (ceilDiv_le_iff_le_mul (by omega)).mp le_rfl
  have hpmax : (pmax + N - 1) / N ≤ uniformClearingExponent k N pmax :=
    le_max_left _ _
  have hkmax : ((-k).toNat + 12 - 1) / 12 ≤ uniformClearingExponent k N pmax :=
    le_max_right _ _
  constructor
  · rw [mul_comm]
    exact hpceil.trans (Nat.mul_le_mul_left N hpmax)
  · by_cases hk : 0 ≤ k
    · positivity
    · have hkcast : ((-k).toNat : ℤ) = -k := by
        rw [Int.toNat_of_nonneg (by omega)]
      have hkmul : ((12 * (((-k).toNat + 12 - 1) / 12) : ℕ) : ℤ) ≤
          12 * (uniformClearingExponent k N pmax : ℤ) := by
        exact_mod_cast Nat.mul_le_mul_left 12 hkmax
      have hkceilInt : ((-k).toNat : ℤ) ≤
          ((12 * (((-k).toNat + 12 - 1) / 12) : ℕ) : ℤ) := by
        exact_mod_cast hkceil
      calc
        0 = k + ((-k).toNat : ℤ) := by rw [hkcast]; ring
        _ ≤ k + ((12 * (((-k).toNat + 12 - 1) / 12) : ℕ) : ℤ) :=
          add_le_add_right hkceilInt k
        _ ≤ k + 12 * (uniformClearingExponent k N pmax : ℤ) :=
          add_le_add_right hkmul k

/-- A coordinate after the fixed invertible change of basis. -/
def mixedComponent {d : ℕ} (P : GL (Fin d) ℂ) (F : ℍ → Fin d → ℂ)
    (j : Fin d) (τ : ℍ) : ℂ :=
  ((P : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ) j

/-- Remove the normalized translation character from a mixed coordinate at width `w`. -/
def characterGauge {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (τ : ℍ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (r / (w : ℝ)) * (τ : ℂ)) *
    mixedComponent P F j τ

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
def characterGaugeSeries {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) : LaurentSeries ℂ :=
  UpperHalfPlane.laurentQExpansion (w : ℝ) (characterGauge w r P F j)

/-- An actual character-shifted Laurent coefficient. -/
def characterGaugeCoeff {d : ℕ} (w : ℕ+) (r : ℝ) (P : GL (Fin d) ℂ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) : ℂ :=
  (characterGaugeSeries w r P F j).coeff n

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

/-- The exact Laurent pole bounds imply all-cusp boundedness after multiplying by the supplied
power of the discriminant.  This is the analytic clearing stage of the shifted comparison. -/
private theorem isBoundedAtImInfty_discriminant_pow_mul_of_pole_bounds
    {N : ℕ} [NeZero N] (k : ℤ) (m : ℕ) (f g : ℍ → ℂ)
    (hfg : IsWeakForm (Gamma N) k (f - g))
    (p : SL(2, ℤ) → ℕ)
    (hpole : ∀ γ, ((-(p γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (N : ℝ) ((f - g) ∣[k] γ)).orderTop)
    (hclear : ∀ γ, p γ ≤ m * N) :
    ∀ γ : SL(2, ℤ), IsBoundedAtImInfty
      ((((f - g) * discriminant ^ m : ℍ → ℂ) ∣[k + 12 * (m : ℤ)] γ)) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hΔm := isWeakForm_discriminant.pow m
  have hweight : k + 12 * (m : ℤ) = k + (m : ℤ) * 12 := by ring
  intro γ
  rw [hweight, mul_slash_SL2, hΔm.slash_eq γ (Subgroup.mem_top γ)]
  have hper : Periodic ((((f - g) ∣[k] γ : ℍ → ℂ)) ∘ ofComplex) (N : ℝ) := by
    simpa [CongruenceSubgroup.strictLevel_Gamma] using
      periodic_slash_comp_ofComplex hfg.slash_eq γ
  have hmer : MeromorphicAt (cuspFunction (N : ℝ) ((f - g) ∣[k] γ)) 0 := by
    simpa only [CongruenceSubgroup.strictLevel_Gamma] using
      hfg.meromorphicAt_cuspFunction_slash γ
  let Np : ℕ+ := ⟨N, hNpos⟩
  have hΔ : IsWeakForm (Gamma 1) 12 discriminant :=
    isWeakForm_discriminant.mono le_top
  have hΔper1 : Periodic (discriminant ∘ ofComplex) (1 : ℝ) := by
    simpa using hΔ.periodic_level
  have hΔmer1 : MeromorphicAt (cuspFunction (1 : ℝ) discriminant) 0 := by
    convert hΔ.meromorphicAt_cuspFunction_level using 1
    norm_num
  have hΔmer : MeromorphicAt (cuspFunction (N : ℝ) discriminant) 0 := by
    simpa [Np] using UpperHalfPlane.meromorphicAt_cuspFunction_pnat_mul one_pos
      hΔper1 hΔmer1 Np
  have hΔper : Periodic (discriminant ∘ ofComplex) (N : ℝ) := by
    convert hΔper1.nsmul N using 1
    norm_num [nsmul_eq_mul]
  have hΔan : AnalyticAt ℂ (cuspFunction (1 : ℝ) discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL
  have hΔorder :
      (UpperHalfPlane.laurentQExpansion (N : ℝ) discriminant).orderTop =
        ((N : ℤ) : WithTop ℤ) := by
    rw [show (N : ℝ) = (Np : ℕ) * (1 : ℝ) by simp [Np],
      UpperHalfPlane.laurentQExpansion_pnat_mul hΔper1 hΔmer1 Np,
      LaurentSeries.orderTop_expand,
      UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan,
      PowerSeries.orderTop_coe, ModularForm.discriminant_qExpansion_order]
    simp [Np]
  let A := UpperHalfPlane.laurentQExpansion (N : ℝ) ((f - g) ∣[k] γ)
  let D := UpperHalfPlane.laurentQExpansion (N : ℝ) discriminant
  have hseries : UpperHalfPlane.laurentQExpansion (N : ℝ)
      (((f - g) ∣[k] γ) * discriminant ^ m) = A * D ^ m := by
    dsimp [A, D]
    rw [UpperHalfPlane.laurentQExpansion_mul hmer
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m),
      UpperHalfPlane.laurentQExpansion_pow hΔmer m]
  have hnonneg : 0 ≤ (UpperHalfPlane.laurentQExpansion (N : ℝ)
      (((f - g) ∣[k] γ) * discriminant ^ m)).orderTop := by
    rw [hseries, HahnSeries.orderTop_mul, HahnSeries.orderTop_pow, hΔorder]
    cases hA : A.orderTop using WithTop.recTopCoe with
    | top => simp
    | coe a =>
        have hp := hpole γ
        have hc := hclear γ
        change ((-(p γ : ℤ) : ℤ) : WithTop ℤ) ≤ A.orderTop at hp
        rw [hA] at hp
        norm_cast at hp ⊢
        simp only [nsmul_eq_mul] at *
        omega
  have hprodper : Periodic
      (((((f - g) ∣[k] γ) * discriminant ^ m : ℍ → ℂ) ∘ ofComplex)) (N : ℝ) := by
    intro z
    exact congrArg₂ (· * ·) (hper z) (congrArg (· ^ m) (hΔper z))
  have hprodmer : MeromorphicAt
      (cuspFunction (N : ℝ) (((f - g) ∣[k] γ) * discriminant ^ m)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul hmer
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hΔmer m)
  exact Tendsto.isBigO_one ℝ (UpperHalfPlane.tendsto_laurentQExpansion_coeff_zero
    (by exact_mod_cast hNpos) hprodper hprodmer hnonneg)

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
    have hbounded : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty
        ((((f - g) * discriminant ^ m : ℍ → ℂ) ∣[k + 12 * (m : ℤ)] γ)) := by
      exact isBoundedAtImInfty_discriminant_pow_mul_of_pole_bounds k m f g hfg (p j)
        (hpole j) (hclear j)
    have hΔw : IsWeakForm (Gamma N) 12 discriminant :=
      isWeakForm_discriminant.mono le_top
    have hprodw : IsWeakForm (Gamma N) (k + 12 * (m : ℤ))
        ((f - g) * discriminant ^ m) := by
      convert hfg.mul (hΔw.pow m) using 1
      ring
    obtain ⟨H, hH⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hprodw, hbounded⟩
    have hhan : AnalyticAt ℂ
        (cuspFunction N ((f - g) * discriminant ^ m)) 0 := by
      rw [← hH]
      simpa only [CongruenceSubgroup.strictLevel_Gamma, SlashAction.slash_one] using
        (ModularFormClass.analyticAt_cuspFunction_slash H 1)
    let A := UpperHalfPlane.laurentQExpansion (N : ℝ) (f - g)
    let D := UpperHalfPlane.laurentQExpansion (N : ℝ) discriminant
    have hseries : UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((f - g) * discriminant ^ m) = A * D ^ m := by
      dsimp [A, D]
      rw [UpperHalfPlane.laurentQExpansion_mul hfg.meromorphicAt_cuspFunction_level
        (UpperHalfPlane.meromorphicAt_cuspFunction_pow
          hΔw.meromorphicAt_cuspFunction_level m),
        UpperHalfPlane.laurentQExpansion_pow hΔw.meromorphicAt_cuspFunction_level m]
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let Np : ℕ+ := ⟨N, hNpos⟩
    have hΔ1 : IsWeakForm (Gamma 1) 12 discriminant :=
      isWeakForm_discriminant.mono le_top
    have hΔper1 : Periodic (discriminant ∘ ofComplex) (1 : ℝ) := by
      simpa using hΔ1.periodic_level
    have hΔmer1 : MeromorphicAt (cuspFunction (1 : ℝ) discriminant) 0 := by
      convert hΔ1.meromorphicAt_cuspFunction_level using 1
      norm_num
    have hΔan : AnalyticAt ℂ (cuspFunction (1 : ℝ) discriminant) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
        one_mem_strictPeriods_SL
    have hDorder : D.orderTop = ((N : ℤ) : WithTop ℤ) := by
      dsimp [D]
      rw [show (N : ℝ) = (Np : ℕ) * (1 : ℝ) by simp [Np],
        UpperHalfPlane.laurentQExpansion_pnat_mul hΔper1 hΔmer1 Np,
        LaurentSeries.orderTop_expand,
        UpperHalfPlane.laurentQExpansion_of_analyticAt hΔan,
        PowerSeries.orderTop_coe, ModularForm.discriminant_qExpansion_order]
      simp [Np]
    have hDpow : (D ^ m).orderTop =
        (((m : ℤ) * (N : ℤ)) : WithTop ℤ) := by
      rw [HahnSeries.orderTop_pow, hDorder]
      norm_cast
    have hsnonneg : 0 ≤ (UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((f - g) * discriminant ^ m)).orderTop :=
      (UpperHalfPlane.analyticAt_cuspFunction_iff_orderTop_laurentQExpansion_nonneg
        hprodw.meromorphicAt_cuspFunction_level).mp hhan
    rw [hseries, HahnSeries.orderTop_mul, hDpow] at hsnonneg
    have hAlower : (((-((m : ℤ) * (N : ℤ))) : ℤ) : WithTop ℤ) ≤ A.orderTop := by
      cases hAo : A.orderTop using WithTop.recTopCoe with
      | top => exact le_top
      | coe a =>
          rw [hAo] at hsnonneg
          norm_cast at hsnonneg ⊢
          omega
    let cutoff : ℤ := (B : ℤ) - (m : ℤ) * (N : ℤ)
    have hAcut : (((cutoff + 1 : ℤ) : WithTop ℤ)) ≤ A.orderTop := by
      rw [HahnSeries.le_orderTop_iff_forall]
      intro ell hell
      norm_cast at hell
      by_cases hlow : ell < -((m : ℤ) * (N : ℤ))
      · exact HahnSeries.coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr hlow).trans_le hAlower)
      · dsimp [A]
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
        · rw [hcoeff j]
          · exact sub_self _
          · exact (supported_index_mem_window_iff B m N t (u j)
              ((ell - u j) / t)).mp (by
                have ht : (t : ℤ) * ((ell - u j) / t) + u j = ell := by
                  obtain ⟨n, hn⟩ := hdiv
                  rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
                  omega
                simpa [ht] using And.intro (le_of_not_gt hlow)
                  (show ell ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) by
                    dsimp [cutoff] at hell
                    omega)) |>.1
          · exact (supported_index_mem_window_iff B m N t (u j)
              ((ell - u j) / t)).mp (by
                have ht : (t : ℤ) * ((ell - u j) / t) + u j = ell := by
                  obtain ⟨n, hn⟩ := hdiv
                  rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
                  omega
                simpa [ht] using And.intro (le_of_not_gt hlow)
                  (show ell ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) by
                    dsimp [cutoff] at hell
                    omega)) |>.2
        · exact sub_self _
    have hprodBound : ((((B + 1 : ℕ) : ℤ) : WithTop ℤ)) ≤
        (A * D ^ m).orderTop := by
      rw [HahnSeries.orderTop_mul, hDpow]
      cases hAo : A.orderTop using WithTop.recTopCoe with
      | top => simp
      | coe a =>
          rw [hAo] at hAcut
          norm_cast at hAcut ⊢
          dsimp [cutoff] at hAcut
          omega
    have hlaurentBound : ((((B + 1 : ℕ) : ℤ) : WithTop ℤ)) ≤
        (UpperHalfPlane.laurentQExpansion (N : ℝ)
          ((f - g) * discriminant ^ m)).orderTop := by
      rw [hseries]
      exact hprodBound
    have hqcoeff : ∀ i : ℕ, i ≤ B →
        (qExpansion (N : ℝ) ((f - g) * discriminant ^ m)).coeff i = 0 := by
      intro i hi
      have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop
        ((WithTop.coe_lt_coe.mpr (show (i : ℤ) < (B + 1 : ℕ) by omega)).trans_le
          hlaurentBound)
      simpa [UpperHalfPlane.laurentQExpansion_of_analyticAt hhan] using hz
    have hqorder : ((B : ℕ) : ENat) <
        (qExpansion (N : ℝ) ((f - g) * discriminant ^ m)).order := by
      have hn := PowerSeries.nat_le_order
        (qExpansion (N : ℝ) ((f - g) * discriminant ^ m)) (B + 1)
        (fun i hi ↦ hqcoeff i (Nat.le_of_lt_succ hi))
      exact (show ((B : ℕ) : ENat) < ((B + 1 : ℕ) : ENat) by
        exact_mod_cast Nat.lt_succ_self B).trans_le hn
    have hHzero : H = 0 := by
      apply ModularForm.sturm_bound_finiteIndex_SL2Z H
      simpa [CongruenceSubgroup.strictWidthInfty_Gamma, hH, hB] using hqorder
    funext τ
    have hzero : (f τ - g τ) * discriminant τ ^ m = 0 := by
      have hval := congrFun hH τ
      rw [hHzero] at hval
      simpa using hval.symm
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
      (pow_ne_zero m (discriminant_ne_zero τ)))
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
