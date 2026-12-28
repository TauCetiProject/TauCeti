/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.VectorValued.Intertwiner
public import TauCeti.NumberTheory.ModularForms.VectorValued.SturmBound
public import TauCeti.NumberTheory.ModularForms.WeakForm.PrincipalPart
public import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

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

/-- If `ρ` is trivial on `Γ ∩ Γ(N)` and `Tw ^ t = T ^ N`, then `ρ Tw ^ t = 1`. -/
theorem translation_monodromy_pow_eq_one
    {M : Type*} [Monoid M] {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* M)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N) :
    ρ Tw ^ (t : ℕ) = 1 := by
  have hTN : ModularGroup.T ^ N ∈ Gamma N := by
    simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) N dvd_rfl
  rw [← map_pow]
  apply hker
  rw [Subgroup.coe_pow, hTw]
  exact hTN

private theorem diagonal_entry_pow_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R P : GL ι ℂ) (r : ι → ℝ) (n : ℕ)
    (hdiag : (P : Matrix ι ι ℂ) * R.val *
        (P⁻¹ : GL ι ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (hpow : R ^ n = 1) (j : ι) :
    Complex.exp (2 * Real.pi * Complex.I * r j) ^ n = 1 := by
  let e : ι → ℂˣ := fun i ↦
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * r i)) (Complex.exp_ne_zero _)
  let D : GL ι ℂ := Matrix.GeneralLinearGroup.diagonal e
  have hD : P * R * P⁻¹ = D := by
    apply Units.ext
    simpa [D, e] using hdiag
  have hepow : e j ^ n = 1 :=
    Matrix.GeneralLinearGroup.diagonal_entry_pow_eq_one R P e n hD hpow j
  simpa only [e, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
    congrArg Units.val hepow

/-- If `ρ` is trivial on `Γ ∩ Γ(N)`, `Tw ^ t = T ^ N`, and `P` diagonalizes `ρ Tw` with entries
`exp (2 π i r j)` where `0 ≤ r j < 1`, then there is a unique integer `u` with
`t * r j = u` and `0 ≤ u < t`. -/
theorem existsUnique_int_eq_mul_mem_Ico_of_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL ι ℂ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N)
    (P : GL ι ℂ) (r : ι → ℝ)
    (hdiag : (P : Matrix ι ι ℂ) * (ρ Tw).val *
        (P⁻¹ : GL ι ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (j : ι) (hr0 : 0 ≤ r j) (hr1 : r j < 1) :
    ∃! u : ℤ, ((t : ℕ) : ℝ) * r j = u ∧ 0 ≤ u ∧ u < t := by
  apply Complex.existsUnique_int_eq_mul_mem_Ico_of_exp_two_pi_mul_I_pow_eq_one
    t (r j) hr0 hr1
  exact diagonal_entry_pow_eq_one (ρ Tw) P r t
    hdiag (translation_monodromy_pow_eq_one ρ hker t Tw hTw) j

/-- The canonical integral representative of a normalized shift. -/
def normalizedShift (t : ℕ+) (r : ℝ) : ℤ := ⌊((t : ℕ) : ℝ) * r⌋

/-- The canonical shift is the floor of the width-scaled exponent. -/
theorem normalizedShift_def (t : ℕ+) (r : ℝ) :
    normalizedShift t r = ⌊((t : ℕ) : ℝ) * r⌋ := (rfl)

/-- An integral width-scaled exponent is already the canonical shift. -/
theorem normalizedShift_eq_of_mul_eq (t : ℕ+) (r : ℝ) {u : ℤ}
    (h : ((t : ℕ) : ℝ) * r = u) : normalizedShift t r = u := by
  simp only [normalizedShift_def, h, Int.floor_intCast]

/-- At exponent `r = 0`, the canonical shift is zero at every width. -/
@[simp] theorem normalizedShift_zero (t : ℕ+) : normalizedShift t 0 = 0 := by
  exact normalizedShift_eq_of_mul_eq t 0 (by simp)

/-- Kernel monodromy identifies the width-scaled character exponent with its canonical integral
representative. -/
theorem mul_eq_normalizedShift_of_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL ι ℂ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N)
    (P : GL ι ℂ) (r : ι → ℝ)
    (hdiag : (P : Matrix ι ι ℂ) * (ρ Tw).val *
        (P⁻¹ : GL ι ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j))) (j : ι) :
    ((t : ℕ) : ℝ) * r j = normalizedShift t (r j) := by
  have hpow := diagonal_entry_pow_eq_one (ρ Tw) P r t hdiag
    (translation_monodromy_pow_eq_one ρ hker t Tw hTw) j
  obtain ⟨u, hu⟩ := Complex.exists_int_eq_mul_of_exp_two_pi_mul_I_pow_eq_one (t : ℕ) (r j) hpow
  rwa [normalizedShift_eq_of_mul_eq t (r j) hu]

/-- Kernel monodromy proves that the canonical shifted exponent is exact and normalized. -/
theorem normalizedShift_spec_of_kernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {N : ℕ}
    (ρ : Γ →* GL ι ℂ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (t : ℕ+) (Tw : Γ)
    (hTw : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N)
    (P : GL ι ℂ) (r : ι → ℝ)
    (hdiag : (P : Matrix ι ι ℂ) * (ρ Tw).val *
        (P⁻¹ : GL ι ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (j : ι) (hr0 : 0 ≤ r j) (hr1 : r j < 1) :
    ((t : ℕ) : ℝ) * r j = normalizedShift t (r j) ∧
      0 ≤ normalizedShift t (r j) ∧ normalizedShift t (r j) < t := by
  refine ⟨mul_eq_normalizedShift_of_kernel ρ hker t Tw hTw P r hdiag j, ?_⟩
  obtain ⟨u, ⟨hu, hu0, hu1⟩, _⟩ :=
    existsUnique_int_eq_mul_mem_Ico_of_kernel ρ hker t Tw hTw P r hdiag j hr0 hr1
  rw [normalizedShift_eq_of_mul_eq t (r j) hu]
  exact ⟨hu0, hu1⟩

/-- The least integer `n` satisfying `-mN ≤ tn + u`, where `m` is the pole-clearing
discriminant exponent, `N` is the level width, `u` is the residue shift, and `t` is the width
enlargement factor. -/
def lowerCutoff (m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  -(((m : ℤ) * (N : ℤ) + u) / t)

/-- The greatest integer `n` satisfying `tn + u ≤ B - mN`, where `B` is the scalar Sturm bound,
`m` is the pole-clearing discriminant exponent, `N` is the level width, `u` is the residue shift,
and `t` is the width enlargement factor. -/
def upperCutoff (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℤ :=
  ((B : ℤ) - (m : ℤ) * (N : ℤ) - u) / t

/-- Number of integral shifted coefficients in the closed comparison window.  `Int.toNat`
implements the required truncation only after the two exact integer endpoints have been formed. -/
def testLength (B m N : ℕ) (u : ℤ) (t : ℕ+) : ℕ :=
  (upperCutoff B m N u t - lowerCutoff m N u t + 1).toNat

/-- The lower endpoint is the negated Euclidean quotient. -/
theorem lowerCutoff_def (m N : ℕ) (u : ℤ) (t : ℕ+) :
    lowerCutoff m N u t = -(((m : ℤ) * (N : ℤ) + u) / t) := (rfl)

/-- The upper endpoint is the Euclidean quotient of the remaining scalar bound. -/
theorem upperCutoff_def (B m N : ℕ) (u : ℤ) (t : ℕ+) :
    upperCutoff B m N u t = ((B : ℤ) - (m : ℤ) * (N : ℤ) - u) / t := (rfl)

/-- The window length truncates only after taking the exact endpoint difference. -/
theorem testLength_def (B m N : ℕ) (u : ℤ) (t : ℕ+) :
    testLength B m N u t =
      (upperCutoff B m N u t - lowerCutoff m N u t + 1).toNat := (rfl)

/-- The test length counts exactly the indices in the closed comparison window. -/
theorem testLength_eq_card (B m N : ℕ) (u : ℤ) (t : ℕ+) :
    testLength B m N u t =
      (Finset.Icc (lowerCutoff m N u t) (upperCutoff B m N u t)).card := by
  rw [Int.card_Icc, testLength_def]
  congr 1
  omega

/-- A supported residue-class index lies in the scalar Sturm window exactly when its original
shifted index lies between the two explicit cutoffs. -/
theorem lowerCutoff_le_and_le_upperCutoff_iff (B m N : ℕ) (t : ℕ+) (u n : ℤ) :
    lowerCutoff m N u t ≤ n ∧ n ≤ upperCutoff B m N u t ↔
      -((m : ℤ) * (N : ℤ)) ≤ (t : ℤ) * n + u ∧
        (t : ℤ) * n + u ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · rw [lowerCutoff_def, neg_le] at hl
      have h := Int.mul_le_of_le_ediv (by exact_mod_cast t.pos) hl
      have h' : -((t : ℤ) * n) ≤ (m : ℤ) * (N : ℤ) + u := by
        calc
          -((t : ℤ) * n) = -n * (t : ℤ) := by ring
          _ ≤ _ := h
      omega
    · rw [upperCutoff_def] at hu
      have h := Int.mul_le_of_le_ediv (by exact_mod_cast t.pos) hu
      have h' : (t : ℤ) * n ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) - u := by
        simpa [mul_comm] using h
      omega
  · rintro ⟨hl, hu⟩
    constructor
    -- Expose just the lower-cutoff definition in the hypothesis for Euclidean division.
    · dsimp [lowerCutoff]
      rw [neg_le]
      apply Int.le_ediv_of_mul_le (by exact_mod_cast t.pos)
      calc
        -n * (t : ℤ) = -((t : ℤ) * n) := by ring
        _ ≤ (m : ℤ) * (N : ℤ) + u := by omega
    · rw [upperCutoff_def]
      apply Int.le_ediv_of_mul_le (by exact_mod_cast t.pos)
      calc
        n * (t : ℤ) = (t : ℤ) * n := by ring
        _ ≤ (B : ℤ) - (m : ℤ) * (N : ℤ) - u := by omega

/-- A residue-class window never asks for more coefficients than the full scalar Sturm window.
This includes the empty interval and does not assume that the residue `u` is normalized. -/
theorem testLength_le_add_one (B m N : ℕ) (t : ℕ+) (u : ℤ) :
    testLength B m N u t ≤ B + 1 := by
  by_cases hempty : upperCutoff B m N u t < lowerCutoff m N u t
  · simp only [testLength]
    omega
  · have hLU : lowerCutoff m N u t ≤ upperCutoff B m N u t := by omega
    have hleft := (lowerCutoff_le_and_le_upperCutoff_iff B m N t u
      (lowerCutoff m N u t)).mp ⟨le_rfl, hLU⟩
    have hright := (lowerCutoff_le_and_le_upperCutoff_iff B m N t u
      (upperCutoff B m N u t)).mp ⟨hLU, le_rfl⟩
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
def mixedComponent {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ) (F : ℍ → ι → ℂ)
    (j : ι) (τ : ℍ) : ℂ :=
  ((P : Matrix ι ι ℂ) *ᵥ F τ) j

/-- Evaluate a mixed coordinate using the underlying matrix action. -/
theorem mixedComponent_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ) (F : ℍ → ι → ℂ)
    (j : ι) (τ : ℍ) :
    mixedComponent P F j τ = ((P : Matrix ι ι ℂ) *ᵥ F τ) j := (rfl)

/-- The identity change of basis returns the original coordinate. -/
@[simp] theorem mixedComponent_one {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ℍ → ι → ℂ) (j : ι) :
    mixedComponent 1 F j = fun τ ↦ F τ j := by
  funext τ
  simp [mixedComponent]

/-- Mixing preserves the zero vector-valued function. -/
@[simp] theorem mixedComponent_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ) (j : ι) :
    mixedComponent P 0 j = 0 := by
  funext τ
  simp [mixedComponent]

/-- Mixing preserves pointwise addition. -/
theorem mixedComponent_add {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ)
    (F G : ℍ → ι → ℂ) (j : ι) :
    mixedComponent P (F + G) j = mixedComponent P F j + mixedComponent P G j := by
  funext τ
  simp [mixedComponent, Matrix.mulVec_add]

/-- Mixing preserves pointwise subtraction. -/
theorem mixedComponent_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ)
    (F G : ℍ → ι → ℂ) (j : ι) :
    mixedComponent P (F - G) j = mixedComponent P F j - mixedComponent P G j := by
  funext τ
  simp [mixedComponent, Matrix.mulVec_sub]

/-- Mixing commutes with scalar multiplication. -/
theorem mixedComponent_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (P : GL ι ℂ)
    (c : ℂ) (F : ℍ → ι → ℂ) (j : ι) :
    mixedComponent P (c • F) j = c • mixedComponent P F j := by
  funext τ
  simp [mixedComponent, Matrix.mulVec_smul]

/-- Equality of every mixed coordinate is equivalent to equality of the original vector-valued
functions. -/
theorem mixedComponent_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : GL ι ℂ) (F G : ℍ → ι → ℂ) :
    (∀ j, mixedComponent P F j = mixedComponent P G j) ↔ F = G := by
  constructor
  · intro h
    funext τ
    apply Matrix.mulVec_injective_of_isUnit P.isUnit
    funext j
    simpa only [mixedComponent_apply] using congrFun (h j) τ
  · rintro rfl
    exact fun _ ↦ rfl

/-- A constant finite change of coordinates preserves the native scalar weak-form predicate. -/
theorem isWeakForm_mixedComponent
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (P : GL ι ℂ)
    (F : ℍ → ι → ℂ)
    (hF : ∀ i, IsWeakForm Γ k (fun τ ↦ F τ i)) (j : ι) :
    IsWeakForm Γ k (mixedComponent P F j) := by
  classical
  rw [← mem_weakFormCarrier_iff]
  have hsum : (∑ i : ι,
      (P : Matrix ι ι ℂ) j i • (fun τ ↦ F τ i)) ∈
      weakFormCarrier Γ k :=
    (weakFormCarrier Γ k).sum_mem fun i _ ↦
      (weakFormCarrier Γ k).smul_mem
        ((P : Matrix ι ι ℂ) j i) ((mem_weakFormCarrier_iff _ _ _).mpr (hF i))
  convert hsum using 1
  funext τ
  simp [mixedComponent, Matrix.mulVec_apply, dotProduct, smul_eq_mul]

private theorem isBigO_exponentGauge_mixedComponent_exp
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ+) (r C : ℝ) (P : GL ι ℂ)
    (F : ℍ → ι → ℂ) (j : ι)
    (hF : mixedComponent P F j =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (C * τ.im)) :
    UpperHalfPlane.exponentGauge (w : ℝ) (r : ℂ) (mixedComponent P F j) =O[atImInfty]
      fun τ : ℍ ↦ Real.exp ((2 * Real.pi * (r / (w : ℝ)) + C) * τ.im) := by
  have hexp :
      (fun τ : ℍ ↦ Complex.exp
        (-(2 * Real.pi * Complex.I * (r : ℂ) * (τ : ℂ) / (w : ℝ)))) =O[atImInfty]
        fun τ : ℍ ↦ Real.exp ((2 * Real.pi * (r / (w : ℝ))) * τ.im) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, .of_forall fun τ ↦ ?_⟩
    rw [one_mul, Complex.norm_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    norm_num [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring_nf
    exact le_refl (Real.pi * r * τ.im * ((w : ℝ))⁻¹ * 2 : ℝ)
  refine (hexp.mul hF).congr'
    (Eventually.of_forall fun τ ↦
      (UpperHalfPlane.exponentGauge_apply (w : ℝ) (r : ℂ) (mixedComponent P F j) τ).symm)
    (Eventually.of_forall fun τ ↦ ?_)
  change Real.exp ((2 * Real.pi * (r / (w : ℝ))) * τ.im) *
      Real.exp (C * τ.im) = _
  rw [← Real.exp_add]
  congr 2
  ring

/-- If a mixed component is a weak form and its exponent gauge is periodic with width `w`,
then that gauge is meromorphic at the cusp in the width-`w` local parameter. -/
theorem meromorphicAt_cuspFunction_exponentGauge_mixedComponent
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (w : ℕ+) (r : ℝ) (P : GL ι ℂ) (F : ℍ → ι → ℂ) (j : ι)
    (hF : IsWeakForm Γ k (mixedComponent P F j))
    (hper : Periodic
      (UpperHalfPlane.exponentGauge (w : ℝ) (r : ℂ) (mixedComponent P F j) ∘ ofComplex)
      (w : ℝ)) :
    MeromorphicAt (cuspFunction (w : ℝ)
      (UpperHalfPlane.exponentGauge (w : ℝ) (r : ℂ) (mixedComponent P F j))) 0 := by
  obtain ⟨C, hC⟩ := hF.exists_isBigO_exp 1
  have hmix : mixedComponent P F j =O[atImInfty]
      fun τ : ℍ ↦ Real.exp (C * τ.im) := by
    simpa only [SlashAction.slash_one] using hC
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp
    (by exact_mod_cast w.pos) hper
    (.of_forall fun τ ↦
      UpperHalfPlane.mdifferentiable_exponentGauge hF.mdifferentiable τ)
    (isBigO_exponentGauge_mixedComponent_exp w r C P F j hmix)

/-- Let the mixed components of `F` and `G` be weak forms on `Γ(N)` with the supplied
residue-class Laurent expansions. If each difference of mixed components has all-cusp Laurent
pole bounds at most `m * N` and the supplied coefficients agree throughout the explicit shifted
window for the Sturm bound of weight `k + 12 * m`, then `F = G`. -/
theorem eq_of_isWeakForm_of_coeff_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] (k : ℤ) (m B : ℕ)
    (hB : B = ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12)
    (t : ℕ+) (u : ι → ℤ) (P : GL ι ℂ)
    (F G : ℍ → ι → ℂ)
    (aF aG : ι → LaurentSeries ℂ)
    (hFweak : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P F j))
    (hGweak : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P G j))
    (hFtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P F j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aF j))
    (hGtransport : ∀ j,
      UpperHalfPlane.laurentQExpansion (N : ℝ) (mixedComponent P G j) =
        HahnSeries.single (u j) 1 * LaurentSeries.expand ℂ t (aG j))
    (p : ι → SL(2, ℤ) → ℕ)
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
    have hbounded := forall_isBoundedAtImInfty_slash_mul_discriminant_pow_of_cuspPoleBounds
      m (fun _ ↦ N) (p j) (fun _ ↦ NeZero.pos N)
      (fun γ ↦ (hfg.slash_of_normal γ).periodic_level)
      (fun γ ↦ (hfg.slash_of_normal γ).meromorphicAt_cuspFunction_level)
      (hpole j) (hclear j)
    have hzero : f - g = 0 := by
      apply hfg.eq_zero_of_sturm_bound m hbounded
      intro ell hl hu
      rw [UpperHalfPlane.laurentQExpansion_sub
        hf.meromorphicAt_cuspFunction_level hg.meromorphicAt_cuspFunction_level,
        HahnSeries.coeff_sub]
      rw [hFtransport j, hGtransport j, LaurentSeries.coeff_single_mul_expand,
        LaurentSeries.coeff_single_mul_expand]
      split_ifs with hdiv
      · have ht : (t : ℤ) * ((ell - u j) / t) + u j = ell := by
          obtain ⟨n, hn⟩ := hdiv
          rw [hn, Int.mul_ediv_cancel_left _ (by exact_mod_cast t.ne_zero)]
          omega
        have hwindow := (lowerCutoff_le_and_le_upperCutoff_iff B m N t (u j)
          ((ell - u j) / t)).mpr (by
            simpa [ht, hB, Int.cast_natCast] using And.intro hl hu)
        rw [hcoeff j _ hwindow.1 hwindow.2]
        exact sub_self _
      · exact sub_self _
    exact sub_eq_zero.mp hzero
  exact (mixedComponent_eq_iff P F G).mp hmixed

/-- Let `F` and `G` have holomorphic components, weight-`k` automorphy under `ρ : Γ →* GL ι ℂ`,
and at most exponential growth at every cusp. Suppose `Γ(N) ≤ Γ`, `ρ` is trivial on `Γ ∩ Γ(N)`,
`N = t * w`, `Tw = T ^ w`, and `P` diagonalizes `ρ Tw` with entries `exp (2 π i r j)`.
If each difference of mixed components has all-cusp Laurent pole bounds at most `m * N`,
and the exponent-gauge coefficients agree between the explicit cutoffs for the canonical
shifts and the Sturm bound of weight `k + 12 * m`, then `F = G`. -/
theorem eq_of_exponentGaugeCoeff_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (k : ℤ) (m B : ℕ)
    (hB : B = ((k + 12 * (m : ℤ)) * (Gamma N).index).toNat / 12)
    (ρ : Γ →* GL ι ℂ) (hΓ : Gamma N ≤ Γ)
    (hker : ∀ γ : Γ, (γ : SL(2, ℤ)) ∈ Gamma N → ρ γ = 1)
    (w t : ℕ+) (hN : N = (t : ℕ) * (w : ℕ)) (Tw : Γ)
    (hTw : (Tw : SL(2, ℤ)) = ModularGroup.T ^ (w : ℕ))
    (P : GL ι ℂ) (r : ι → ℝ)
    (hdiag : (P : Matrix ι ι ℂ) * (ρ Tw).val *
        (P⁻¹ : GL ι ℂ).val =
      Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * r j)))
    (F G : ℍ → ι → ℂ)
    (hFhol : ∀ j, MDiff (fun τ ↦ F τ j))
    (hGhol : ∀ j, MDiff (fun τ ↦ G τ j))
    (hFaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      (((fun z ↦ F z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ F τ) j)
    (hGaut : ∀ (γ : Γ) (τ : ℍ) (j : ι),
      (((fun z ↦ G z j) ∣[k] (γ : SL(2, ℤ))) τ) = ((ρ γ).val *ᵥ G τ) j)
    (hFgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ F τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (hGgrowth : ∀ (j : ι) (g : SL(2, ℤ)), ∃ C : ℝ,
      ((fun τ ↦ G τ j) ∣[k] g) =O[atImInfty]
        (fun τ : ℍ ↦ Real.exp (C * τ.im)))
    (p : ι → SL(2, ℤ) → ℕ)
    (hpole : ∀ j γ, ((-(p j γ : ℤ) : ℤ) : WithTop ℤ) ≤
      (UpperHalfPlane.laurentQExpansion (N : ℝ)
        ((mixedComponent P F j - mixedComponent P G j) ∣[k] γ)).orderTop)
    (hclear : ∀ j γ, p j γ ≤ m * N)
    (hcoeff : ∀ j n,
      lowerCutoff m N (normalizedShift t (r j)) t ≤ n →
      n ≤ upperCutoff B m N (normalizedShift t (r j)) t →
      (UpperHalfPlane.laurentQExpansion (w : ℝ)
        (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P F j))).coeff n =
      (UpperHalfPlane.laurentQExpansion (w : ℝ)
        (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P G j))).coeff n) :
    F = G := by
  have : NeZero N := ⟨by rw [hN]; exact Nat.mul_ne_zero t.ne_zero w.ne_zero⟩
  have hTwPow : ((Tw : SL(2, ℤ)) ^ (t : ℕ)) = ModularGroup.T ^ N := by
    calc
      (Tw : SL(2, ℤ)) ^ (t : ℕ) =
          (ModularGroup.T ^ (w : ℕ)) ^ (t : ℕ) := by rw [hTw]
      _ = ModularGroup.T ^ ((w : ℕ) * (t : ℕ)) := by rw [← pow_mul]
      _ = ModularGroup.T ^ N := by rw [hN, Nat.mul_comm]
  have hu : ∀ j, ((t : ℕ) : ℝ) * r j = normalizedShift t (r j) := fun j ↦
    mul_eq_normalizedShift_of_kernel ρ hker t Tw hTwPow P r hdiag j
  have hFw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ F τ i) :=
    fun i ↦ TauCeti.VectorValuedModularForm.isWeakForm_apply ρ hΓ hker hFhol hFaut hFgrowth i
  have hGw : ∀ i, IsWeakForm (Gamma N) k (fun τ ↦ G τ i) :=
    fun i ↦ TauCeti.VectorValuedModularForm.isWeakForm_apply ρ hΓ hker hGhol hGaut hGgrowth i
  have hFmixed : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P F j) :=
    isWeakForm_mixedComponent P F hFw
  have hGmixed : ∀ j, IsWeakForm (Gamma N) k (mixedComponent P G j) :=
    isWeakForm_mixedComponent P G hGw
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast w.ne_zero
  have hdiag' :
      ((P⁻¹)⁻¹ : GL ι ℂ).val * (ρ Tw).val * (P⁻¹ : GL ι ℂ).val =
        Matrix.diagonal (fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (r j : ℂ))) := by
    simpa using hdiag
  have hFtrans : ∀ τ, F ((w : ℝ) +ᵥ τ) = (ρ Tw).val *ᵥ F τ := by
    intro τ
    funext j
    have hj : (((fun z ↦ F z j) ∣[k] (ModularGroup.T ^ (w : ℕ))) τ) =
        ((ρ Tw).val *ᵥ F τ) j := by
      simpa only [hTw] using hFaut Tw τ j
    rw [← zpow_natCast, TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_natCast] at hj
    exact hj
  have hGtrans : ∀ τ, G ((w : ℝ) +ᵥ τ) = (ρ Tw).val *ᵥ G τ := by
    intro τ
    funext j
    have hj : (((fun z ↦ G z j) ∣[k] (ModularGroup.T ^ (w : ℕ))) τ) =
        ((ρ Tw).val *ᵥ G τ) j := by
      simpa only [hTw] using hGaut Tw τ j
    rw [← zpow_natCast, TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_natCast] at hj
    exact hj
  have hFper : ∀ j, Periodic
      (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P F j) ∘ ofComplex)
        (w : ℝ) :=
    (TauCeti.VectorValuedModularForm.forall_vadd_eq_mulVec_iff_periodic_exponentGauge
      (h := (w : ℝ)) (M := (ρ Tw).val) (E := P⁻¹) (r := fun j ↦ (r j : ℂ))
      (F := F) hw hdiag').mp hFtrans
  have hGper : ∀ j, Periodic
      (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P G j) ∘ ofComplex)
        (w : ℝ) :=
    (TauCeti.VectorValuedModularForm.forall_vadd_eq_mulVec_iff_periodic_exponentGauge
      (h := (w : ℝ)) (M := (ρ Tw).val) (E := P⁻¹) (r := fun j ↦ (r j : ℂ))
      (F := G) hw hdiag').mp hGtrans
  have hFmer : ∀ j, MeromorphicAt
      (cuspFunction (w : ℝ)
        (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P F j))) 0 :=
    fun j ↦ meromorphicAt_cuspFunction_exponentGauge_mixedComponent
      w (r j) P F j (hFmixed j) (hFper j)
  have hGmer : ∀ j, MeromorphicAt
      (cuspFunction (w : ℝ)
        (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P G j))) 0 :=
    fun j ↦ meromorphicAt_cuspFunction_exponentGauge_mixedComponent
      w (r j) P G j (hGmixed j) (hGper j)
  refine eq_of_isWeakForm_of_coeff_eq k m B hB t
    (fun j ↦ normalizedShift t (r j)) P F G
    (fun j ↦ UpperHalfPlane.laurentQExpansion (w : ℝ)
      (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P F j)))
    (fun j ↦ UpperHalfPlane.laurentQExpansion (w : ℝ)
      (UpperHalfPlane.exponentGauge (w : ℝ) (r j : ℂ) (mixedComponent P G j)))
    hFmixed hGmixed ?_ ?_ p hpole hclear ?_
  · intro j
    rw [hN]
    push_cast
    have hd : (t : ℂ) * (r j : ℂ) - 0 = (normalizedShift t (r j) : ℤ) := by
      rw [sub_zero]
      exact_mod_cast hu j
    simpa only [UpperHalfPlane.exponentGauge_zero_exponent] using
      (UpperHalfPlane.laurentQExpansion_pnat_mul_exponentGauge
        (t := t) (h := (w : ℝ)) (r := (r j : ℂ)) (s := 0)
        (d := normalizedShift t (r j)) (f := mixedComponent P F j)
        (by exact_mod_cast w.pos) (hFper j) (hFmer j) hd)
  · intro j
    rw [hN]
    push_cast
    have hd : (t : ℂ) * (r j : ℂ) - 0 = (normalizedShift t (r j) : ℤ) := by
      rw [sub_zero]
      exact_mod_cast hu j
    simpa only [UpperHalfPlane.exponentGauge_zero_exponent] using
      (UpperHalfPlane.laurentQExpansion_pnat_mul_exponentGauge
        (t := t) (h := (w : ℝ)) (r := (r j : ℂ)) (s := 0)
        (d := normalizedShift t (r j)) (f := mixedComponent P G j)
        (by exact_mod_cast w.pos) (hGper j) (hGmer j) hd)
  · exact hcoeff

end

end TauCeti.CharacterShiftedSturmComparison
