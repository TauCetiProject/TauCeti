/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

/-!
# Actual weak-form and principal-part carriers

This file constructs the genuine submodules of vector-valued weak and
gauged-holomorphic modular forms.  It does not assert the analytic index,
existence of a bijective exponent, a polynomial basis, or duality.
-/

noncomputable section

public section

open UpperHalfPlane Matrix
open scoped BigOperators MatrixGroups Manifold ModularForm

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- A complex `d`-dimensional representation of the full integral modular group. -/
abbrev Rep (d : ℕ) := SL(2, ℤ) →* GL (Fin d) ℂ

/-- The functions on the upper half-plane with values in `ℂ^d`. -/
abbrev Values (d : ℕ) := ℍ → Fin d → ℂ

/-- The analytic, modular-covariance, and cusp-growth conditions for a weak
vector-valued modular form of integral weight `k` and representation `ρ`. -/
def NativeWeak {d : ℕ} (k : ℤ) (ρ : Rep d) (F : Values d) : Prop :=
  (∀ j, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun τ => F τ j) ∧
  (∀ (γ : SL(2, ℤ)) (τ : ℍ), F (γ • τ) =
    ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) •
      ((ρ γ : Matrix (Fin d) (Fin d) ℂ) *ᵥ F τ)) ∧
  ∀ j, ∀ a b C : ℝ, 0 < C → ∃ A B : ℝ, ∀ τ : ℍ,
    a ≤ τ.re → τ.re ≤ b → C ≤ τ.im → ‖F τ j‖ ≤ A * Real.exp (B * τ.im)

/-- The compatibility between the weight and the action of the central element `-1`. -/
def CentralCompatible {d : ℕ} (k : ℤ) (ρ : Rep d) : Prop :=
  ((ρ (-1) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
    ((-1 : ℂ) ^ k) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- A submodule whose elements are exactly the native weak forms of weight `k` and
representation `ρ`. -/
def ExactWeakCarrier {d : ℕ} (k : ℤ) (ρ : Rep d)
    (W : Submodule ℂ (Values d)) : Prop := ∀ F, F ∈ W ↔ NativeWeak k ρ F

private theorem nativeWeak_zero {d : ℕ} (k : ℤ) (ρ : Rep d) :
    NativeWeak k ρ (0 : Values d) := by
  refine ⟨fun _ ↦ mdifferentiable_const, ?_, ?_⟩
  · intro γ τ
    simp
  · intro j a b C _hC
    exact ⟨0, 0, fun τ _ha _hb _hτ ↦ by simp⟩

private theorem nativeWeak_add {d : ℕ} {k : ℤ} {ρ : Rep d} {F G : Values d}
    (hF : NativeWeak k ρ F) (hG : NativeWeak k ρ G) : NativeWeak k ρ (F + G) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  rcases hG with ⟨hGd, hGc, hGg⟩
  refine ⟨fun j ↦ (hFd j).add (hGd j), ?_, ?_⟩
  · intro γ τ
    rw [Pi.add_apply, hFc γ τ, hGc γ τ]
    let a : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k
    let M : Matrix (Fin d) (Fin d) ℂ := ρ γ
    change a • (M *ᵥ F τ) + a • (M *ᵥ G τ) = a • (M *ᵥ (F τ + G τ))
    rw [Matrix.mulVec_add, smul_add]
  · intro j a b C hC
    obtain ⟨AF, BF, hF⟩ := hFg j a b C hC
    obtain ⟨AG, BG, hG⟩ := hGg j a b C hC
    refine ⟨|AF| + |AG|, |BF| + |BG|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    have hBF : BF * τ.im ≤ (|BF| + |BG|) * τ.im :=
      mul_le_mul_of_nonneg_right
        ((le_abs_self BF).trans (le_add_of_nonneg_right (abs_nonneg BG))) him
    have hBG : BG * τ.im ≤ (|BF| + |BG|) * τ.im :=
      mul_le_mul_of_nonneg_right
        ((le_abs_self BG).trans (le_add_of_nonneg_left (abs_nonneg BF))) him
    calc
      ‖(F + G) τ j‖ ≤ ‖F τ j‖ + ‖G τ j‖ := norm_add_le _ _
      _ ≤ AF * Real.exp (BF * τ.im) + AG * Real.exp (BG * τ.im) :=
        add_le_add (hF τ ha hb hτ) (hG τ ha hb hτ)
      _ ≤ |AF| * Real.exp ((|BF| + |BG|) * τ.im) +
          |AG| * Real.exp ((|BF| + |BG|) * τ.im) := by
        apply add_le_add
        · exact mul_le_mul (le_abs_self AF) (Real.exp_le_exp.mpr hBF)
            (Real.exp_pos _).le (abs_nonneg AF)
        · exact mul_le_mul (le_abs_self AG) (Real.exp_le_exp.mpr hBG)
            (Real.exp_pos _).le (abs_nonneg AG)
      _ = (|AF| + |AG|) * Real.exp ((|BF| + |BG|) * τ.im) := by ring

private theorem nativeWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} (c : ℂ) {F : Values d}
    (hF : NativeWeak k ρ F) : NativeWeak k ρ (c • F) := by
  rcases hF with ⟨hFd, hFc, hFg⟩
  refine ⟨fun j ↦ by
    change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((fun _ : ℍ ↦ c) * fun τ ↦ F τ j)
    exact mdifferentiable_const.mul (hFd j), ?_, ?_⟩
  · intro γ τ
    rw [Pi.smul_apply, hFc γ τ]
    let a : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k
    let M : Matrix (Fin d) (Fin d) ℂ := ρ γ
    change c • (a • (M *ᵥ F τ)) = a • (M *ᵥ (c • F τ))
    rw [Matrix.mulVec_smul]
    simp only [smul_smul]
    rw [mul_comm c]
  · intro j a b C hC
    obtain ⟨A, B, hF⟩ := hFg j a b C hC
    refine ⟨‖c‖ * |A|, |B|, fun τ ha hb hτ ↦ ?_⟩
    have him : 0 ≤ τ.im := le_of_lt τ.im_pos
    have hB : B * τ.im ≤ |B| * τ.im :=
      mul_le_mul_of_nonneg_right (le_abs_self B) him
    calc
      ‖(c • F) τ j‖ = ‖c‖ * ‖F τ j‖ := by
        change ‖c * F τ j‖ = _
        exact norm_mul c (F τ j)
      _ ≤ ‖c‖ * (A * Real.exp (B * τ.im)) :=
        mul_le_mul_of_nonneg_left (hF τ ha hb hτ) (norm_nonneg c)
      _ ≤ ‖c‖ * (|A| * Real.exp (|B| * τ.im)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (le_abs_self A) (Real.exp_le_exp.mpr hB)
            (Real.exp_pos _).le (abs_nonneg A)) (norm_nonneg c)
      _ = (‖c‖ * |A|) * Real.exp (|B| * τ.im) := by ring

/-- The actual weak-form dictionary is closed under the complex vector-space operations. -/
theorem weakSpace_exists {d : ℕ} (k : ℤ) (ρ : Rep d) :
    ∃ W : Submodule ℂ (Values d), ExactWeakCarrier k ρ W := by
  let W : Submodule ℂ (Values d) := {
    carrier := {F | NativeWeak k ρ F}
    zero_mem' := nativeWeak_zero k ρ
    add_mem' := nativeWeak_add
    smul_mem' := nativeWeak_smul
  }
  exact ⟨W, fun F ↦ Iff.rfl⟩

/-- A choice of complex exponents diagonalizing the translation matrix of `ρ`. -/
structure Exponent {d : ℕ} (ρ : Rep d) where
  /-- The chosen exponent for each component. -/
  value : Fin d → ℂ
  t_eq : ((ρ ModularGroup.T : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
    Matrix.diagonal (fun j => Complex.exp (2 * Real.pi * Complex.I * value j))

/-- Componentwise finite principal parts, including the coefficient of degree zero. -/
abbrev PrincipalParts (d : ℕ) := Fin d → (ℕ →₀ ℂ)

/-- The component of `F` after removing the exponential prescribed by `e`. -/
def gaugeFunction {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) : ℍ → ℂ :=
  fun τ => Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)) * F τ j

/-- The Laurent coefficient of the gauged component at an integral degree. -/
def gaugeCoeff {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (n : ℤ) : ℂ :=
  (TauCeti.UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j)).coeff n

theorem principalSupport_finite {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) :
    (Function.support (fun m : ℕ => gaugeCoeff e F j (-(m : ℤ)))).Finite := by
  obtain ⟨N, hN⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
    1 (gaugeFunction e F j)
  refine (Set.finite_Iic N).subset ?_
  intro m hm
  change m ≤ N
  by_contra hmn
  change gaugeCoeff e F j (-(m : ℤ)) ≠ 0 at hm
  apply hm
  unfold gaugeCoeff
  exact TauCeti.UpperHalfPlane.laurentQExpansion_coeff_eq_zero_of_lt_neg
    (h := 1) (f := gaugeFunction e F j) (k := N) (n := -(m : ℤ)) hN (by omega)

/-- Principal parts whose Laurent exponents lie between `-N` and `0` in every row. -/
abbrev PrincipalPartsAtCutoff (d N : ℕ) :=
  Fin d → Finsupp.supported ℂ ℂ {r : ℕ | r < N + 1}

/-- Restrict an arbitrary principal part to the coefficients of degrees `0` through `N`. -/
def principalPartCoordinates (d N : ℕ) : PrincipalParts d →ₗ[ℂ] (Fin d → Fin (N + 1) → ℂ) where
  toFun P j r := P j r.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The truncated coordinate is the coefficient at the designated degree. -/
theorem principalPartCoordinates_apply {d N : ℕ} (P : PrincipalParts d)
    (j : Fin d) (r : Fin (N + 1)) :
    principalPartCoordinates d N P j r = P j r.val := by
  unfold principalPartCoordinates
  rfl

/-- At fixed cutoff, every coordinate vector specifies a unique supported principal part. -/
def principalPartCutoffEquiv (d N : ℕ) :
    PrincipalPartsAtCutoff d N ≃ₗ[ℂ] (Fin d → Fin (N + 1) → ℂ) :=
  LinearEquiv.piCongrRight fun _ ↦
    (Finsupp.supportedEquivFinsupp (R := ℂ) (M := ℂ) {r : ℕ | r < N + 1}).trans
      ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).trans
        (LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) Fin.equivSubtype.symm))

/-- In the supported space, the forward map reads the same coefficient at each degree. -/
theorem principalPartCutoffEquiv_apply {d N : ℕ} (P : PrincipalPartsAtCutoff d N)
    (j : Fin d) (r : Fin (N + 1)) :
    principalPartCutoffEquiv d N P j r = (P j : ℕ →₀ ℂ) r.val := by
  unfold principalPartCutoffEquiv
  rfl

/-- At each retained degree, the reconstructed principal part recovers the given coordinate. -/
theorem principalPartCutoffEquiv_symm_apply {d N : ℕ}
    (c : Fin d → Fin (N + 1) → ℂ) (j : Fin d) (r : Fin (N + 1)) :
    ((principalPartCutoffEquiv d N).symm c j : ℕ →₀ ℂ) r.val = c j r := by
  rw [← principalPartCutoffEquiv_apply, LinearEquiv.apply_symm_apply]

/-- The inverse coordinate map extends by zero outside the chosen cutoff. -/
theorem principalPartCutoffEquiv_symm_apply_of_lt {d N : ℕ}
    (c : Fin d → Fin (N + 1) → ℂ) (j : Fin d) {r : ℕ} (hr : N < r) :
    ((principalPartCutoffEquiv d N).symm c j : ℕ →₀ ℂ) r = 0 :=
  (Finsupp.mem_supported' ℂ _).mp ((principalPartCutoffEquiv d N).symm c j).property r
    (Nat.not_lt_of_ge (Nat.succ_le_iff.mpr hr))

/-- The finite family of nonpositive Laurent coefficients of a vector-valued function. -/
def principalPart {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (F : Values d) : PrincipalParts d :=
  fun j => Finsupp.ofSupportFinite (fun m => gaugeCoeff e F j (-(m : ℤ)))
    (principalSupport_finite e F j)

/-- A linear map agreeing pointwise with extraction of the exact principal part. -/
def ExactPrincipalMap {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (W : Submodule ℂ (Values d)) (P : W →ₗ[ℂ] PrincipalParts d) : Prop :=
  ∀ F, P F = principalPart e F.val

private theorem gaugeFunction_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (j : Fin d) :
    gaugeFunction e (0 : Values d) j = 0 := by
  funext τ
  simp [gaugeFunction]

private theorem gaugeFunction_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F G : Values d) (j : Fin d) :
    gaugeFunction e (F + G) j = gaugeFunction e F j + gaugeFunction e G j := by
  funext τ
  simp only [gaugeFunction, Pi.add_apply]
  ring

private theorem gaugeFunction_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) (F : Values d) (j : Fin d) :
    gaugeFunction e (c • F) j = c • gaugeFunction e F j := by
  funext τ
  simp only [gaugeFunction, Pi.smul_apply, smul_eq_mul]
  ring

private theorem gaugeFunction_mdifferentiable {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gaugeFunction e F j) := by
  apply MDifferentiable.mul ?_ (hF.1 j)
  apply Complex.differentiable_exp.mdifferentiable.comp
  exact mdifferentiable_const.mul mdifferentiable_const |>.mul mdifferentiable_const |>.mul
    mdifferentiable_coe

private theorem gaugeFunction_periodic {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    Function.Periodic (gaugeFunction e F j ∘ ofComplex) 1 := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  have hT := congrFun (hF.2.1 ModularGroup.T τ) j
  rw [e.t_eq] at hT
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hT
  simp only [gaugeFunction, coe_vadd]
  rw [UpperHalfPlane.modular_T_smul] at hT
  have hfac :
      ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) = 1 := by
    norm_num [ModularGroup.T]
  rw [hfac, one_mul] at hT
  rw [hT]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  norm_num
  ring_nf

private theorem isBigO_exp_of_periodic_strip (f : ℍ → ℂ)
    (hper : Function.Periodic (f ∘ ofComplex) 1) {A B C : ℝ}
    (hbound : ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ 1 → C ≤ τ.im →
      ‖f τ‖ ≤ A * Real.exp (B * τ.im)) :
    f =O[atImInfty] fun τ ↦ Real.exp (B * τ.im) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|A|, ?_⟩
  have hCev : {τ : ℍ | C ≤ τ.im} ∈ atImInfty :=
    (UpperHalfPlane.atImInfty_mem _).2 ⟨C, fun τ hτ ↦ hτ⟩
  filter_upwards [hCev] with τ hτ
  let n : ℤ := ⌊τ.re⌋
  let τ₀ : ℍ := (-(n : ℝ)) +ᵥ τ
  have hnle : (n : ℝ) ≤ τ.re := Int.floor_le τ.re
  have hnlt : τ.re < (n : ℝ) + 1 := Int.lt_floor_add_one τ.re
  have hre0 : 0 ≤ τ₀.re := by
    simp only [τ₀]
    simp
    linarith
  have hre1 : τ₀.re ≤ 1 := by
    simp only [τ₀]
    simp
    linarith
  have him : τ₀.im = τ.im := by simp [τ₀]
  have heq : f τ₀ = f τ := by
    have hp : Function.Periodic (f ∘ ofComplex) (-(n : ℝ)) := by
      simpa using hper.int_mul (-n)
    have hpc := hp (τ : ℂ)
    simp only [Function.comp_apply] at hpc
    rwa [show (τ : ℂ) + (-(n : ℝ) : ℂ) = (τ₀ : ℂ) by
      simp only [τ₀]
      rw [coe_vadd]
      simpa using add_comm (τ : ℂ) (-(n : ℝ) : ℂ),
      ofComplex_apply, ofComplex_apply] at hpc
  rw [← heq]
  have hb := hbound τ₀ hre0 hre1 (by simpa [him] using hτ)
  calc
    ‖f τ₀‖ ≤ A * Real.exp (B * τ₀.im) := hb
    _ ≤ |A| * Real.exp (B * τ₀.im) := by
      gcongr
      exact le_abs_self A
    _ = |A| * ‖Real.exp (B * τ₀.im)‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ = |A| * ‖Real.exp (B * τ.im)‖ := by rw [him]

private theorem gaugeFunction_exp_factor_bound {d : ℕ} {ρ : Rep d}
    (e : Exponent ρ) (j : Fin d) (τ : ℍ) (hre0 : 0 ≤ τ.re) (hre1 : τ.re ≤ 1) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ))‖ ≤
      Real.exp (2 * Real.pi * |(e.value j).im| +
        (2 * Real.pi * |(e.value j).re|) * τ.im) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hrexp :
      (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)).re =
        2 * Real.pi * ((e.value j).im * τ.re + (e.value j).re * τ.im) := by
    norm_num [Complex.mul_re, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  rw [hrexp]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have himpart : (e.value j).im * τ.re ≤ |(e.value j).im| := by
    calc
      (e.value j).im * τ.re ≤ |(e.value j).im| * τ.re := by
        gcongr
        exact le_abs_self _
      _ ≤ |(e.value j).im| * 1 := by gcongr
      _ = |(e.value j).im| := mul_one _
  have hrepart : (e.value j).re * τ.im ≤ |(e.value j).re| * τ.im := by
    gcongr
    exact le_abs_self _
  calc
    2 * Real.pi * ((e.value j).im * τ.re + (e.value j).re * τ.im) ≤
        2 * Real.pi * (|(e.value j).im| + |(e.value j).re| * τ.im) :=
      mul_le_mul_of_nonneg_left (add_le_add himpart hrepart) hpi
    _ = 2 * Real.pi * |(e.value j).im| +
        2 * Real.pi * |(e.value j).re| * τ.im := by ring

private theorem gaugeFunction_strip_bound {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    ∃ A B : ℝ, ∀ τ : ℍ, 0 ≤ τ.re → τ.re ≤ 1 → 1 ≤ τ.im →
      ‖gaugeFunction e F j τ‖ ≤ A * Real.exp (B * τ.im) := by
  obtain ⟨A, B, hbound⟩ := hF.2.2 j 0 1 1 one_pos
  let A' : ℝ := |A| * Real.exp (2 * Real.pi * |(e.value j).im|)
  let B' : ℝ := |B| + 2 * Real.pi * |(e.value j).re|
  refine ⟨A', B', fun τ hre0 hre1 him ↦ ?_⟩
  have him0 : 0 ≤ τ.im := le_trans zero_le_one him
  have hexp := gaugeFunction_exp_factor_bound e j τ hre0 hre1
  have hB : B * τ.im ≤ |B| * τ.im :=
    mul_le_mul_of_nonneg_right (le_abs_self B) him0
  calc
    ‖gaugeFunction e F j τ‖ =
        ‖Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ))‖ * ‖F τ j‖ := by
      simp [gaugeFunction]
    _ ≤ Real.exp (2 * Real.pi * |(e.value j).im| +
          (2 * Real.pi * |(e.value j).re|) * τ.im) *
        (A * Real.exp (B * τ.im)) := by
      gcongr
      exact hbound τ hre0 hre1 him
    _ ≤ Real.exp (2 * Real.pi * |(e.value j).im| +
          (2 * Real.pi * |(e.value j).re|) * τ.im) *
        (|A| * Real.exp (|B| * τ.im)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (le_abs_self A) (Real.exp_le_exp.mpr hB)
          (Real.exp_pos _).le (abs_nonneg A)) (Real.exp_pos _).le
    _ = A' * Real.exp (B' * τ.im) := by
      have harg : B' * τ.im = |B| * τ.im +
          (2 * Real.pi * |(e.value j).re|) * τ.im := by
        simp only [B']
        ring
      rw [harg, Real.exp_add]
      simp only [A']
      rw [Real.exp_add]
      ring

private theorem gaugeFunction_meromorphic {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0 := by
  obtain ⟨A, B, hbound⟩ := gaugeFunction_strip_bound e hF j
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp one_pos
    (gaugeFunction_periodic e hF j) (.of_forall fun τ ↦ gaugeFunction_mdifferentiable e hF j τ)
    (isBigO_exp_of_periodic_strip _ (gaugeFunction_periodic e hF j) hbound)

private theorem gaugeCoeff_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (j : Fin d) (n : ℤ) : gaugeCoeff e (0 : Values d) j n = 0 := by
  unfold gaugeCoeff
  rw [gaugeFunction_zero]
  simp

private theorem gaugeCoeff_add {d : ℕ} {k : ℤ} {ρ : Rep d} (e : Exponent ρ)
    {F G : Values d} (hF : NativeWeak k ρ F) (hG : NativeWeak k ρ G)
    (j : Fin d) (n : ℤ) :
    gaugeCoeff e (F + G) j n = gaugeCoeff e F j n + gaugeCoeff e G j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_add, TauCeti.UpperHalfPlane.laurentQExpansion_add
    (gaugeFunction_meromorphic e hF j) (gaugeFunction_meromorphic e hG j)]
  rfl

private theorem gaugeCoeff_smul {d : ℕ} {k : ℤ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) (n : ℤ) :
    gaugeCoeff e (c • F) j n = c • gaugeCoeff e F j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_smul, TauCeti.UpperHalfPlane.laurentQExpansion_smul
    (gaugeFunction_meromorphic e hF j)]
  rfl

theorem principalPart_linearization {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ)
    (W : Submodule ℂ (Values d)) (hW : ExactWeakCarrier k ρ W) :
    ∃ P : W →ₗ[ℂ] PrincipalParts d, ExactPrincipalMap e W P := by
  let P : W →ₗ[ℂ] PrincipalParts d := {
    toFun F := principalPart e F.val
    map_add' F G := by
      funext j
      apply Finsupp.ext
      intro m
      change gaugeCoeff e (F.val + G.val) j (-(m : ℤ)) =
        gaugeCoeff e F.val j (-(m : ℤ)) + gaugeCoeff e G.val j (-(m : ℤ))
      exact gaugeCoeff_add e ((hW F.val).mp F.property) ((hW G.val).mp G.property) j _
    map_smul' c F := by
      funext j
      apply Finsupp.ext
      intro m
      change gaugeCoeff e (c • F.val) j (-(m : ℤ)) =
        c • gaugeCoeff e F.val j (-(m : ℤ))
      exact gaugeCoeff_smul e c ((hW F.val).mp F.property) j _
  }
  exact ⟨P, fun F ↦ rfl⟩

/-- A native weak form whose gauged Laurent coefficients vanish in negative degrees. -/
def HolomorphicWeak {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) (Y : Values d) : Prop :=
  NativeWeak k ρ Y ∧ ∀ j n, n < 0 → gaugeCoeff e Y j n = 0

/-- A submodule whose elements are exactly the gauged-holomorphic weak forms. -/
def ExactHolomorphicCarrier {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ)
    (H : Submodule ℂ (Values d)) : Prop := ∀ Y, Y ∈ H ↔ HolomorphicWeak k ρ e Y

private theorem holomorphicWeak_zero {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) :
    HolomorphicWeak k ρ e (0 : Values d) := by
  refine ⟨nativeWeak_zero k ρ, ?_⟩
  intro j n _hn
  exact gaugeCoeff_zero e j n

private theorem holomorphicWeak_add {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    {F G : Values d} (hF : HolomorphicWeak k ρ e F)
    (hG : HolomorphicWeak k ρ e G) : HolomorphicWeak k ρ e (F + G) := by
  refine ⟨nativeWeak_add hF.1 hG.1, ?_⟩
  intro j n hn
  rw [gaugeCoeff_add e hF.1 hG.1 j n, hF.2 j n hn, hG.2 j n hn, add_zero]

private theorem holomorphicWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    (c : ℂ) {F : Values d} (hF : HolomorphicWeak k ρ e F) :
    HolomorphicWeak k ρ e (c • F) := by
  refine ⟨nativeWeak_smul c hF.1, ?_⟩
  intro j n hn
  rw [gaugeCoeff_smul e c hF.1 j n, hF.2 j n hn, smul_zero]

theorem holomorphicSpace_exists {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) :
    ∃ H : Submodule ℂ (Values d), ExactHolomorphicCarrier k ρ e H := by
  let H : Submodule ℂ (Values d) := {
    carrier := {F | HolomorphicWeak k ρ e F}
    zero_mem' := holomorphicWeak_zero k ρ e
    add_mem' := holomorphicWeak_add
    smul_mem' := holomorphicWeak_smul
  }
  exact ⟨H, fun F ↦ Iff.rfl⟩


/-- Shifting every chosen exponent by one preserves the prescribed translation matrix. -/
def Exponent.shift {d : ℕ} {ρ : Rep d} (e : Exponent ρ) : Exponent ρ where
  value j := e.value j + 1
  t_eq := by
    rw [e.t_eq]
    apply Matrix.ext
    intro i j
    simp only [Matrix.diagonal_apply]
    split_ifs with hij
    · subst j
      rw [mul_add, Complex.exp_add]
      norm_num [Complex.exp_two_pi_mul_I]
    · rfl

private theorem gaugeFunction_shift {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) :
    gaugeFunction e.shift F j =
      (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ)⁻¹) * gaugeFunction e F j := by
  funext tau
  simp only [gaugeFunction, Exponent.shift, Pi.mul_apply, Function.Periodic.qParam]
  rw [show -2 * Complex.ofReal Real.pi * Complex.I * (e.value j + 1) * tau =
      -(2 * Complex.ofReal Real.pi * Complex.I * tau / 1) +
        (-2 * Complex.ofReal Real.pi * Complex.I * e.value j * tau) by ring, Complex.exp_add]
  rw [← Complex.exp_neg]
  norm_num
  ring

/-- Increasing the chosen exponent by one shifts every gauged Laurent coefficient down by one:
the new coefficient at `n` is the old coefficient at `n + 1`. -/
theorem gaugeCoeff_shift {d : ℕ} {k : ℤ} {ρ : Rep d} (e : Exponent ρ)
    {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) (n : ℤ) :
    gaugeCoeff e.shift F j n = gaugeCoeff e F j (n + 1) := by
  unfold gaugeCoeff
  rw [gaugeFunction_shift]
  rw [show (fun tau : ℍ => (Function.Periodic.qParam 1 tau)⁻¹) =
    (fun tau : ℍ => Function.Periodic.qParam 1 tau)⁻¹ by rfl]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_mul
    (TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt)
    (gaugeFunction_meromorphic e hF j)]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_inv
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1)]
  rw [TauCeti.UpperHalfPlane.qExpansion_qParam one_pos]
  simp [HahnSeries.coeff_single_mul]

/-- The index-zero boundary moves across an exponent shift: vanishing through degree zero
is equivalent to vanishing in strictly negative degrees after the shift. -/
theorem gaugeCoeff_nonpos_iff_shift_neg {d : ℕ} {k : ℤ} {ρ : Rep d} (e : Exponent ρ)
    {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    (∀ n, n ≤ 0 → gaugeCoeff e F j n = 0) ↔
      (∀ n, n < 0 → gaugeCoeff e.shift F j n = 0) := by
  constructor
  · intro h n hn
    rw [gaugeCoeff_shift e hF j n]
    exact h (n + 1) (by omega)
  · intro h n hn
    have hx := h (n - 1) (by omega)
    rw [gaugeCoeff_shift e hF j (n - 1)] at hx
    simpa only [sub_add_cancel] using hx

/-- The degree-zero-inclusive principal-part kernel is exactly the
gauged-holomorphic carrier for the exponent shifted by one. -/
theorem principalPart_kernel_eq_shift_holomorphic {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) (W : Submodule ℂ (Values d))
    (P : W →ₗ[ℂ] PrincipalParts d) (H : Submodule ℂ (Values d))
    (hW : ExactWeakCarrier k ρ W) (hP : ExactPrincipalMap e W P)
    (hH : ExactHolomorphicCarrier k ρ e.shift H) :
    P.ker = H.comap W.subtype := by
  ext F
  rw [LinearMap.mem_ker, Submodule.mem_comap]
  change P F = 0 ↔ F.val ∈ H
  rw [hP F, hH F.val]
  have hNative : NativeWeak k ρ F.val := (hW F.val).mp F.property
  constructor
  · intro hzero
    refine ⟨hNative, ?_⟩
    intro j n hn
    apply (gaugeCoeff_nonpos_iff_shift_neg e hNative j).mp ?_ n hn
    intro r hr
    let m : ℕ := (-r).toNat
    have hm : (m : ℤ) = -r := Int.toNat_of_nonneg (by omega)
    have hcoeff := congrArg (fun p : PrincipalParts d ↦ p j m) hzero
    change gaugeCoeff e F.val j (-(m : ℤ)) = 0 at hcoeff
    rwa [hm, neg_neg] at hcoeff
  · rintro ⟨_hNative, hneg⟩
    funext j
    apply Finsupp.ext
    intro m
    change gaugeCoeff e F.val j (-(m : ℤ)) = 0
    exact (gaugeCoeff_nonpos_iff_shift_neg e hNative j).mpr (hneg j)
      (-(m : ℤ)) (by omega)

end TauCeti.PrincipalPartsOfVectorValuedModularForms
