/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Supported
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.NativeWeak
import all TauCeti.NumberTheory.ModularForms.PrincipalParts.NativeWeak

public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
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

/-- Identify the width-one gauge with the existing upper-half-plane gauge. -/
theorem gaugeFunction_eq_exponentGauge {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) :
    gaugeFunction e F j =
      TauCeti.UpperHalfPlane.exponentGauge 1 (e.value j) (fun τ ↦ F τ j) := by
  funext τ
  rw [gaugeFunction, TauCeti.UpperHalfPlane.exponentGauge_apply]
  push_cast
  rw [div_one]
  congr 2
  ring

/-- The Laurent coefficient of the gauged component at an integral degree. -/
def gaugeCoeff {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (n : ℤ) : ℂ :=
  (TauCeti.UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j)).coeff n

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
  fun j => TauCeti.UpperHalfPlane.principalPart 1 (gaugeFunction e F j)

/-- Evaluate the actual principal part at a row and a nonnegative degree. -/
theorem principalPart_apply {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (r : ℕ) :
    principalPart e F j r = gaugeCoeff e F j (-(r : ℤ)) := by
  simp [principalPart, TauCeti.UpperHalfPlane.principalPart_apply, gaugeCoeff]

/-- A linear map agreeing pointwise with extraction of the exact principal part. -/
def ExactPrincipalMap {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (W : Submodule ℂ (Values d)) (P : W →ₗ[ℂ] PrincipalParts d) : Prop :=
  ∀ F, P F = principalPart e F.val

/-- Evaluate an exact linear principal-part map on its actual input function. -/
theorem ExactPrincipalMap.apply {d : ℕ} {ρ : Rep d} {e : Exponent ρ}
    {W : Submodule ℂ (Values d)} {P : W →ₗ[ℂ] PrincipalParts d}
    (hP : ExactPrincipalMap e W P) (F : W) : P F = principalPart e F.val := hP F

private theorem gaugeFunction_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (j : Fin d) :
    gaugeFunction e (0 : Values d) j = 0 := by
  rw [gaugeFunction_eq_exponentGauge]
  exact TauCeti.UpperHalfPlane.exponentGauge_zero 1 (e.value j)

private theorem gaugeFunction_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F G : Values d) (j : Fin d) :
    gaugeFunction e (F + G) j = gaugeFunction e F j + gaugeFunction e G j := by
  simp only [gaugeFunction_eq_exponentGauge]
  exact TauCeti.UpperHalfPlane.exponentGauge_add 1 (e.value j)
    (fun τ ↦ F τ j) (fun τ ↦ G τ j)

private theorem gaugeFunction_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) (F : Values d) (j : Fin d) :
    gaugeFunction e (c • F) j = c • gaugeFunction e F j := by
  simp only [gaugeFunction_eq_exponentGauge]
  exact TauCeti.UpperHalfPlane.exponentGauge_smul 1 (e.value j) c (fun τ ↦ F τ j)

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
  rw [gaugeFunction_eq_exponentGauge]
  apply (TauCeti.UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff one_ne_zero).mpr
  intro τ
  have hT := congrFun (hF.2.1 ModularGroup.T τ) j
  rw [e.t_eq] at hT
  simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hT
  rw [UpperHalfPlane.modular_T_smul] at hT
  have hfac :
      ((((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ k) = 1 := by
    norm_num [ModularGroup.T]
  rw [hfac, one_mul] at hT
  exact hT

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

/-- A native weak form has a meromorphic gauged row at the cusp. -/
theorem NativeWeak.meromorphicAt_gauge {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hF : NativeWeak k ρ F) (e : Exponent ρ) (j : Fin d) :
    MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0 :=
  gaugeFunction_meromorphic e hF j

private theorem gaugeCoeff_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (j : Fin d) (n : ℤ) : gaugeCoeff e (0 : Values d) j n = 0 := by
  unfold gaugeCoeff
  rw [gaugeFunction_zero]
  simp

private theorem gaugeCoeff_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    {F G : Values d} (j : Fin d)
    (hF : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0)
    (hG : MeromorphicAt (cuspFunction 1 (gaugeFunction e G j)) 0) (n : ℤ) :
    gaugeCoeff e (F + G) j n = gaugeCoeff e F j n + gaugeCoeff e G j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_add, TauCeti.UpperHalfPlane.laurentQExpansion_add
    hF hG]
  rfl

private theorem gaugeCoeff_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) {F : Values d} (j : Fin d)
    (hF : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (n : ℤ) :
    gaugeCoeff e (c • F) j n = c • gaugeCoeff e F j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_smul, TauCeti.UpperHalfPlane.laurentQExpansion_smul
    hF]
  rfl

theorem principalPart_linearization {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (W : Submodule ℂ (Values d))
    (hW : ∀ F ∈ W, ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) :
    ∃ P : W →ₗ[ℂ] PrincipalParts d, ExactPrincipalMap e W P := by
  let G (j : Fin d) : W →ₗ[ℂ] (ℍ → ℂ) := {
    toFun F := gaugeFunction e F.val j
    map_add' F H := gaugeFunction_add e F.val H.val j
    map_smul' c F := gaugeFunction_smul e c F.val j
  }
  let V (j : Fin d) := LinearMap.range (G j)
  have hV (j : Fin d) (f : V j) : MeromorphicAt (cuspFunction 1 f.val) 0 := by
    obtain ⟨F, hF⟩ := f.property
    rw [← hF]
    exact hW F.val F.property j
  let Q (j : Fin d) : W →ₗ[ℂ] (ℕ →₀ ℂ) :=
    (TauCeti.UpperHalfPlane.principalMap 1 (V j) (hV j)).comp (G j).rangeRestrict
  refine ⟨LinearMap.pi Q, ?_⟩
  intro F
  funext j
  apply Finsupp.ext
  intro r
  change TauCeti.UpperHalfPlane.principalMap 1 (V j) (hV j) ((G j).rangeRestrict F) r =
    principalPart e F.val j r
  rw [TauCeti.UpperHalfPlane.principalMap_apply, principalPart_apply]
  rfl

/-- A native weak form whose gauged Laurent coefficients vanish in negative degrees. -/
def HolomorphicWeak {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) (Y : Values d) : Prop :=
  NativeWeak k ρ Y ∧ ∀ j n, n < 0 → gaugeCoeff e Y j n = 0

/-- A submodule whose elements are exactly the gauged-holomorphic weak forms. -/
def ExactHolomorphicCarrier {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ)
    (H : Submodule ℂ (Values d)) : Prop := ∀ Y, Y ∈ H ↔ HolomorphicWeak k ρ e Y

/-- Read membership in an exact gauged-holomorphic carrier. -/
theorem ExactHolomorphicCarrier.mem_iff {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    {H : Submodule ℂ (Values d)} (hH : ExactHolomorphicCarrier k ρ e H) (F : Values d) :
    F ∈ H ↔ HolomorphicWeak k ρ e F := hH F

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
  rw [gaugeCoeff_add e j (hF.1.meromorphicAt_gauge e j)
    (hG.1.meromorphicAt_gauge e j) n, hF.2 j n hn, hG.2 j n hn, add_zero]

private theorem holomorphicWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    (c : ℂ) {F : Values d} (hF : HolomorphicWeak k ρ e F) :
    HolomorphicWeak k ρ e (c • F) := by
  refine ⟨nativeWeak_smul c hF.1, ?_⟩
  intro j n hn
  rw [gaugeCoeff_smul e c j (hF.1.meromorphicAt_gauge e j) n, hF.2 j n hn, smul_zero]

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

/-- The zero actual function has zero inclusive principal part in every exponential gauge. -/
@[simp]
theorem principalPart_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ) :
    principalPart e (0 : Values d) = 0 := by
  funext j
  apply Finsupp.ext
  intro m
  change principalPart e (0 : Values d) j m = 0
  simpa only [principalPart_apply, gaugeCoeff] using
    gaugeCoeff_zero e j (-(m : ℤ))

/-- The zero exponent for the trivial scalar representation. -/
def scalarZeroExponent : Exponent (1 : Rep 1) where
  value _ := 0
  t_eq := by
    ext i j
    simp

/-- The exponent minus one for the same trivial scalar representation. -/
def scalarMinusOneExponent : Exponent (1 : Rep 1) where
  value _ := -1
  t_eq := by
    ext i j
    simp [Complex.exp_neg, Complex.exp_two_pi_mul_I]

/-- A scalar constant is an actual weak form of weight zero for the trivial representation. -/
theorem nativeWeak_scalar_const (c : ℂ) :
    NativeWeak 0 (1 : Rep 1) (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ mdifferentiable_const, ?_, ?_⟩
  · intro γ τ
    simp
  · intro j a b C _hC
    exact ⟨‖c‖, 0, fun τ _ha _hb _hτ ↦ by simp⟩

/-- The inclusive convention retains the constant coefficient at exponent zero. -/
theorem principalPart_scalar_const_zero (c : ℂ) :
    principalPart scalarZeroExponent (fun _ _ ↦ c) = fun _ ↦ Finsupp.single 0 c := by
  funext j
  apply Finsupp.ext
  intro m
  simp only [principalPart_apply, gaugeCoeff]
  rw [show gaugeFunction scalarZeroExponent (fun _ _ ↦ c) j = fun _ ↦ c by
    funext τ
    simp [gaugeFunction, scalarZeroExponent]]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
  simp [HahnSeries.coeff_single, Finsupp.single_apply]

/-- The same actual constant function has no principal part in the exponent minus-one gauge. -/
theorem principalPart_scalar_const_minus_one (c : ℂ) :
    principalPart scalarMinusOneExponent (fun _ _ ↦ c) = 0 := by
  have hg : ∀ j : Fin 1, gaugeFunction scalarMinusOneExponent (fun _ _ ↦ c) j =
      c • fun τ : ℍ ↦ Function.Periodic.qParam 1 τ := by
    intro j
    funext τ
    simp [gaugeFunction, scalarMinusOneExponent, Function.Periodic.qParam, mul_comm]
  funext j
  apply Finsupp.ext
  intro m
  simp only [principalPart_apply, gaugeCoeff, hg]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_smul
    (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1).meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt
      (TauCeti.UpperHalfPlane.analyticAt_cuspFunction_qParam 1),
    TauCeti.UpperHalfPlane.qExpansion_qParam one_pos]
  simp [show -(m : ℤ) ≠ 1 by omega]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
