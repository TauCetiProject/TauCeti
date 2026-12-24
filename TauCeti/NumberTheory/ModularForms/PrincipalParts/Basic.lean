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
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.PrincipalPart
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# Exponents and principal parts of vector-valued modular forms

An exponent diagonalizes the translation matrix of the representation. Its exponential
gauge makes each row periodic, so the coefficients of nonpositive degree give an inclusive
principal part. The file gives the coefficient and finite-cutoff APIs, the linear
principal-part map, and the gauged-holomorphic submodule. The weak submodule itself is
constructed in `NativeWeak`.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.2, equation (12), and §3.2, equation (23). The latter retains
  the constant coefficient as well as the negative coefficients.
* P. Bantay and T. Gannon, *Vector-valued modular functions for the modular group and the
  hypergeometric equation*, arXiv:0705.2467, §2, equations (2.2)–(2.4).
  Their exponent gauge at weight zero is the same, with a strictly negative principal part.
-/

noncomputable section

public section

open UpperHalfPlane Matrix
open scoped BigOperators MatrixGroups Manifold ModularForm

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- A choice of complex exponents diagonalizing the translation matrix of `ρ`. -/
@[ext]
structure Exponent {d : ℕ} (ρ : Rep d) where
  /-- The chosen exponent for each component. -/
  value : Fin d → ℂ
  /-- The prescribed diagonal matrix is the action of the modular translation. -/
  t_eq : ((ρ ModularGroup.T : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) =
    Matrix.diagonal (fun j => Complex.exp (2 * Real.pi * Complex.I * value j))

/-- Componentwise finite principal parts, including the coefficient of degree zero. -/
abbrev PrincipalParts (d : ℕ) := Fin d → (ℕ →₀ ℂ)

/-- The component of `F` after removing the exponential prescribed by `e`. -/
def gaugeFunction {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) : ℍ → ℂ :=
  TauCeti.UpperHalfPlane.exponentGauge 1 (e.value j) (fun τ ↦ F τ j)

/-- The row gauge uses the existing exponent gauge at width one. -/
theorem gaugeFunction_def {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (F : Values d) (j : Fin d) :
    gaugeFunction e F j =
      TauCeti.UpperHalfPlane.exponentGauge 1 (e.value j) (fun τ ↦ F τ j) := by
  rw [gaugeFunction]

/-- Evaluate the width-one gauge as an exponential times the original row. -/
theorem gaugeFunction_apply {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (τ : ℍ) :
    gaugeFunction e F j τ =
      Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)) * F τ j := by
  rw [gaugeFunction, TauCeti.UpperHalfPlane.exponentGauge_apply]
  push_cast
  rw [div_one]
  congr 2
  ring

/-- The Laurent coefficient of the gauged component at an integral degree. -/
def gaugeCoeff {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (n : ℤ) : ℂ :=
  (TauCeti.UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j)).coeff n

/-- A gauged row coefficient is the corresponding coefficient of its Laurent expansion. -/
theorem gaugeCoeff_def {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (n : ℤ) :
    gaugeCoeff e F j n =
      (TauCeti.UpperHalfPlane.laurentQExpansion 1 (gaugeFunction e F j)).coeff n := by
  rw [gaugeCoeff]

/-- Principal parts whose Laurent exponents lie between `-N` and `0` in every row. -/
abbrev PrincipalPartsAtCutoff (d N : ℕ) :=
  Fin d → Finsupp.supported ℂ ℂ {r : ℕ | r < N + 1}

/-- Restrict an arbitrary principal part to the coefficients of degrees `0` through `N`. -/
def principalPartCoordinates (d N : ℕ) : PrincipalParts d →ₗ[ℂ] (Fin d → Fin (N + 1) → ℂ) where
  toFun P j r := P j r.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The truncated coordinate is the coefficient at the designated degree. -/
@[simp]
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
@[simp]
theorem principalPartCutoffEquiv_apply {d N : ℕ} (P : PrincipalPartsAtCutoff d N)
    (j : Fin d) (r : Fin (N + 1)) :
    principalPartCutoffEquiv d N P j r = (P j : ℕ →₀ ℂ) r.val := by
  unfold principalPartCutoffEquiv
  rfl

/-- At each retained degree, the reconstructed principal part recovers the given coordinate. -/
@[simp]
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
@[simp]
theorem principalPart_apply {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F : Values d) (j : Fin d) (r : ℕ) :
    principalPart e F j r = gaugeCoeff e F j (-(r : ℤ)) := by
  simp [principalPart, TauCeti.UpperHalfPlane.principalPart_apply, gaugeCoeff]

/-- A linear map agreeing pointwise with extraction of the exact principal part. -/
def ExactPrincipalMap {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (W : Submodule ℂ (Values d)) (P : W →ₗ[ℂ] PrincipalParts d) : Prop :=
  ∀ F, P F = principalPart e F.val

/-- Specify an exact principal-part map by its action on submodule elements. -/
theorem exactPrincipalMap_iff {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (W : Submodule ℂ (Values d)) (P : W →ₗ[ℂ] PrincipalParts d) :
    ExactPrincipalMap e W P ↔ ∀ F, P F = principalPart e F.val := Iff.rfl

/-- Evaluate an exact linear principal-part map on its actual input function. -/
theorem ExactPrincipalMap.apply {d : ℕ} {ρ : Rep d} {e : Exponent ρ}
    {W : Submodule ℂ (Values d)} {P : W →ₗ[ℂ] PrincipalParts d}
    (hP : ExactPrincipalMap e W P) (F : W) : P F = principalPart e F.val := hP F

/-- Gauging the zero function gives the zero row. -/
@[simp]
theorem gaugeFunction_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (j : Fin d) :
    gaugeFunction e (0 : Values d) j = 0 := by
  rw [gaugeFunction]
  exact TauCeti.UpperHalfPlane.exponentGauge_zero 1 (e.value j)

/-- Gauging a sum gives the sum of the gauged rows. -/
theorem gaugeFunction_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (F G : Values d) (j : Fin d) :
    gaugeFunction e (F + G) j = gaugeFunction e F j + gaugeFunction e G j := by
  simp only [gaugeFunction]
  exact TauCeti.UpperHalfPlane.exponentGauge_add 1 (e.value j)
    (fun τ ↦ F τ j) (fun τ ↦ G τ j)

/-- Gauging a scalar multiple commutes with the scalar. -/
theorem gaugeFunction_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) (F : Values d) (j : Fin d) :
    gaugeFunction e (c • F) j = c • gaugeFunction e F j := by
  simp only [gaugeFunction]
  exact TauCeti.UpperHalfPlane.exponentGauge_smul 1 (e.value j) c (fun τ ↦ F τ j)

private theorem gaugeFunction_mdifferentiable {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gaugeFunction e F j) := by
  rw [show gaugeFunction e F j = fun τ : ℍ ↦
    Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ)) * F τ j from
    funext (gaugeFunction_apply e F j)]
  apply MDifferentiable.mul ?_ (hF.mdifferentiable j)
  apply Complex.differentiable_exp.mdifferentiable.comp
  exact mdifferentiable_const.mul mdifferentiable_const |>.mul mdifferentiable_const |>.mul
    mdifferentiable_coe

private theorem gaugeFunction_periodic {d : ℕ} {k : ℤ} {ρ : Rep d}
    (e : Exponent ρ) {F : Values d} (hF : NativeWeak k ρ F) (j : Fin d) :
    Function.Periodic (gaugeFunction e F j ∘ ofComplex) 1 := by
  rw [gaugeFunction]
  apply (TauCeti.UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff one_ne_zero).mpr
  intro τ
  have hT := congrFun (hF.smul_eq ModularGroup.T τ) j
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
    have hp : Function.Periodic (f ∘ ofComplex) (((-(n : ℝ)) : ℝ) : ℂ) := by
      simpa using hper.int_mul (-n)
    exact TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mp hp τ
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
  obtain ⟨A, B, hbound⟩ := hF.exists_strip_exp_bound j 0 1 1 one_pos
  let A' : ℝ := |A| * Real.exp (2 * Real.pi * |(e.value j).im|)
  let B' : ℝ := |B| + 2 * Real.pi * |(e.value j).re|
  refine ⟨A', B', fun τ hre0 hre1 him ↦ ?_⟩
  have him0 : 0 ≤ τ.im := le_trans zero_le_one him
  have hexp := gaugeFunction_exp_factor_bound e j τ hre0 hre1
  calc
    ‖gaugeFunction e F j τ‖ =
        ‖Complex.exp (-2 * Real.pi * Complex.I * e.value j * (τ : ℂ))‖ * ‖F τ j‖ := by
      rw [gaugeFunction_apply, norm_mul]
    _ ≤ Real.exp (2 * Real.pi * |(e.value j).im| +
          (2 * Real.pi * |(e.value j).re|) * τ.im) *
        (A * Real.exp (B * τ.im)) := by
      gcongr
      exact hbound τ hre0 hre1 him
    _ ≤ Real.exp (2 * Real.pi * |(e.value j).im| +
          (2 * Real.pi * |(e.value j).re|) * τ.im) *
        (|A| * Real.exp (|B| * τ.im)) := by
      exact mul_le_mul_of_nonneg_left
        (exp_mul_le_abs_mul_exp him0 (le_abs_self B)) (Real.exp_pos _).le
    _ = A' * Real.exp (B' * τ.im) := by
      have harg : B' * τ.im = |B| * τ.im +
          (2 * Real.pi * |(e.value j).re|) * τ.im := by
        simp only [B']
        ring
      rw [harg, Real.exp_add]
      simp only [A']
      rw [Real.exp_add]
      ring

/-- A native weak form has a meromorphic gauged row at the cusp. -/
theorem NativeWeak.meromorphicAt_gauge {d : ℕ} {k : ℤ} {ρ : Rep d} {F : Values d}
    (hF : NativeWeak k ρ F) (e : Exponent ρ) (j : Fin d) :
    MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0 := by
  obtain ⟨A, B, hbound⟩ := gaugeFunction_strip_bound e hF j
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp one_pos
    (gaugeFunction_periodic e hF j) (.of_forall fun τ ↦ gaugeFunction_mdifferentiable e hF j τ)
    (isBigO_exp_of_periodic_strip _ (gaugeFunction_periodic e hF j) hbound)

/-- Every coefficient of a gauged zero row vanishes. -/
@[simp]
theorem gaugeCoeff_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (j : Fin d) (n : ℤ) : gaugeCoeff e (0 : Values d) j n = 0 := by
  unfold gaugeCoeff
  rw [gaugeFunction_zero]
  simp

/-- Gauged Laurent coefficients are additive on meromorphic rows. -/
theorem gaugeCoeff_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    {F G : Values d} (j : Fin d)
    (hF : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0)
    (hG : MeromorphicAt (cuspFunction 1 (gaugeFunction e G j)) 0) (n : ℤ) :
    gaugeCoeff e (F + G) j n = gaugeCoeff e F j n + gaugeCoeff e G j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_add, TauCeti.UpperHalfPlane.laurentQExpansion_add
    hF hG]
  rfl

/-- Gauged Laurent coefficients commute with scalars on meromorphic rows. -/
theorem gaugeCoeff_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ)
    (c : ℂ) {F : Values d} (j : Fin d)
    (hF : MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) (n : ℤ) :
    gaugeCoeff e (c • F) j n = c • gaugeCoeff e F j n := by
  unfold gaugeCoeff
  rw [gaugeFunction_smul, TauCeti.UpperHalfPlane.laurentQExpansion_smul
    hF]
  rfl

/-- Inclusive principal parts add when both gauged inputs are meromorphic in every row. -/
theorem principalPart_add {d : ℕ} {ρ : Rep d} (e : Exponent ρ) {F G : Values d}
    (hF : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0)
    (hG : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e G j)) 0) :
    principalPart e (F + G) = principalPart e F + principalPart e G := by
  funext j
  apply Finsupp.ext
  intro r
  simpa only [Pi.add_apply, add_apply, principalPart_apply] using
    gaugeCoeff_add e j (hF j) (hG j) (-(r : ℤ))

/-- Inclusive principal parts commute with scalars on functions with meromorphic gauged rows. -/
theorem principalPart_smul {d : ℕ} {ρ : Rep d} (e : Exponent ρ) (c : ℂ) {F : Values d}
    (hF : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeFunction e F j)) 0) :
    principalPart e (c • F) = c • principalPart e F := by
  funext j
  apply Finsupp.ext
  intro r
  simpa only [Pi.smul_apply, smul_apply, principalPart_apply] using
    gaugeCoeff_smul e c j (hF j) (-(r : ℤ))

/-- Extraction is complex-linear on a space whose gauged rows are meromorphic at the cusp. -/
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
  simp only [Q, LinearMap.pi_apply, LinearMap.comp_apply,
    TauCeti.UpperHalfPlane.principalMap_apply, principalPart_apply, gaugeCoeff_def]
  -- Restricting a map to its range gives the same function after coercion.
  rfl

/-- A native weak form whose gauged Laurent coefficients vanish in negative degrees. -/
def HolomorphicWeak {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) (Y : Values d) : Prop :=
  NativeWeak k ρ Y ∧ ∀ j n, n < 0 → gaugeCoeff e Y j n = 0

/-- A weak form is gauged-holomorphic when every negative gauged coefficient vanishes. -/
theorem holomorphicWeak_iff {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ} {F : Values d} :
    HolomorphicWeak k ρ e F ↔ NativeWeak k ρ F ∧ ∀ j n, n < 0 → gaugeCoeff e F j n = 0 :=
  Iff.rfl

/-- A gauged-holomorphic weak form satisfies the native weak conditions. -/
theorem HolomorphicWeak.nativeWeak {d : ℕ} {k : ℤ} {ρ : Rep d}
    {e : Exponent ρ} {F : Values d} (hF : HolomorphicWeak k ρ e F) : NativeWeak k ρ F :=
  (holomorphicWeak_iff.mp hF).1

/-- Every negative gauged coefficient of a gauged-holomorphic weak form vanishes. -/
theorem HolomorphicWeak.gaugeCoeff_eq_zero {d : ℕ} {k : ℤ} {ρ : Rep d}
    {e : Exponent ρ} {F : Values d} (hF : HolomorphicWeak k ρ e F) (j : Fin d)
    {n : ℤ} (hn : n < 0) : gaugeCoeff e F j n = 0 :=
  (holomorphicWeak_iff.mp hF).2 j n hn

/-- A submodule whose elements are exactly the gauged-holomorphic weak forms. -/
def ExactHolomorphicCarrier {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ)
    (H : Submodule ℂ (Values d)) : Prop := ∀ Y, Y ∈ H ↔ HolomorphicWeak k ρ e Y

/-- Specify the gauged-holomorphic carrier by membership of actual functions. -/
theorem exactHolomorphicCarrier_iff {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    {H : Submodule ℂ (Values d)} :
    ExactHolomorphicCarrier k ρ e H ↔ ∀ F, F ∈ H ↔ HolomorphicWeak k ρ e F := Iff.rfl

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
  refine ⟨nativeWeak_add hF.nativeWeak hG.nativeWeak, ?_⟩
  intro j n hn
  rw [gaugeCoeff_add e j (hF.nativeWeak.meromorphicAt_gauge e j)
    (hG.nativeWeak.meromorphicAt_gauge e j) n,
    hF.gaugeCoeff_eq_zero j hn, hG.gaugeCoeff_eq_zero j hn, add_zero]

private theorem holomorphicWeak_smul {d : ℕ} {k : ℤ} {ρ : Rep d} {e : Exponent ρ}
    (c : ℂ) {F : Values d} (hF : HolomorphicWeak k ρ e F) :
    HolomorphicWeak k ρ e (c • F) := by
  refine ⟨nativeWeak_smul c hF.nativeWeak, ?_⟩
  intro j n hn
  rw [gaugeCoeff_smul e c j (hF.nativeWeak.meromorphicAt_gauge e j) n,
    hF.gaugeCoeff_eq_zero j hn, smul_zero]

/-- The gauged-holomorphic weak forms for an exponent form a complex submodule. -/
theorem holomorphicSpace_exists {d : ℕ} (k : ℤ) (ρ : Rep d) (e : Exponent ρ) :
    ∃ H : Submodule ℂ (Values d), ExactHolomorphicCarrier k ρ e H := by
  let H : Submodule ℂ (Values d) := {
    carrier := {F | HolomorphicWeak k ρ e F}
    zero_mem' := holomorphicWeak_zero k ρ e
    add_mem' := holomorphicWeak_add
    smul_mem' := holomorphicWeak_smul
  }
  exact ⟨H, fun F ↦ Iff.rfl⟩


/-- The zero function has zero inclusive principal part in every exponential gauge. -/
@[simp]
theorem principalPart_zero {d : ℕ} {ρ : Rep d} (e : Exponent ρ) :
    principalPart e (0 : Values d) = 0 := by
  funext j
  apply Finsupp.ext
  intro m
  rw [principalPart_apply, Pi.zero_apply, zero_apply, gaugeCoeff_zero]

/-- The zero exponent for the trivial scalar representation. -/
def scalarZeroExponent : Exponent (1 : Rep 1) where
  value _ := 0
  t_eq := by
    ext i j
    simp

/-- The trivial scalar representation has zero exponent in its unique row. -/
@[simp]
theorem scalarZeroExponent_value (j : Fin 1) : scalarZeroExponent.value j = 0 := by
  rw [scalarZeroExponent]

/-- Scalar constants are weak forms of weight zero for the trivial representation. -/
theorem nativeWeak_scalar_const (c : ℂ) :
    NativeWeak 0 (1 : Rep 1) (fun _ _ ↦ c) := by
  refine ⟨fun _ ↦ mdifferentiable_const, ?_, ?_⟩
  · intro γ τ
    simp
  · intro j a b C _hC
    exact ⟨‖c‖, 0, fun τ _ha _hb _hτ ↦ by simp⟩

/-- The inclusive convention retains the constant coefficient at exponent zero. -/
theorem principalPart_scalarZeroExponent_const (c : ℂ) :
    principalPart scalarZeroExponent (fun _ _ ↦ c) =
      fun _ ↦ Finsupp.single 0 c := by
  funext j
  apply Finsupp.ext
  intro m
  simp only [principalPart_apply, gaugeCoeff]
  rw [show gaugeFunction scalarZeroExponent (fun _ _ ↦ c) j = fun _ ↦ c by
    funext τ
    simp [gaugeFunction_apply]]
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_const]
  simp [HahnSeries.coeff_single, Finsupp.single_apply]

end TauCeti.PrincipalPartsOfVectorValuedModularForms
