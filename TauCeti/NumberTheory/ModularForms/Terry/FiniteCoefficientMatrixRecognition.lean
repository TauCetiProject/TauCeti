/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.FiniteCoefficientMatrixRecognition.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.WeakForm.SturmBound

/-!
# Finite coefficient recognition of vector-valued modular functions

This file implements the finite matrix-recognition extension of
`TauCetiRoadmap/VectorValuedModularFunctions/README.md`, accepted in Roadmap PR #4974.  The
accepted-files packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.

The algebraic layer below records a finite family of coefficient vectors as a linear map out of
a finitely supported coordinate space.  It constructs the canonical map on their span directly
from the inclusion between the two relation kernels, proves the ambient extension and uniqueness
criteria, and recovers an invertible map from equality of relation kernels.  The subsequent
analytic layer connects these constructions to the native Laurent expansion and Sturm bound.
-/

open Function

namespace TauCeti.FiniteCoefficientMatrixRecognition

public noncomputable section
section ScalarSturm
open _root_.UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups _root_.ModularForm

/-- The native finite Laurent-coefficient condition for a rectangular candidate matrix. Its
strict-period-`N` window is shifted by exactly `mN` after multiplication by `Δᵐ`. -/
def FiniteLaurentAgreement {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (N m : ℕ) (k : ℤ) (F : _root_.UpperHalfPlane → V)
    (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W) : Prop :=
  ∀ (φ : Module.Dual ℂ W) (r : ℤ),
    -((m * N : ℕ) : ℤ) ≤ r →
    r ≤ ((((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12 : ℕ) : ℤ) -
      ((m * N : ℕ) : ℤ) →
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      fun τ ↦ φ (P (F τ) - G τ)).coeff r = 0
/-- The exact finite interval of Laurent exponents used by recognition at level `N`, clearing
power `m`, and weight `k`. -/
def RecognitionWindow (N m : ℕ) (k : ℤ) :=
  {r : ℤ // -((m * N : ℕ) : ℤ) ≤ r ∧
    r ≤ ((((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12 : ℕ) : ℤ) -
      ((m * N : ℕ) : ℤ)}
/-- The integer exponent represented by an element of the finite recognition window. -/
def recognitionExponent {N m : ℕ} {k : ℤ} (r : RecognitionWindow N m k) : ℤ := r.val
/-- Transport shifted diagonal-cusp coefficients to the common kernel-width exponent `ℓ`. Only
`ℓ ≡ uⱼ (mod t)` is supported in coordinate `j`, with integer lift `n = (ℓ-uⱼ)/t`. -/
def shiftedCoefficientVector {d : ℕ} (t : ℕ) (u : Fin d → ℤ)
    (b : Fin d → ℤ → ℂ) (ell : ℤ) : Fin d → ℂ :=
  fun j ↦ if (t : ℤ) ∣ ell - u j then b j ((ell - u j) / (t : ℤ)) else 0
@[simp] theorem shiftedCoefficientVector_apply_of_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : (t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = b j ((ell - u j) / (t : ℤ)) := by
  simp [shiftedCoefficientVector, hdiv]

@[simp] theorem shiftedCoefficientVector_apply_of_not_dvd {d : ℕ} (t : ℕ)
    (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (ell : ℤ) (j : Fin d)
    (hdiv : ¬(t : ℤ) ∣ ell - u j) :
    shiftedCoefficientVector t u b ell j = 0 := by
  simp [shiftedCoefficientVector, hdiv]
/-- The supported common-width exponent `ℓ=t n+uⱼ` recovers the original shifted coefficient
with no truncation of negative `n`. -/
theorem shiftedCoefficientVector_apply_integerLift {d : ℕ} {t : ℕ}
    (ht : t ≠ 0) (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) (n : ℤ) (j : Fin d) :
    shiftedCoefficientVector t u b ((t : ℤ) * n + u j) j = b j n := by
  simp [shiftedCoefficientVector, ht]
/-- Diagonal cusp data expressed at a common principal-congruence width.  The proof field
records the required factorization `N = t w`; `residue` is the integral common-width residue
`uⱼ = t rⱼ`, rather than an incorrectly integralized fractional exponent `rⱼ`. -/
structure DiagonalCuspLift (N d : ℕ) where
  /-- The cusp width before transport to the common principal-congruence width. -/
  width : ℕ
  width_pos : 0 < width
  /-- The factor by which cusp exponents are transported to the common width. -/
  factor : ℕ
  factor_pos : 0 < factor
  commonWidth : N = factor * width
  /-- The integral residue of each component after transport to the common width `N`. -/
  residue : Fin d → ℤ
/-- Actual diagonal translation data.  It records the original fractional character and its
integral common-width residue, rather than assuming a transported Laurent coefficient family. -/
structure DiagonalPeriodicGauge {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N : ℕ} (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (S : DiagonalCuspLift N d)
    (F : _root_.UpperHalfPlane → V) where
  /-- The fractional translation exponent in each diagonal coordinate. -/
  shift : Fin d → ℝ
  residue_spec : ∀ j, (S.factor : ℝ) * shift j = S.residue j
  translate : ∀ j τ, C (F ((S.width : ℝ) +ᵥ τ)) j =
    Complex.exp (2 * Real.pi * Complex.I * shift j) * C (F τ) j
  gauge_meromorphic : ∀ j, MeromorphicAt
    (_root_.UpperHalfPlane.cuspFunction S.width
      (_root_.TauCeti.UpperHalfPlane.exponentGauge S.width (shift j) (fun τ ↦ C (F τ) j))) 0

/-- The character gauge is genuinely periodic at the original cusp width. -/
theorem DiagonalPeriodicGauge.gauge_periodic
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N : ℕ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) (j : Fin d) :
    Periodic (_root_.TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j) (fun τ ↦ C (F τ) j) ∘
      _root_.UpperHalfPlane.ofComplex) (S.width : ℝ) := by
  exact (_root_.TauCeti.UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff
    (by exact_mod_cast S.width_pos.ne')).mpr (D.translate j)

/-- Period enlargement turns the actual diagonal gauge into the exact residue-class Laurent
series at common width `N`. -/
theorem DiagonalPeriodicGauge.laurentQExpansion_coordinate
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N : ℕ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) (j : Fin d) :
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion N (fun τ ↦ C (F τ) j) =
      HahnSeries.single (S.residue j) 1 *
        LaurentSeries.expand ℂ (S.factor.toPNat S.factor_pos)
          (_root_.TauCeti.UpperHalfPlane.laurentQExpansion S.width
            (_root_.TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j)
              (fun τ ↦ C (F τ) j))) := by
  let t : ℕ+ := S.factor.toPNat S.factor_pos
  have ht : (t : ℕ) = S.factor := rfl
  have hNreal : (N : ℝ) = (S.factor : ℝ) * (S.width : ℝ) := by
    exact_mod_cast S.commonWidth
  rw [hNreal]
  simpa only [_root_.TauCeti.UpperHalfPlane.exponentGauge_zero_exponent, ht] using
    _root_.TauCeti.UpperHalfPlane.laurentQExpansion_pnat_mul_exponentGauge
      (h := (S.width : ℝ)) (r := (D.shift j : ℂ)) (s := 0) (t := t)
      (d := S.residue j) (by exact_mod_cast S.width_pos)
      (D.gauge_periodic j) (D.gauge_meromorphic j)
      (by simpa [t, Nat.toPNat] using congrArg Complex.ofReal (D.residue_spec j))

/-- Read shifted coordinate data back in an independently chosen cusp basis. -/
def shiftedCoefficientFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d N m : ℕ} {k : ℤ} (C : V ≃ₗ[ℂ] (Fin d → ℂ))
    (t : ℕ) (u : Fin d → ℤ) (b : Fin d → ℤ → ℂ) :
    RecognitionWindow N m k → V :=
  fun r ↦ C.symm (shiftedCoefficientVector t u b (recognitionExponent r))

/-- Realizing vector coefficient families is exactly the complete shifted-data transport test.
Different source and target dimensions, cusp bases, residues, and shifts are allowed; the linear
map may mix all supported source coordinates at a fixed common exponent. -/
theorem realizes_shiftedCoefficientFamily_iff
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d e N m : ℕ} {k : ℤ}
    (CF : V ≃ₗ[ℂ] (Fin d → ℂ)) (CG : W ≃ₗ[ℂ] (Fin e → ℂ))
    (tF tG : ℕ) (uF : Fin d → ℤ) (uG : Fin e → ℤ)
    (bF : Fin d → ℤ → ℂ) (bG : Fin e → ℤ → ℂ) (P : V →ₗ[ℂ] W) :
    Realizes (shiftedCoefficientFamily (N := N) (m := m) (k := k) CF tF uF bF)
      (shiftedCoefficientFamily (N := N) (m := m) (k := k) CG tG uG bG) P ↔
      ∀ r : RecognitionWindow N m k,
        CG (P (CF.symm (shiftedCoefficientVector tF uF bF (recognitionExponent r)))) =
          shiftedCoefficientVector tG uG bG (recognitionExponent r) := by
  constructor
  · intro h r
    simpa [shiftedCoefficientFamily] using congrArg CG (h r)
  · intro h r
    apply CG.injective
    simpa [shiftedCoefficientFamily] using h r

/-- A vector family is the native Laurent coefficient family of `F` on the recognition window
when every dual functional reads the corresponding scalar Laurent coefficient. -/
def IsLaurentCoefficientFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N m : ℕ) (k : ℤ) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V) : Prop :=
  ∀ (φ : Module.Dual ℂ V) (r : RecognitionWindow N m k),
    φ (a r) = (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
      fun τ ↦ φ (F τ)).coeff (recognitionExponent r)

/-- Coordinate Laurent coefficients in a finite basis determine the native vector coefficient
family read by every dual functional. -/
theorem isLaurentCoefficientFamily_of_coordinates {V : Type*}
    [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    (C : V ≃ₗ[ℂ] (Fin d → ℂ)) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V)
    (hmer : ∀ j, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      fun τ ↦ C (F τ) j) 0)
    (hcoord : ∀ j r, C (a r) j =
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ C (F τ) j).coeff (recognitionExponent r)) :
    IsLaurentCoefficientFamily N m k F a := by
  classical
  intro φ r
  let e : Fin d → V := fun j ↦ C.symm (Pi.single j 1)
  have decomp (x : V) : x = ∑ j, (C x j) • e j := by
    apply C.injective
    ext i
    simp [e, Pi.single_apply]
  let c : Fin d → ℂ := fun j ↦ φ (e j)
  let f : Fin d → _root_.UpperHalfPlane → ℂ := fun j τ ↦ c j * C (F τ) j
  have hfun : (fun τ ↦ φ (F τ)) = ∑ j, f j := by
    funext τ
    rw [decomp (F τ), map_sum]
    simp [f, c, smul_eq_mul, mul_comm]
  have hfmer (j : Fin d) :
      MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (f j)) 0 := by
    change MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      ((fun _ ↦ c j) * fun τ ↦ C (F τ) j)) 0
    exact
      _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul
        (_root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (c j)) (hmer j)
  have hsumMer (s : Finset (Fin d)) :
      MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (∑ j ∈ s, f j)) 0 := by
    induction s using Finset.induction_on with
    | empty =>
        change MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N (fun _ ↦ 0)) 0
        exact _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const 0
    | @insert j s hj ih =>
        simpa [Finset.sum_insert hj] using
          _root_.TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add (hfmer j) ih
  have hsum (s : Finset (Fin d)) :
      _root_.TauCeti.UpperHalfPlane.laurentQExpansion N (∑ j ∈ s, f j) =
        ∑ j ∈ s, c j • (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
          fun τ ↦ C (F τ) j) := by
    induction s using Finset.induction_on with
    | empty => simp [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        rw [_root_.TauCeti.UpperHalfPlane.laurentQExpansion_add
          (hfmer j) (hsumMer s)]
        rw [show f j = c j • (fun τ ↦ C (F τ) j) by
          funext τ; simp [f, smul_eq_mul],
          _root_.TauCeti.UpperHalfPlane.laurentQExpansion_smul (hmer j), ih]
  rw [decomp (a r), map_sum, hfun, hsum Finset.univ, HahnSeries.coeff_sum]
  simp only [map_smul, HahnSeries.coeff_smul, hcoord, c, smul_eq_mul, mul_comm]

/-- The coefficient family extracted from the actual periodic gauges. -/
def DiagonalPeriodicGauge.coefficientFamily
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F) :
    RecognitionWindow N m k → V :=
  shiftedCoefficientFamily C S.factor S.residue fun j n ↦
    (_root_.TauCeti.UpperHalfPlane.laurentQExpansion S.width
      (_root_.TauCeti.UpperHalfPlane.exponentGauge S.width (D.shift j) (fun τ ↦ C (F τ) j))).coeff n

/-- Actual periodic gauges and native width change derive the complete Laurent coefficient
family; no coefficient-transport equality is assumed. -/
theorem DiagonalPeriodicGauge.isLaurentCoefficientFamily
    {V : Type*} [AddCommGroup V] [Module ℂ V] {d N m : ℕ} {k : ℤ}
    {C : V ≃ₗ[ℂ] (Fin d → ℂ)} {S : DiagonalCuspLift N d}
    {F : _root_.UpperHalfPlane → V} (D : DiagonalPeriodicGauge C S F)
    (hmer : ∀ j, MeromorphicAt (_root_.UpperHalfPlane.cuspFunction N
      fun τ ↦ C (F τ) j) 0) :
    IsLaurentCoefficientFamily N m k F (D.coefficientFamily (m := m) (k := k)) := by
  apply isLaurentCoefficientFamily_of_coordinates C F _ hmer
  intro j r
  rw [D.laurentQExpansion_coordinate j, LaurentSeries.coeff_single_mul_expand]
  have hfactor : ((S.factor.toPNat S.factor_pos : ℕ+) : ℤ) = (S.factor : ℤ) := rfl
  simp only [DiagonalPeriodicGauge.coefficientFamily, shiftedCoefficientFamily,
    LinearEquiv.apply_symm_apply, shiftedCoefficientVector, hfactor]

/-- Under the same pole and clearing bounds used for recognition, the finite native coefficient
vectors span exactly the values of the vector-valued modular function. -/
theorem coefficientSpace_eq_valueSpace_of_laurent_window {V : Type*}
    [AddCommGroup V] [Module ℂ V] {N m : ℕ} [NeZero N] {k : ℤ}
    {Γρ : Subgroup SL(2, ℤ)}
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (F : _root_.UpperHalfPlane → V)
    (a : RecognitionWindow N m k → V)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hFhol : ComponentwiseMDiff F)
    (hFgrowth : ComponentwiseExpGrowth k F)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hcoeff : IsLaurentCoefficientFamily N m k F a)
    (hbdd : ∀ (φ : Module.Dual ℂ V) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (F τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    LinearMap.range (Finsupp.linearCombination ℂ a) = valueSpace F := by
  apply coefficientSpace_eq_valueSpace_of_dual_separation
  · intro φ hφzero r
    rw [hcoeff φ r]
    have hzero : (fun τ ↦ φ (F τ)) = 0 := by
      funext τ
      exact hφzero τ
    rw [hzero, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    simp
  · intro φ hφcoeff
    have hweak := component_isWeakForm_of_congruenceKernel ρ F
      hF hFhol hFgrowth hΓρ hρker φ
    have hzero := hweak.eq_zero_of_sturm_bound m (hbdd φ) (fun r hrlo hrhi ↦ by
      let i : RecognitionWindow N m k := ⟨r, by simpa [Nat.cast_mul, neg_mul] using hrlo,
        by simpa [Nat.cast_mul] using hrhi⟩
      change (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        fun τ ↦ φ (F τ)).coeff (recognitionExponent i) = 0
      rw [← hcoeff φ i]
      exact hφcoeff i)
    exact fun τ ↦ congrFun hzero τ

/-- **Finite coefficient matrix recognition.**  For an arbitrary rectangular linear map `P`,
the actual equality `P F = G` is equivalent to equality of the finite native Laurent window.
The weak-form law for every scalar difference is derived from the two original automorphy laws
on their common congruence kernel; no intertwining identity for `P` is assumed. -/
theorem matrix_eq_iff_finite_laurent_agreement {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (σ : Γσ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓσ hγ⟩ = 1)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔ FiniteLaurentAgreement N m k F G P := by
  constructor
  · intro heq φ r _ _
    have hzero : (fun τ ↦ φ (P (F τ) - G τ)) = 0 := by
      funext τ
      rw [congrFun heq τ]
      simp
    rw [hzero, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_zero]
    simp
  · intro hagree
    funext τ
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have hweak := difference_component_isWeakForm_of_commonKernel ρ σ F G P
      hF hG hFhol hGhol hFgrowth hGgrowth hΓρ hΓσ hρker hσker φ
    have hzero := hweak.eq_zero_of_sturm_bound m (hbdd φ) (fun r hrlo hrhi ↦
      hagree φ r (by simpa [Nat.cast_mul, neg_mul] using hrlo)
        (by simpa [Nat.cast_mul] using hrhi))
    simpa using congrFun hzero τ

/-- In terms of actual vector Laurent coefficient families, finite matrix recognition says
exactly that `P` realizes the paired finite families.  This is the bridge from the analytic
Sturm theorem to `Finsupp.linearCombination ℂ`, its relation kernel, and the canonical span map. -/
theorem matrix_eq_iff_realizes_laurent_coefficients {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (σ : Γσ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (aF : RecognitionWindow N m k → V) (aG : RecognitionWindow N m k → W)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓσ hγ⟩ = 1)
    (hcoeffF : IsLaurentCoefficientFamily N m k F aF)
    (hcoeffG : IsLaurentCoefficientFamily N m k G aG)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔ Realizes aF aG P := by
  constructor
  · intro heq i
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have hscalar : (fun τ ↦ (φ.comp P) (F τ)) = fun τ ↦ φ (G τ) := by
      funext τ
      exact congrArg φ (congrFun heq τ)
    have hseries := congrArg
      (fun s : LaurentSeries ℂ ↦ s.coeff (recognitionExponent i))
      (congrArg (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N) hscalar)
    calc
      φ (P (aF i) - aG i) = (φ.comp P) (aF i) - φ (aG i) := by simp
      _ = (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
            fun τ ↦ (φ.comp P) (F τ)).coeff (recognitionExponent i) -
          (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
            fun τ ↦ φ (G τ)).coeff (recognitionExponent i) := by rw [hcoeffF, hcoeffG]
      _ = 0 := sub_eq_zero.mpr hseries
  · intro hreal
    apply (matrix_eq_iff_finite_laurent_agreement ρ σ F G P hF hG hFhol hGhol
      hFgrowth hGgrowth hΓρ hΓσ hρker hσker hbdd).mpr
    intro φ r hrlo hrhi
    let i : RecognitionWindow N m k := ⟨r, hrlo, hrhi⟩
    have hFweak := component_isWeakForm_of_congruenceKernel ρ F
      hF hFhol hFgrowth hΓρ hρker (φ.comp P)
    have hGweak := component_isWeakForm_of_congruenceKernel σ G
      hG hGhol hGgrowth hΓσ hσker φ
    rw [dual_comp_sub, _root_.TauCeti.UpperHalfPlane.laurentQExpansion_sub
      hFweak.meromorphicAt_cuspFunction_level hGweak.meromorphicAt_cuspFunction_level]
    change (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        (fun τ ↦ (φ.comp P) (F τ))).coeff (recognitionExponent i) -
      (_root_.TauCeti.UpperHalfPlane.laurentQExpansion N
        (fun τ ↦ φ (G τ))).coeff (recognitionExponent i) = 0
    rw [← hcoeffF (φ.comp P) i, ← hcoeffG φ i]
    change φ (P (aF i)) - φ (aG i) = 0
    exact sub_eq_zero.mpr (congrArg φ (hreal i))

/-- The complete shifted-data form of finite matrix recognition.  Source and target may use
different diagonal cusp bases, dimensions, lift factors, residues, and Laurent shifts.  The
right side permits arbitrary mixing by `P` at each common-kernel exponent; equivariance of `P`
is not an assumption. -/
theorem matrix_eq_iff_shifted_laurent_data {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {d e N m : ℕ} {Γρ Γσ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γρ →* V ≃ₗ[ℂ] V) (σ : Γσ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (CF : V ≃ₗ[ℂ] (Fin d → ℂ)) (CG : W ≃ₗ[ℂ] (Fin e → ℂ))
    (SF : DiagonalCuspLift N d) (SG : DiagonalCuspLift N e)
    (DF : DiagonalPeriodicGauge CF SF F) (DG : DiagonalPeriodicGauge CG SG G)
    (hF : SlashAutomorphicOn Γρ ρ k F) (hG : SlashAutomorphicOn Γσ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓρ : CongruenceSubgroup.Gamma N ≤ Γρ)
    (hΓσ : CongruenceSubgroup.Gamma N ≤ Γσ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓρ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓσ hγ⟩ = 1)
    (hbdd : ∀ (φ : Module.Dual ℂ W) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g)) :
    (fun τ ↦ P (F τ)) = G ↔
      ∀ r : RecognitionWindow N m k,
        CG (P (DF.coefficientFamily r)) = CG (DG.coefficientFamily r) := by
  let _ : NeZero N := ⟨by
    rw [SF.commonWidth]
    exact mul_ne_zero SF.factor_pos.ne' SF.width_pos.ne'⟩
  let coordF (j : Fin d) : Module.Dual ℂ V :=
    { toFun := fun v ↦ CF v j, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let coordG (j : Fin e) : Module.Dual ℂ W :=
    { toFun := fun v ↦ CG v j, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  have hcoeffF := DF.isLaurentCoefficientFamily (m := m) (k := k) fun j ↦
    (component_isWeakForm_of_congruenceKernel ρ F hF hFhol hFgrowth hΓρ hρker
      (coordF j)).meromorphicAt_cuspFunction_level
  have hcoeffG := DG.isLaurentCoefficientFamily (m := m) (k := k) fun j ↦
    (component_isWeakForm_of_congruenceKernel σ G hG hGhol hGgrowth hΓσ hσker
      (coordG j)).meromorphicAt_cuspFunction_level
  rw [matrix_eq_iff_realizes_laurent_coefficients ρ σ F G P _ _ hF hG hFhol hGhol
    hFgrowth hGgrowth hΓρ hΓσ hρker hσker hcoeffF hcoeffG hbdd]
  constructor
  · intro h r; exact congrArg CG (h r)
  · intro h r; exact CG.injective (h r)

/-- An actual function identity forces representation intertwining on the value span generated
by `F`.  This is the precise conclusion in the deficient-span case. -/
theorem intertwines_on_valueSpace_of_matrix_eq {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γ →* V ≃ₗ[ℂ] V) (σ : Γ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) :
    ∀ (γ : Γ) (v : V),
      v ∈ valueSpace F → P (ρ γ v) = σ γ (P v) := by
  intro γ v hv
  rw [valueSpace] at hv
  refine Submodule.span_induction (p := fun x _ ↦ P (ρ γ x) = σ γ (P x))
    ?_ ?_ ?_ ?_ hv
  · rintro x ⟨τ, rfl⟩
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    have hscalar : (fun z ↦ φ (P (F z))) = fun z ↦ φ (G z) := by
      funext z
      exact congrArg φ (congrFun heq z)
    have hslash := congrArg (SlashAction.map k (γ : SL(2, ℤ))) hscalar
    have hcomponent : (fun z ↦ (φ.comp P) (ρ γ (F z))) =
        fun z ↦ φ (σ γ (G z)) :=
      (hF γ.val γ.property (φ.comp P)).symm.trans (hslash.trans (hG γ.val γ.property φ))
    have hvalue := congrFun hcomponent τ
    rw [← congrFun heq τ] at hvalue
    rw [map_sub]
    change (φ.comp P) (ρ γ (F τ)) - φ (σ γ (P (F τ))) = 0
    exact sub_eq_zero.mpr hvalue
  · simp
  · intro x y _ _ hx hy
    simp [map_add, hx, hy]
  · intro c x _ hx
    simp [map_smul, hx]

/-- Eigenvalue alignment is a consequence of the proved function map.  In particular, it is
not an input sparsity restriction on a candidate matrix: any nonzero image of an eigenvector in
the actual value span has the same source and target eigenvalue. -/
theorem eigenvalue_eq_of_matrix_eq {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γ →* V ≃ₗ[ℂ] V) (σ : Γ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) (γ : Γ) (v : V)
    (hv : v ∈ valueSpace F) (lam mu : ℂ)
    (hρv : ρ γ v = lam • v) (hσPv : σ γ (P v) = mu • P v) (hPv : P v ≠ 0) :
    lam = mu := by
  have hinter := intertwines_on_valueSpace_of_matrix_eq ρ σ F G P hF hG heq γ v hv
  have hsmul : lam • P v = mu • P v := by
    calc
      lam • P v = P (lam • v) := (map_smul P lam v).symm
      _ = P (ρ γ v) := congrArg P hρv.symm
      _ = σ γ (P v) := hinter
      _ = mu • P v := hσPv
  have hzero : (lam - mu) • P v = 0 := by
    rw [sub_smul, sub_eq_zero.mpr hsmul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hPv)

/-- Intertwining is a consequence of an actual matrix identity once the values of `F` span the
source.  In particular, it is not an input to finite coefficient recognition. -/
theorem intertwines_of_matrix_eq_of_valueSpace_eq_top {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ : Γ →* V ≃ₗ[ℂ] V) (σ : Γ →* W ≃ₗ[ℂ] W)
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (heq : (fun τ ↦ P (F τ)) = G) (hspan : valueSpace F = ⊤) :
    ∀ γ : Γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P := by
  intro γ
  apply LinearMap.ext
  intro v
  exact intertwines_on_valueSpace_of_matrix_eq ρ σ F G P hF hG heq γ v
    (by simp [hspan])

/-- A nonzero intertwiner between one-dimensional complex representations forces exact equality
of the representations.  This uses only one-dimensional linearity, not a classification or
enumeration of characters. -/
theorem oneDimensional_representation_eq_of_intertwines {A : Type*} [Monoid A]
    (ρ σ : A →* ℂ ≃ₗ[ℂ] ℂ) (P : ℂ →ₗ[ℂ] ℂ) (hP : P ≠ 0)
    (hinter : ∀ γ, P.comp (ρ γ).toLinearMap = (σ γ).toLinearMap.comp P) :
    ρ = σ := by
  have hPone : P 1 ≠ 0 := by
    intro hP1
    apply hP
    apply LinearMap.ext
    intro z
    calc
      P z = P (z • (1 : ℂ)) := by simp
      _ = z • P 1 := map_smul P z 1
      _ = 0 := by rw [hP1, smul_zero]
      _ = (0 : ℂ →ₗ[ℂ] ℂ) z := rfl
  apply MonoidHom.ext
  intro γ
  have hone : ρ γ 1 = σ γ 1 := by
    have h := LinearMap.congr_fun (hinter γ) 1
    have hmul : P 1 * ρ γ 1 = P 1 * σ γ 1 := by
      calc
        P 1 * ρ γ 1 = ρ γ 1 * P 1 := mul_comm _ _
        _ = P (ρ γ 1) := by
          rw [show ρ γ 1 = ρ γ 1 • (1 : ℂ) by simp, map_smul]
          simp [smul_eq_mul]
        _ = σ γ (P 1) := h
        _ = P 1 * σ γ 1 := by
          rw [show P 1 = P 1 • (1 : ℂ) by simp, map_smul]
          simp [smul_eq_mul]
    exact (mul_left_cancel₀ hPone hmul)
  apply LinearEquiv.ext
  intro z
  calc
    ρ γ z = ρ γ (z • (1 : ℂ)) := by simp
    _ = z • ρ γ 1 := map_smul (ρ γ) z 1
    _ = z • σ γ 1 := congrArg (z • ·) hone
    _ = σ γ (z • (1 : ℂ)) := (map_smul (σ γ) z 1).symm
    _ = σ γ z := by simp

/-- A nonzero scalar-valued function has full value span. -/
theorem scalar_valueSpace_eq_top (F : _root_.UpperHalfPlane → ℂ)
    {τ : _root_.UpperHalfPlane} (hτ : F τ ≠ 0) : valueSpace F = ⊤ := by
  rw [valueSpace]
  apply top_unique
  intro z _
  have hFτ : F τ ∈ Submodule.span ℂ (Set.range F) :=
    Submodule.subset_span ⟨τ, rfl⟩
  have hz := Submodule.smul_mem (Submodule.span ℂ (Set.range F)) (z / F τ) hFτ
  simpa [smul_eq_mul, div_mul_cancel₀ z hτ] using hz

/-- In dimension one, finite Laurent coefficient proportionality for a nonzero form recognizes
the exact character, rather than merely a conjugacy class. -/
theorem oneDimensional_representation_eq_of_finite_coefficients
    {N m : ℕ} [NeZero N] {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (ρ σ : Γ →* ℂ ≃ₗ[ℂ] ℂ)
    (F G : _root_.UpperHalfPlane → ℂ) (P : ℂ →ₗ[ℂ] ℂ)
    (aF aG : RecognitionWindow N m k → ℂ)
    (hF : SlashAutomorphicOn Γ ρ k F) (hG : SlashAutomorphicOn Γ σ k G)
    (hFhol : ComponentwiseMDiff F) (hGhol : ComponentwiseMDiff G)
    (hFgrowth : ComponentwiseExpGrowth k F) (hGgrowth : ComponentwiseExpGrowth k G)
    (hΓ : CongruenceSubgroup.Gamma N ≤ Γ)
    (hρker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      ρ ⟨γ, hΓ hγ⟩ = 1)
    (hσker : ∀ (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma N),
      σ ⟨γ, hΓ hγ⟩ = 1)
    (hcoeffF : IsLaurentCoefficientFamily N m k F aF)
    (hcoeffG : IsLaurentCoefficientFamily N m k G aG)
    (hbdd : ∀ (φ : Module.Dual ℂ ℂ) (g : SL(2, ℤ)), IsBoundedAtImInfty
      (((fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m) ∣[k + 12 * (m : ℤ)] g))
    (hreal : Realizes aF aG P) (hP : P ≠ 0)
    {τ : _root_.UpperHalfPlane} (hFτ : F τ ≠ 0) :
    ρ = σ := by
  have heq := (matrix_eq_iff_realizes_laurent_coefficients ρ σ F G P aF aG
    hF hG
    hFhol hGhol hFgrowth hGgrowth hΓ hΓ hρker hσker hcoeffF hcoeffG
    hbdd).mpr hreal
  have hinter := intertwines_of_matrix_eq_of_valueSpace_eq_top ρ σ F G P
    hF hG heq
    (scalar_valueSpace_eq_top F hFτ)
  exact oneDimensional_representation_eq_of_intertwines ρ σ P hP
    hinter

/-- Componentwise cleared Sturm certificates imply the actual rectangular matrix relation.
The conclusion is equality of the original vector-valued functions, obtained by dual separation;
no spanning assumption on their values is used. -/
theorem matrix_eq_of_component_cleared_sturm {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N m : ℕ} [NeZero N] {k : ℤ}
    (F : _root_.UpperHalfPlane → V) (G : _root_.UpperHalfPlane → W) (P : V →ₗ[ℂ] W)
    (hclear : ∀ φ : Module.Dual ℂ W,
      ∃ H : ModularForm (CongruenceSubgroup.Gamma N) (k + 12 * m),
        ⇑H = (fun τ ↦ φ (P (F τ) - G τ)) * _root_.ModularForm.discriminant ^ m ∧
        ∀ i ≤ ((k + 12 * m) * (CongruenceSubgroup.Gamma N).index).toNat / 12,
          (_root_.UpperHalfPlane.qExpansion
            ((CongruenceSubgroup.Gamma N).map
              (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty H).coeff i = 0) :
    (fun τ ↦ P (F τ)) = G := by
  funext τ
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro φ
  obtain ⟨H, hH, hcoeff⟩ := hclear φ
  have hzero : H = 0 := by
    apply ModularForm.eq_of_sturm_bound H 0
    intro i hi
    rw [Subgroup.card_quotient_mapGL_eq_index] at hi
    simpa only [FunLike.coe_zero, _root_.UpperHalfPlane.qExpansion_zero, map_zero]
      using hcoeff i hi
  have hprod : φ (P (F τ) - G τ) * _root_.ModularForm.discriminant τ ^ m = 0 := by
    calc
      _ = H τ := (congrFun hH τ).symm
      _ = 0 := by rw [hzero]; rfl
  exact (mul_eq_zero.mp hprod).resolve_right
    (pow_ne_zero m (_root_.ModularForm.discriminant_ne_zero τ))

end ScalarSturm
end

end TauCeti.FiniteCoefficientMatrixRecognition
