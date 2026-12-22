/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.VectorValued.PoincareExistence.Estimates

/-!
# Finite-principal-part expansions in a translation eigenbasis

For a representation of the full modular group whose translation operator has a basis of
eigenvectors with unit-circle eigenvalues `exp (2πi shift j)`, `0 ≤ shift j < 1`, this file
proves that a function with holomorphic components, translation covariance, and at most
exponential growth at the cusp has an expansion
`Σ_{n ≥ lower j} coeff j n · exp (2πi (shift j + n) τ)` in every eigen-coordinate, with
coefficients vanishing below `lower j`.
-/

@[expose] public section

open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- Translation acts diagonally on the coordinates of every vector. -/
theorem TranslationEigenbasis.repr_map_T {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (v : Fin d → ℂ) (j : Fin d) :
    E.basis.repr (ρ T v) j = E.eigenvalue j * E.basis.repr v j := by
  classical
  conv_lhs => rw [← E.basis.sum_repr v]
  rw [map_sum]
  simp_rw [map_smul, E.map_basis, smul_smul]
  rw [map_sum]
  simp only [map_smul, E.basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  change (∑ i : Fin d,
    Finsupp.single i (E.basis.repr v i * E.eigenvalue i)) j = _
  rw [_root_.sum_apply]
  rw [Finset.sum_eq_single j]
  · simpa only [Finsupp.single_eq_same] using
      (mul_comm (E.basis.repr v j) (E.eigenvalue j))
  · intro i _ hij
    simp [hij]
  · simp

/-- Integral shifts of a translation frequency represent the same eigenvalue. -/
theorem TranslationEigenbasis.eigenvalue_eq_exp_add_int {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (j : Fin d) (n : ℤ) :
    E.eigenvalue j =
      Complex.exp (2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I) := by
  rw [show 2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * E.shift j * Complex.I + n * (2 * Real.pi * Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  exact E.eigenvalue_eq_exp j

/-- Remove one chosen integral translate of a translation frequency from an eigen-coordinate. -/
noncomputable def TranslationEigenbasis.twistedCoordinate {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) (τ : ℍ) : ℂ :=
  Complex.exp (-2 * Real.pi * (((E.shift j + n : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
    E.basis.repr (F τ) j

/-- Twisting an eigen-coordinate by any integral translate of its frequency makes it
one-periodic. -/
theorem TranslationEigenbasis.twistedCoordinate_vadd_one {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ) (hF : ∀ τ, F (T • τ) = ρ T (F τ))
    (j : Fin d) (n : ℤ) (τ : ℍ) :
    E.twistedCoordinate F j n ((1 : ℝ) +ᵥ τ) = E.twistedCoordinate F j n τ := by
  let r : ℝ := E.shift j + n
  have hvadd : (1 : ℝ) +ᵥ τ = T • τ := by
    apply UpperHalfPlane.ext
    simpa [UpperHalfPlane.coe_vadd, add_comm] using
      (coe_T_zpow_smul_eq (z := τ) (n := (1 : ℤ))).symm
  have hexp :
      Complex.exp (-2 * Real.pi * (r : ℂ) * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) * Complex.I) =
        Complex.exp (-2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) *
          Complex.exp (-2 * Real.pi * (r : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hcancel :
      Complex.exp (-2 * Real.pi * (r : ℂ) * Complex.I) * E.eigenvalue j = 1 := by
    rw [E.eigenvalue_eq_exp_add_int j n]
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    simp only [r]
    ring
  unfold twistedCoordinate
  rw [hexp, hvadd, hF, E.repr_map_T]
  change
    Complex.exp (-2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) *
        Complex.exp (-2 * Real.pi * (r : ℂ) * Complex.I) *
          (E.eigenvalue j * E.basis.repr (F τ) j) =
      Complex.exp (-2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) *
        E.basis.repr (F τ) j
  calc
    _ = Complex.exp (-2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) *
        ((Complex.exp (-2 * Real.pi * (r : ℂ) * Complex.I) * E.eigenvalue j) *
          E.basis.repr (F τ) j) := by ring
    _ = _ := by rw [hcancel, one_mul]

/-- Twisting an eigen-coordinate by an integral translate of its frequency preserves
holomorphy. -/
theorem TranslationEigenbasis.twistedCoordinate_mdifferentiable {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ) (hF : ∀ j, MDiff fun τ ↦ F τ j)
    (j : Fin d) (n : ℤ) :
    MDiff (E.twistedCoordinate F j n) := by
  have hFvec : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) F :=
    mdifferentiable_pi_space_iff.mpr hF
  have hcoord : MDiff fun τ ↦ E.basis.repr (F τ) j := by
    change MDiff fun τ ↦ E.basis.coord j (F τ)
    exact ((E.basis.coord j).toContinuousLinearMap.contMDiff.mdifferentiable one_ne_zero).comp
      hFvec
  have hexp : MDiff fun τ : ℍ ↦
      Complex.exp (-2 * Real.pi * (((E.shift j + n : ℝ) : ℂ)) *
        (τ : ℂ) * Complex.I) := by
    exact Complex.differentiable_exp.mdifferentiable.comp
      (((mdifferentiable_const.mul mdifferentiable_coe).mul mdifferentiable_const))
  exact hexp.mul hcoord

/-- An exponential cusp bound can be cancelled in each eigen-coordinate by a sufficiently
negative integral translate of its frequency. -/
theorem TranslationEigenbasis.exists_twistedCoordinate_isBoundedAtImInfty {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ)
    (hbound : ∃ A C Y : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im))
    (j : Fin d) :
    ∃ n : ℤ, IsBoundedAtImInfty (E.twistedCoordinate F j n) := by
  obtain ⟨A, C, Y, _, hC, hbound⟩ := hbound
  obtain ⟨n, hn⟩ := exists_int_le (-E.shift j - A / (2 * Real.pi))
  have hr : E.shift j + (n : ℝ) ≤ -A / (2 * Real.pi) := by
    calc
      E.shift j + (n : ℝ) = (n : ℝ) + E.shift j := by ring
      _ ≤ (-E.shift j - A / (2 * Real.pi)) + E.shift j := add_le_add_left hn _
      _ = -A / (2 * Real.pi) := by ring
  have hrate : 2 * Real.pi * (E.shift j + (n : ℝ)) + A ≤ 0 := by
    calc
      2 * Real.pi * (E.shift j + (n : ℝ)) + A ≤
          2 * Real.pi * (-A / (2 * Real.pi)) + A := by gcongr
      _ = 0 := by field_simp [Real.pi_ne_zero]; ring
  refine ⟨n, UpperHalfPlane.isBoundedAtImInfty_iff.mpr
    ⟨‖(E.basis.coord j).toContinuousLinearMap‖ * C, Y, ?_⟩⟩
  intro τ hτ
  have hexpnorm :
      ‖Complex.exp (-2 * Real.pi * (((E.shift j + n : ℝ) : ℂ)) *
        (τ : ℂ) * Complex.I)‖ =
        Real.exp (2 * Real.pi * (E.shift j + (n : ℝ)) * τ.im) := by
    rw [Complex.norm_exp_mul_I]
    congr 1
    simp only [mul_im, ofReal_re, ofReal_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    norm_num
  rw [twistedCoordinate, norm_mul, hexpnorm]
  calc
    Real.exp (2 * Real.pi * (E.shift j + (n : ℝ)) * τ.im) *
        ‖E.basis.repr (F τ) j‖ ≤
      Real.exp (2 * Real.pi * (E.shift j + (n : ℝ)) * τ.im) *
        (‖(E.basis.coord j).toContinuousLinearMap‖ * ‖F τ‖) := by
          gcongr
          rw [← Module.Basis.coord_apply]
          exact (E.basis.coord j).toContinuousLinearMap.le_opNorm (F τ)
    _ ≤ Real.exp (2 * Real.pi * (E.shift j + (n : ℝ)) * τ.im) *
        (‖(E.basis.coord j).toContinuousLinearMap‖ *
          (C * Real.exp (A * τ.im))) := by gcongr; exact hbound τ hτ
    _ = (‖(E.basis.coord j).toContinuousLinearMap‖ * C) *
        Real.exp ((2 * Real.pi * (E.shift j + (n : ℝ)) + A) * τ.im) := by
          rw [show (2 * Real.pi * (E.shift j + (n : ℝ)) + A) * τ.im =
            2 * Real.pi * (E.shift j + (n : ℝ)) * τ.im + A * τ.im by ring,
            Real.exp_add]
          ring
    _ ≤ ‖(E.basis.coord j).toContinuousLinearMap‖ * C := by
      calc
        _ ≤ (‖(E.basis.coord j).toContinuousLinearMap‖ * C) * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg hrate τ.im_pos.le))
            (mul_nonneg (norm_nonneg _) hC)
        _ = _ := mul_one _
/-- A finite-principal-part expansion in an eigenbasis of the translation operator.

Each eigenvalue is written as `exp (2πi shift j)` with the normalized exponent
`0 ≤ shift j < 1`.  The coefficient at coordinate `j` vanishes below the integer `lower j`;
hence only finitely many negative modes occur.  Repeated eigenvalues are allowed because no
injectivity condition is put on `eigenvalue` or `shift`.
-/
structure SemisimpleCuspExpansion {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (F : ℍ → Fin d → ℂ) where
  /-- The basis in which the translation operator is diagonal. -/
  eigenbasis : Module.Basis (Fin d) ℂ (Fin d → ℂ)
  /-- The translation eigenvalue of each basis vector. -/
  eigenvalue : Fin d → ℂ
  /-- The normalized real exponent of each unit-circle eigenvalue, in `[0, 1)`. -/
  shift : Fin d → ℝ
  /-- The Fourier coefficient at each integral mode in every eigen-coordinate. -/
  coeff : Fin d → ℤ → ℂ
  /-- The lowest mode retained in each eigen-coordinate. -/
  lower : Fin d → ℤ
  shift_nonneg : ∀ j, 0 ≤ shift j
  shift_lt_one : ∀ j, shift j < 1
  coeff_eq_zero_of_lt_lower : ∀ j r, r < lower j → coeff j r = 0
  eigenvector_translation : ∀ j,
    ρ T (eigenbasis j) = eigenvalue j • eigenbasis j
  eigenvalue_norm : ∀ j, ‖eigenvalue j‖ = 1
  eigenvalue_eq_exp : ∀ j,
    eigenvalue j = Complex.exp (2 * Real.pi * shift j * Complex.I)
  hasSum_coordinate : ∀ (j : Fin d) (τ : ℍ),
    HasSum (fun n : ℕ ↦
      coeff j (lower j + n) *
        Complex.exp (2 * Real.pi *
          ((shift j : ℂ) + (lower j + n : ℤ)) * (τ : ℂ) * Complex.I))
      ((eigenbasis.repr (F τ)) j)

/-- A function with holomorphic components, translation covariance, and at most exponential
growth at the cusp has a genuine finite-principal-part expansion in the coordinates of any
translation eigenbasis.  This applies to weakly holomorphic forms as well. -/
theorem exists_semisimpleCuspExpansion_of_exponential_cusp_bound {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {F : ℍ → Fin d → ℂ}
    (hmd : ∀ j, MDiff fun τ ↦ F τ j) (hFT : ∀ τ, F (T • τ) = ρ T (F τ))
    (hbound : ∃ A C Y : ℝ, 0 ≤ A ∧ 0 ≤ C ∧
      ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im))
    (E : TranslationEigenbasis ρ) :
    Nonempty (SemisimpleCuspExpansion ρ F) := by
  choose lower hlower using fun j ↦
    E.exists_twistedCoordinate_isBoundedAtImInfty F hbound j
  let coeff : Fin d → ℤ → ℂ := fun j r ↦
    if r < lower j then 0 else
      (UpperHalfPlane.qExpansion 1 (E.twistedCoordinate F j (lower j))).coeff
        (r - lower j).toNat
  refine ⟨{
    eigenbasis := E.basis
    eigenvalue := E.eigenvalue
    shift := E.shift
    coeff := coeff
    lower := lower
    shift_nonneg := E.shift_nonneg
    shift_lt_one := E.shift_lt_one
    coeff_eq_zero_of_lt_lower := fun j r hr ↦ ite_eq_left hr
    eigenvector_translation := E.map_basis
    eigenvalue_norm := E.eigenvalue_norm
    eigenvalue_eq_exp := E.eigenvalue_eq_exp
    hasSum_coordinate := ?_ }⟩
  intro j τ
  let U : ℂ := Complex.exp
    (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I)
  have hper : Function.Periodic ((E.twistedCoordinate F j (lower j)) ∘
      UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex
      (E.twistedCoordinate_vadd_one F hFT j (lower j))
  have hq := UpperHalfPlane.hasSum_qExpansion (h := (1 : ℝ)) zero_lt_one hper
    (E.twistedCoordinate_mdifferentiable F hmd j (lower j))
    (hlower j) τ
  have hs := hq.mul_left U
  have hlimit : U * E.twistedCoordinate F j (lower j) τ = E.basis.repr (F τ) j := by
    dsimp only [U, TranslationEigenbasis.twistedCoordinate]
    have harg :
        2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I +
          -2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I = 0 := by
      ring
    calc
      _ = (Complex.exp
          (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
        Complex.exp
          (-2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I)) *
          E.basis.repr (F τ) j := by ring
      _ = Complex.exp (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) *
          (τ : ℂ) * Complex.I +
        -2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
          E.basis.repr (F τ) j := by rw [Complex.exp_add]
      _ = _ := by rw [harg, Complex.exp_zero, one_mul]
  rw [hlimit] at hs
  refine hs.congr_fun fun n ↦ ?_
  have hn : ¬ lower j + (n : ℤ) < lower j := by omega
  dsimp only [coeff, U]
  rw [ite_eq_right hn]
  simp only [add_sub_cancel_left, Int.toNat_natCast, smul_eq_mul,
    Function.Periodic.qParam, ofReal_one, div_one]
  rw [← Complex.exp_natCast_mul]
  have hexp :
      Complex.exp (2 * Real.pi * ((E.shift j : ℂ) + (lower j + n : ℤ)) *
        (τ : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) *
        (τ : ℂ) * Complex.I) *
      Complex.exp (n * (2 * Real.pi * Complex.I * (τ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

end TauCeti
