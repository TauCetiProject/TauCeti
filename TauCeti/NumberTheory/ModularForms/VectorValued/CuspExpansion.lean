/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.VectorValued.Basic
import TauCeti.LinearAlgebra.Basis.Diagonal

/-!
# Finite-principal-part expansions in a translation eigenbasis

For a representation of the full modular group whose translation operator has a basis of
eigenvectors with unit-circle eigenvalues `exp (2πi shift j)`, `0 ≤ shift j < 1`, this file
proves that a function with holomorphic components, translation covariance, and at most
exponential growth at the cusp has an expansion
`Σ_{n ≥ lower j} coeff j n · exp (2πi (shift j + n) τ)` in every eigen-coordinate, with
coefficients vanishing below `lower j`.
-/

public section

open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane TauCeti.UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- The width-one gauge of an eigen-coordinate at an integral translate of its frequency. -/
private theorem TranslationEigenbasis.exponentGauge_repr_apply {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ) (j : Fin d) (n : ℤ) (τ : ℍ) :
    exponentGauge 1 ((E.shift j + n : ℝ) : ℂ) (fun τ ↦ E.basis.repr (F τ) j) τ =
      Complex.exp (-2 * Real.pi * (((E.shift j + n : ℝ) : ℂ)) * (τ : ℂ) * Complex.I) *
        E.basis.repr (F τ) j := by
  rw [exponentGauge_apply]
  congr 2
  push_cast
  ring

/-- Gauging an eigen-coordinate by an integral translate of its frequency preserves
holomorphy. -/
theorem TranslationEigenbasis.mdifferentiable_exponentGauge_repr {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ) (hF : ∀ j, MDiff fun τ ↦ F τ j)
    (j : Fin d) (n : ℤ) :
    MDiff (exponentGauge 1 ((E.shift j + n : ℝ) : ℂ) (fun τ ↦ E.basis.repr (F τ) j)) := by
  rw [show exponentGauge 1 ((E.shift j + n : ℝ) : ℂ) (fun τ ↦ E.basis.repr (F τ) j) = _ from
    funext (E.exponentGauge_repr_apply F j n)]
  have hFvec : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) F :=
    mdifferentiable_pi_space_iff.mpr hF
  have hcoord : MDiff fun τ ↦ E.basis.repr (F τ) j := by
    simp_rw [← Module.Basis.coord_apply]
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
theorem TranslationEigenbasis.exists_isBoundedAtImInfty_exponentGauge_repr {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (F : ℍ → Fin d → ℂ)
    (hbound : ∃ A C Y : ℝ, 0 ≤ C ∧
      ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im))
    (j : Fin d) :
    ∃ n : ℤ, IsBoundedAtImInfty
      (exponentGauge 1 ((E.shift j + n : ℝ) : ℂ) (fun τ ↦ E.basis.repr (F τ) j)) := by
  obtain ⟨A, C, Y, hC, hbound⟩ := hbound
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
    have hphase : -2 * Real.pi * (((E.shift j + n : ℝ) : ℂ)) * (τ : ℂ) * Complex.I =
        -Complex.I * ((2 * Real.pi * (E.shift j + (n : ℝ)) : ℝ) : ℂ) * (τ : ℂ) := by
      push_cast
      ring
    rw [hphase, TauCeti.norm_cexp_neg_I_mul, UpperHalfPlane.coe_im]
  rw [E.exponentGauge_repr_apply, norm_mul, hexpnorm]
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
/-- A finite-principal-part expansion of `F` in the coordinates of the translation eigenbasis
`E`.

The coordinate `j` is expanded in the modes `exp (2πi (E.shift j + n) τ)`, where `E.shift j` is
the normalized exponent `0 ≤ E.shift j < 1` of the eigenvalue `E.eigenvalue j`.  The coefficient
at coordinate `j` vanishes below the integer `lower j`; hence only finitely many negative modes
occur.  Repeated eigenvalues are allowed because `E` puts no injectivity condition on its
eigenvalues or shifts.
-/
structure SemisimpleCuspExpansion {d : ℕ} {ρ : FullModularGroupRepresentation d}
    (E : TranslationEigenbasis ρ) (F : ℍ → Fin d → ℂ) where
  /-- The Fourier coefficient at each integral mode in every eigen-coordinate. -/
  coeff : Fin d → ℤ → ℂ
  /-- The lowest mode retained in each eigen-coordinate. -/
  lower : Fin d → ℤ
  coeff_eq_zero_of_lt_lower : ∀ j r, r < lower j → coeff j r = 0
  hasSum_coordinate : ∀ (j : Fin d) (τ : ℍ),
    HasSum (fun n : ℕ ↦
      coeff j (lower j + n) *
        Complex.exp (2 * Real.pi *
          ((E.shift j : ℂ) + (lower j + n : ℤ)) * (τ : ℂ) * Complex.I))
      ((E.basis.repr (F τ)) j)

/-- Translation covariance makes each shifted eigen-coordinate periodic after gauging. -/
theorem TranslationEigenbasis.periodic_exponentGauge_repr {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    {F : ℍ → Fin d → ℂ} (hFT : ∀ τ, F (T • τ) = ρ T (F τ)) (j : Fin d) (n : ℤ) :
    Function.Periodic ((exponentGauge 1 ((E.shift j + n : ℝ) : ℂ)
      (fun τ ↦ E.basis.repr (F τ) j)) ∘ UpperHalfPlane.ofComplex) 1 := by
  refine (periodic_exponentGauge_comp_ofComplex_iff one_ne_zero).mpr fun τ ↦ ?_
  rw [← modular_T_smul, hFT, E.basis.repr_apply_eq_mul_of_apply_eq_smul E.basis E.map_basis,
    E.eigenvalue_eq_exp_add_int j n]
  congr 2
  ring

/-- A function with holomorphic components, translation covariance, and at most exponential
growth at the cusp has a genuine finite-principal-part expansion in the coordinates of the
supplied translation eigenbasis `E`.  This applies to weakly holomorphic forms as well. -/
theorem exists_semisimpleCuspExpansion_of_exponential_cusp_bound {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {F : ℍ → Fin d → ℂ}
    (hmd : ∀ j, MDiff fun τ ↦ F τ j) (hFT : ∀ τ, F (T • τ) = ρ T (F τ))
    (hbound : ∃ A C Y : ℝ, 0 ≤ C ∧
      ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im))
    (E : TranslationEigenbasis ρ) :
    Nonempty (SemisimpleCuspExpansion E F) := by
  choose lower hlower using fun j ↦
    E.exists_isBoundedAtImInfty_exponentGauge_repr F hbound j
  let coeff : Fin d → ℤ → ℂ := fun j r ↦
    if r < lower j then 0 else
      (UpperHalfPlane.qExpansion 1 (exponentGauge 1 ((E.shift j + lower j : ℝ) : ℂ)
        (fun τ ↦ E.basis.repr (F τ) j))).coeff
        (r - lower j).toNat
  refine ⟨{
    coeff := coeff
    lower := lower
    coeff_eq_zero_of_lt_lower := fun j r hr ↦ ite_eq_left hr
    hasSum_coordinate := ?_ }⟩
  intro j τ
  let U : ℂ := Complex.exp
    (2 * Real.pi * (((E.shift j + lower j : ℝ) : ℂ)) * (τ : ℂ) * Complex.I)
  have hper := E.periodic_exponentGauge_repr hFT j (lower j)
  have hq := UpperHalfPlane.hasSum_qExpansion (h := (1 : ℝ)) zero_lt_one hper
    (E.mdifferentiable_exponentGauge_repr F hmd j (lower j))
    (hlower j) τ
  have hs := hq.mul_left U
  have hlimit : U * exponentGauge 1 ((E.shift j + lower j : ℝ) : ℂ)
      (fun τ ↦ E.basis.repr (F τ) j) τ = E.basis.repr (F τ) j := by
    rw [show U = Complex.exp (2 * Real.pi * Complex.I * ((E.shift j + lower j : ℝ) : ℂ) *
        (τ : ℂ) / ((1 : ℝ) : ℂ)) by dsimp only [U]; congr 1; push_cast; ring]
    exact exp_mul_exponentGauge _ _ _ τ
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

/-- Every holomorphic vector-valued modular form with semisimple unit-circle translation has a
genuine finite-principal-part expansion in the coordinates of any supplied translation
eigenbasis `E`. -/
theorem IsVectorValuedModularForm.exists_semisimpleCuspExpansion {d : ℕ}
    {ρ : FullModularGroupRepresentation d} {k : ℤ} {F : ℍ → Fin d → ℂ}
    (hF : IsVectorValuedModularForm ρ k F) (E : TranslationEigenbasis ρ) :
    Nonempty (SemisimpleCuspExpansion E F) :=
  exists_semisimpleCuspExpansion_of_exponential_cusp_bound hF.component_mdifferentiable
    (fun τ ↦ by simpa [denom_apply] using hF.map_smul T τ)
    hF.isBoundedAtImInfty.exists_exponential_cusp_bound E

end TauCeti
