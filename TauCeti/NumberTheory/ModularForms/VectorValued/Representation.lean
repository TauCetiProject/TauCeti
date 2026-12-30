/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.NumberTheory.Modular
public import Mathlib.RepresentationTheory.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.RepresentationTheory.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Translation eigenbases for modular-group representations

This module defines the representation predicates and normalizes the exponents of a translation
eigenbasis. It also bounds the operator norms of integral translation powers.
-/

public noncomputable section

open Complex MatrixGroups ModularGroup
open scoped MatrixGroups

namespace TauCeti

/-- A complex representation of the full integral modular group on `d` coordinates. -/
abbrev FullModularGroupRepresentation (d : ℕ) :=
  Representation ℂ SL(2, ℤ) (Fin d → ℂ)

/-- The central element acts with the parity prescribed by `w`. -/
def HasCentralParity {d : ℕ} (ρ : FullModularGroupRepresentation d) (w : ℤ) : Prop :=
  ρ (-1) = ((-1 : ℂ) ^ w) • LinearMap.id

/-- Central parity is the prescribed scalar action of the central element. -/
theorem hasCentralParity_iff {d : ℕ} (ρ : FullModularGroupRepresentation d) (w : ℤ) :
    HasCentralParity ρ w ↔ ρ (-1) = ((-1 : ℂ) ^ w) • LinearMap.id := Iff.rfl

/-- Central parity evaluated on a vector. -/
theorem HasCentralParity.map_neg_one_apply {d : ℕ} {ρ : FullModularGroupRepresentation d}
    {w : ℤ} (h : HasCentralParity ρ w) (v : Fin d → ℂ) :
    ρ (-1) v = ((-1 : ℂ) ^ w) • v := by
  rw [(hasCentralParity_iff ρ w).mp h]
  simp

/-- Every eigenvalue of the translation operator lies on the unit circle. -/
def HasUnitCircleTranslationSpectrum {d : ℕ}
    (ρ : FullModularGroupRepresentation d) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (ρ T) μ → ‖μ‖ = 1

/-- The spectrum condition means each translation eigenvalue has norm one. -/
theorem hasUnitCircleTranslationSpectrum_iff {d : ℕ} (ρ : FullModularGroupRepresentation d) :
    HasUnitCircleTranslationSpectrum ρ ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (ρ T) μ → ‖μ‖ = 1 := Iff.rfl

/-- A translation eigenbasis, retaining the eigenvalues, their unit-circle property, and
normalized exponents `shift j ∈ [0, 1)` with `eigenvalue j = exp (2πi shift j)`. -/
structure TranslationEigenbasis {d : ℕ} (ρ : FullModularGroupRepresentation d) where
  /-- A basis consisting of translation eigenvectors. -/
  basis : Module.Basis (Fin d) ℂ (Fin d → ℂ)
  /-- The translation eigenvalue attached to each basis vector. -/
  eigenvalue : Fin d → ℂ
  /-- The normalized real exponent of each unit-circle eigenvalue, in `[0, 1)`. -/
  shift : Fin d → ℝ
  shift_nonneg : ∀ j, 0 ≤ shift j
  shift_lt_one : ∀ j, shift j < 1
  map_basis : ∀ j, ρ T (basis j) = eigenvalue j • basis j
  eigenvalue_norm : ∀ j, ‖eigenvalue j‖ = 1
  eigenvalue_eq_exp : ∀ j,
    eigenvalue j = Complex.exp (2 * Real.pi * shift j * Complex.I)

attribute [simp] TranslationEigenbasis.eigenvalue_norm

/-- Semisimplicity over `ℂ` and the spectral unit-circle condition produce an eigenbasis. -/
theorem exists_translationEigenbasis {d : ℕ}
    (ρ : FullModularGroupRepresentation d)
    (hsemi : Module.End.IsSemisimple (ρ T))
    (hunit : HasUnitCircleTranslationSpectrum ρ) :
    Nonempty (TranslationEigenbasis ρ) := by
  obtain ⟨b₀, μ₀, hb₀⟩ := Module.End.exists_basis_apply_eq_smul hsemi.iSup_eigenspace_eq_top
  let e : Fin (Module.finrank ℂ (Fin d → ℂ)) ≃ Fin d :=
    finCongr (Module.finrank_fin_fun ℂ)
  let b := b₀.reindex e
  let μ := μ₀ ∘ e.symm
  have hb (j : Fin d) : ρ T (b j) = μ j • b j := by
    simpa only [b, μ, Module.Basis.reindex_apply, Function.comp_apply] using hb₀ (e.symm j)
  have hnorm (j : Fin d) : ‖μ j‖ = 1 := by
    apply (hasUnitCircleTranslationSpectrum_iff ρ).mp hunit (μ j)
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨b j, Module.End.mem_eigenspace_iff.mpr (hb j), b.ne_zero j⟩
  choose shift hshift using fun j ↦
    (Complex.existsUnique_mem_Ico_exp_two_pi_I_mul_ofReal_eq (hnorm j)).exists
  refine ⟨⟨b, μ, shift, fun j ↦ (hshift j).1.1, fun j ↦ (hshift j).1.2,
    hb, hnorm, fun j ↦ ?_⟩⟩
  simpa only [mul_right_comm] using (hshift j).2.symm

/-- Integral shifts of a translation frequency represent the same eigenvalue. -/
theorem TranslationEigenbasis.eigenvalue_eq_exp_add_int {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (j : Fin d) (n : ℤ) :
    E.eigenvalue j =
      Complex.exp (2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I) := by
  rw [E.eigenvalue_eq_exp j]
  simpa only [Complex.ofReal_add, Complex.ofReal_intCast, mul_right_comm] using
    (Complex.exp_two_pi_mul_I_mul_add_intCast (E.shift j : ℂ) n).symm

/-- Adding an integral frequency to a chosen shift does not change its translation eigenvalue. -/
theorem TranslationEigenbasis.map_basis_add_int {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (j : Fin d) (n : ℤ) :
    ρ T (E.basis j) =
      Complex.exp (2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I) • E.basis j := by
  rw [E.map_basis j, E.eigenvalue_eq_exp_add_int j n]

/-- Every integral translation power remains diagonal in the chosen eigenbasis. -/
theorem TranslationEigenbasis.map_zpow_basis {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (n : ℤ) (j : Fin d) :
    ρ (T ^ n) (E.basis j) = E.eigenvalue j ^ n • E.basis j := by
  have hne : E.eigenvalue j ≠ 0 := by
    rw [← norm_ne_zero_iff, E.eigenvalue_norm]
    norm_num
  simpa only [Units.val_zpow_eq_zpow_val, Units.val_mk0] using
    ρ.zpow_apply_of_mem_eigenspace (z := Units.mk0 (E.eigenvalue j) hne)
      (Module.End.mem_eigenspace_iff.mpr (E.map_basis j)) n

/-- Translation powers are uniformly bounded after diagonalizing the translation operator. -/
theorem TranslationEigenbasis.exists_norm_map_zpow_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (v : Fin d → ℂ), ‖ρ (T ^ n) v‖ ≤ C * ‖v‖ := by
  let C : ℝ := ∑ j : Fin d,
    ‖(E.basis.coord j).toContinuousLinearMap‖ * ‖E.basis j‖
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
  intro n v
  calc
    ‖ρ (T ^ n) v‖ =
        ‖∑ j : Fin d, (E.basis.repr v j * E.eigenvalue j ^ n) • E.basis j‖ := by
      congr 1
      conv_lhs => rw [← E.basis.sum_repr v]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, E.map_zpow_basis, smul_smul]
    _ ≤ ∑ j : Fin d, ‖E.basis.repr v j‖ * ‖E.basis j‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul, norm_mul, norm_zpow, E.eigenvalue_norm]
      simp only [_root_.one_zpow, mul_one]
    _ ≤ ∑ j : Fin d,
        (‖(E.basis.coord j).toContinuousLinearMap‖ * ‖v‖) * ‖E.basis j‖ := by
      apply Finset.sum_le_sum
      intro j _
      gcongr
      rw [← Module.Basis.coord_apply]
      exact (E.basis.coord j).toContinuousLinearMap.le_opNorm v
    _ = C * ‖v‖ := by
      simp only [C, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Operator norms of all integral translation powers admit one common bound. -/
theorem TranslationEigenbasis.exists_opNorm_map_zpow_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ‖(ρ (T ^ n)).toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := E.exists_norm_map_zpow_le
  refine ⟨C, hC, fun n ↦ ContinuousLinearMap.opNorm_le_bound _ hC ?_⟩
  intro v
  exact hbound n v

/-- The representation norm is submultiplicative when read as continuous linear maps. -/
theorem _root_.Representation.opNorm_mul_le {𝕜 G V : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [Monoid G] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (ρ : Representation 𝕜 G V) (g h : G) :
    ‖(ρ (g * h)).toContinuousLinearMap‖ ≤
      ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h).toContinuousLinearMap‖ := by
  rw [map_mul, Module.End.mul_eq_comp, LinearMap.toContinuousLinearMap_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end TauCeti
