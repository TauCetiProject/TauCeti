/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Estimates for high-weight vector-valued Poincare series

This file constructs the high-weight vector-valued modular form used in the
Knopp--Mason existence theorem.  The output weight is part of the construction:
the result does not assert existence at a prescribed low weight.
-/

@[expose] public section

open Complex Matrix MatrixGroups ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti

/-- A complex representation of the full integral modular group on `d` coordinates. -/
abbrev FullModularGroupRepresentation (d : ℕ) :=
  Representation ℂ SL(2, ℤ) (Fin d → ℂ)

/-- The central element acts with the parity prescribed by `w`. -/
def HasCentralParity {d : ℕ} (ρ : FullModularGroupRepresentation d) (w : ℤ) : Prop :=
  ρ (-1) = ((-1 : ℂ) ^ w) • LinearMap.id

/-- Powers of `-1` only depend on an integral exponent modulo two. -/
theorem neg_one_zpow_eq_of_emod_two_eq (k w : ℤ) (h : k % 2 = w % 2) :
    (-1 : ℂ) ^ k = (-1 : ℂ) ^ w := by
  rw [neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
  congr 1
  apply propext
  rw [even_iff_two_dvd, even_iff_two_dvd, Int.dvd_iff_emod_eq_zero,
    Int.dvd_iff_emod_eq_zero, h]

/-- Central parity evaluated on a vector. -/
theorem HasCentralParity.map_neg_one_apply {d : ℕ} {ρ : FullModularGroupRepresentation d}
    {w : ℤ} (h : HasCentralParity ρ w) (v : Fin d → ℂ) :
    ρ (-1) v = ((-1 : ℂ) ^ w) • v := by
  rw [h]
  simp

/-- Every eigenvalue of the translation operator lies on the unit circle. -/
def HasUnitCircleTranslationSpectrum {d : ℕ}
    (ρ : FullModularGroupRepresentation d) : Prop :=
  ∀ μ : ℂ, Module.End.HasEigenvalue (ρ T) μ → ‖μ‖ = 1

/-- A translation eigenbasis, retaining the eigenvalues and their unit-circle property. -/
structure TranslationEigenbasis {d : ℕ} (ρ : FullModularGroupRepresentation d) where
  /-- A basis consisting of translation eigenvectors. -/
  basis : Module.Basis (Fin d) ℂ (Fin d → ℂ)
  /-- The translation eigenvalue attached to each basis vector. -/
  eigenvalue : Fin d → ℂ
  /-- A real logarithm of each unit-circle eigenvalue. -/
  shift : Fin d → ℝ
  map_basis : ∀ j, ρ T (basis j) = eigenvalue j • basis j
  eigenvalue_norm : ∀ j, ‖eigenvalue j‖ = 1
  eigenvalue_eq_exp : ∀ j,
    eigenvalue j = Complex.exp (2 * Real.pi * shift j * Complex.I)

/-- Semisimplicity over `ℂ` and the spectral unit-circle condition produce an eigenbasis. -/
theorem exists_translationEigenbasis {d : ℕ}
    (ρ : FullModularGroupRepresentation d)
    (hsemi : Module.End.IsSemisimple (ρ T))
    (hunit : HasUnitCircleTranslationSpectrum ρ) :
    Nonempty (TranslationEigenbasis ρ) := by
  let f : Module.End ℂ (Fin d → ℂ) := ρ T
  let s : Set (Fin d → ℂ) := {v | ∃ μ : ℂ, v ∈ f.eigenspace μ}
  have hspan : ⊤ ≤ Submodule.span ℂ s := by
    rw [← hsemi.iSup_eigenspace_eq_top]
    refine iSup_le fun μ v hv ↦ Submodule.subset_span ?_
    exact ⟨μ, hv⟩
  let I := ↥((linearIndepOn_empty ℂ id).extend (Set.empty_subset s))
  let b0 : Module.Basis I ℂ (Fin d → ℂ) := Module.Basis.ofSpan hspan
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex b0
  have hcard : Fintype.card I = d := by
    rw [← Module.finrank_eq_card_basis b0]
    simp
  let e : I ≃ Fin d := Fintype.equivOfCardEq (by simpa using hcard)
  let b : Module.Basis (Fin d) ℂ (Fin d → ℂ) := b0.reindex e
  have hb_mem (j : Fin d) : b j ∈ s := by
    rw [show b j = b0 (e.symm j) from b0.reindex_apply e j]
    exact Module.Basis.ofSpan_subset hspan (Set.mem_range_self (e.symm j))
  choose μ hμ using hb_mem
  let shift : Fin d → ℝ := fun j ↦ Complex.arg (μ j) / (2 * Real.pi)
  refine ⟨⟨b, μ, shift, ?_, ?_, ?_⟩⟩
  · intro j
    exact Module.End.mem_eigenspace_iff.mp (hμ j)
  · intro j
    apply hunit (μ j)
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨b j, hμ j, b.ne_zero j⟩
  · intro j
    have hnorm : ‖μ j‖ = 1 := by
      apply hunit (μ j)
      rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
      exact ⟨b j, hμ j, b.ne_zero j⟩
    calc
      μ j = Complex.exp ((Complex.arg (μ j) : ℂ) * Complex.I) := by
        simpa [hnorm] using (Complex.norm_mul_exp_arg_mul_I (μ j)).symm
      _ = Complex.exp (2 * Real.pi * shift j * Complex.I) := by
        congr 1
        simp only [shift]
        push_cast
        field_simp [Real.pi_ne_zero]

/-- Adding an integral frequency to a chosen shift does not change its translation eigenvalue. -/
theorem TranslationEigenbasis.map_basis_add_int {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (j : Fin d) (n : ℤ) :
    ρ T (E.basis j) =
      Complex.exp (2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I) • E.basis j := by
  rw [E.map_basis, E.eigenvalue_eq_exp]
  congr 1
  rw [show 2 * Real.pi * ((E.shift j + n : ℝ) : ℂ) * Complex.I =
      2 * Real.pi * E.shift j * Complex.I + n * (2 * Real.pi * Complex.I) by
    push_cast
    ring]
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every integral translation power remains diagonal in the chosen eigenbasis. -/
theorem TranslationEigenbasis.map_zpow_basis {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (n : ℤ) (j : Fin d) :
    ρ (T ^ n) (E.basis j) = E.eigenvalue j ^ n • E.basis j := by
  have hne : E.eigenvalue j ≠ 0 := by
    rw [← norm_ne_zero_iff, E.eigenvalue_norm]
    norm_num
  have hnat (m : ℕ) :
      ρ (T ^ m) (E.basis j) = E.eigenvalue j ^ m • E.basis j := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, map_mul, mul_apply_eq_comp, E.map_basis, map_smul, ih, smul_smul]
        simp [pow_succ, mul_comm]
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
      have hcomp : ρ (T ^ (m + 1))⁻¹ (ρ (T ^ (m + 1)) (E.basis j)) = E.basis j := by
        rw [← mul_apply_eq_comp, ← map_mul]
        simp
      have h' : E.basis j = E.eigenvalue j ^ (m + 1) •
          ρ (T ^ (m + 1))⁻¹ (E.basis j) := by
        calc
          E.basis j = ρ (T ^ (m + 1))⁻¹ (ρ (T ^ (m + 1)) (E.basis j)) := hcomp.symm
          _ = E.eigenvalue j ^ (m + 1) •
              ρ (T ^ (m + 1))⁻¹ (E.basis j) := by rw [hnat, map_smul]
      rw [zpow_negSucc]
      calc
        ρ (T ^ (m + 1))⁻¹ (E.basis j) = (E.eigenvalue j ^ (m + 1))⁻¹ •
            (E.eigenvalue j ^ (m + 1) • ρ (T ^ (m + 1))⁻¹ (E.basis j)) := by
              simp [hne]
        _ = (E.eigenvalue j ^ (m + 1))⁻¹ • E.basis j := by rw [← h']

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
  rw [Finset.sum_apply']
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
theorem representation_opNorm_mul_le {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (g h : SL(2, ℤ)) :
    ‖(ρ (g * h)).toContinuousLinearMap‖ ≤
      ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h).toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  rw [map_mul]
  change ‖(ρ g) ((ρ h) v)‖ ≤
    ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h).toContinuousLinearMap‖ * ‖v‖
  calc
    ‖(ρ g) ((ρ h) v)‖ ≤ ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h) v‖ :=
      (ρ g).toContinuousLinearMap.le_opNorm ((ρ h) v)
    _ ≤ ‖(ρ g).toContinuousLinearMap‖ *
        (‖(ρ h).toContinuousLinearMap‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((ρ h).toContinuousLinearMap.le_opNorm v) (norm_nonneg _)
    _ = ‖(ρ g).toContinuousLinearMap‖ * ‖(ρ h).toContinuousLinearMap‖ * ‖v‖ := by ring

/-- The alternating `S T^n` word attached to a list of Euclidean quotients. -/
def modularBlockWord : List ℤ → SL(2, ℤ)
  | [] => 1
  | n :: ns => (S * T ^ n) * modularBlockWord ns

@[simp]
theorem modularBlockWord_append (xs ys : List ℤ) :
    modularBlockWord (xs ++ ys) = modularBlockWord xs * modularBlockWord ys := by
  induction xs with
  | nil => simp [modularBlockWord]
  | cons x xs ih => simp [modularBlockWord, ih, mul_assoc]

/-- An alternating modular word grows at most exponentially in its number of Euclidean blocks;
the bound is independent of the sizes of the quotients. -/
theorem TranslationEigenbasis.exists_opNorm_modularBlockWord_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ns : List ℤ,
      ‖(ρ (modularBlockWord ns)).toContinuousLinearMap‖ ≤ B ^ ns.length := by
  obtain ⟨C, hC, hT⟩ := E.exists_opNorm_map_zpow_le
  let B := max 1 (‖(ρ S).toContinuousLinearMap‖ * C)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hB, ?_⟩
  intro ns
  induction ns with
  | nil =>
      rw [List.length_nil, pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simp [modularBlockWord]
  | cons n ns ih =>
      have hblock : ‖(ρ (S * T ^ n)).toContinuousLinearMap‖ ≤
          ‖(ρ S).toContinuousLinearMap‖ * C :=
        (representation_opNorm_mul_le ρ S (T ^ n)).trans
          (mul_le_mul_of_nonneg_left (hT n) (norm_nonneg _))
      calc
        ‖(ρ (modularBlockWord (n :: ns))).toContinuousLinearMap‖ ≤
            ‖(ρ (S * T ^ n)).toContinuousLinearMap‖ *
              ‖(ρ (modularBlockWord ns)).toContinuousLinearMap‖ := by
                simpa [modularBlockWord] using
                  representation_opNorm_mul_le ρ (S * T ^ n) (modularBlockWord ns)
        _ ≤ (‖(ρ S).toContinuousLinearMap‖ * C) * B ^ ns.length :=
          mul_le_mul hblock ih (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC)
        _ ≤ B * B ^ ns.length :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hB0 _)
        _ = B ^ (n :: ns).length := by simp [pow_succ, mul_comm]

/-- Inverses of alternating modular words obey the same kind of exponential block bound. -/
theorem TranslationEigenbasis.exists_opNorm_modularBlockWord_inv_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ns : List ℤ,
      ‖(ρ (modularBlockWord ns)⁻¹).toContinuousLinearMap‖ ≤ B ^ ns.length := by
  obtain ⟨C, _, hT⟩ := E.exists_opNorm_map_zpow_le
  let B := max 1 (C * ‖(ρ S⁻¹).toContinuousLinearMap‖)
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hB, ?_⟩
  intro ns
  induction ns with
  | nil =>
      rw [List.length_nil, pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      simp [modularBlockWord]
  | cons n ns ih =>
      have hblock : ‖(ρ (S * T ^ n)⁻¹).toContinuousLinearMap‖ ≤
          C * ‖(ρ S⁻¹).toContinuousLinearMap‖ := by
        rw [_root_.mul_inv_rev, ← _root_.zpow_neg]
        exact (representation_opNorm_mul_le ρ (T ^ (-n)) S⁻¹).trans
          (mul_le_mul_of_nonneg_right (hT (-n)) (norm_nonneg _))
      calc
        ‖(ρ (modularBlockWord (n :: ns))⁻¹).toContinuousLinearMap‖ ≤
            ‖(ρ (modularBlockWord ns)⁻¹).toContinuousLinearMap‖ *
              ‖(ρ (S * T ^ n)⁻¹).toContinuousLinearMap‖ := by
                simpa [modularBlockWord] using representation_opNorm_mul_le ρ
                  (modularBlockWord ns)⁻¹ (S * T ^ n)⁻¹
        _ ≤ B ^ ns.length * (C * ‖(ρ S⁻¹).toContinuousLinearMap‖) :=
          mul_le_mul ih hblock (norm_nonneg _) (pow_nonneg hB0 _)
        _ ≤ B ^ ns.length * B :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg hB0 _)
        _ = B ^ (n :: ns).length := by simp [pow_succ]

/-- The quotient producing the remainder of least absolute size, with a deterministic tie rule. -/
def centeredQuotient (a c : ℤ) : ℤ :=
  if 2 * (a % c) ≤ |c| then a / c else a / c + Int.sign c

/-- The centered remainder associated to `centeredQuotient`. -/
def centeredRemainder (a c : ℤ) : ℤ :=
  if 2 * (a % c) ≤ |c| then a % c else a % c - |c|

/-- Centered quotient and remainder satisfy the Euclidean decomposition. -/
theorem centeredRemainder_add_mul_centeredQuotient (a c : ℤ) :
    centeredRemainder a c + c * centeredQuotient a c = a := by
  have hdiv := Int.emod_add_mul_ediv a c
  have hsign : c * Int.sign c = |c| := by
    calc
      c * Int.sign c = Int.sign c * c := mul_comm _ _
      _ = (c.natAbs : ℤ) := Int.sign_mul_self c
      _ = |c| := (Int.abs_eq_natAbs c).symm
  unfold centeredRemainder centeredQuotient
  split
  · exact hdiv
  · rename_i h
    linarith

/-- A nonzero divisor gives a centered remainder of absolute value at most half its size. -/
theorem two_mul_abs_centeredRemainder_le (a c : ℤ) (hc : c ≠ 0) :
    2 * |centeredRemainder a c| ≤ |c| := by
  have hr0 : 0 ≤ a % c := Int.emod_nonneg a hc
  have hrlt : a % c < |c| := Int.emod_lt_abs a hc
  unfold centeredRemainder
  split
  · rename_i h
    rw [abs_of_nonneg hr0]
    exact h
  · rename_i h
    have hneg : a % c - |c| ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith

/-- One centered Euclidean matrix step. -/
def centeredReduceStep (A : FixedDetMatrix (Fin 2) ℤ 1) :
    FixedDetMatrix (Fin 2) ℤ 1 :=
  S • (T ^ (-centeredQuotient (A.val 0 0) (A.val 1 0))) • A

/-- The new lower-left entry is exactly the centered remainder. -/
theorem centeredReduceStep_apply_one_zero (A : FixedDetMatrix (Fin 2) ℤ 1) :
    (centeredReduceStep A).val 1 0 = centeredRemainder (A.val 0 0) (A.val 1 0) := by
  have hdecomp := centeredRemainder_add_mul_centeredQuotient (A.val 0 0) (A.val 1 0)
  simp [centeredReduceStep, FixedDetMatrices.smul_coe, coe_T_zpow, vecMul, vecHead, vecTail]
  linarith

/-- A centered step halves the absolute lower-left entry. -/
theorem two_mul_abs_centeredReduceStep_le (A : FixedDetMatrix (Fin 2) ℤ 1)
    (h : A.val 1 0 ≠ 0) :
    2 * |(centeredReduceStep A).val 1 0| ≤ |A.val 1 0| := by
  rw [centeredReduceStep_apply_one_zero]
  exact two_mul_abs_centeredRemainder_le _ _ h

/-- A centered step strictly decreases every nonzero lower-left entry. -/
theorem abs_centeredReduceStep_lt (A : FixedDetMatrix (Fin 2) ℤ 1)
    (h : A.val 1 0 ≠ 0) :
    |(centeredReduceStep A).val 1 0| < |A.val 1 0| := by
  have hhalf := two_mul_abs_centeredReduceStep_le A h
  have hpos : 0 < |A.val 1 0| := abs_pos.mpr h
  have hnew : 0 ≤ |(centeredReduceStep A).val 1 0| := abs_nonneg _
  linarith [hnew]

/-- Natural-number form of the centered-step halving estimate. -/
theorem two_mul_natAbs_centeredReduceStep_le (A : FixedDetMatrix (Fin 2) ℤ 1)
    (h : A.val 1 0 ≠ 0) :
    2 * Int.natAbs ((centeredReduceStep A).val 1 0) ≤ Int.natAbs (A.val 1 0) := by
  have hhalf := two_mul_abs_centeredReduceStep_le A h
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hhalf
  exact_mod_cast hhalf

/-- The list of centered Euclidean quotients of an integral modular matrix. -/
noncomputable def modularEuclidQuotients :
    FixedDetMatrix (Fin 2) ℤ 1 → List ℤ := fun A ↦
  if _h : A.val 1 0 = 0 then []
  else (-centeredQuotient (A.val 0 0) (A.val 1 0)) ::
    modularEuclidQuotients (centeredReduceStep A)
termination_by A => Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ (by assumption)

@[simp]
theorem modularEuclidQuotients_of_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ 1)
    (h : A.val 1 0 = 0) : modularEuclidQuotients A = [] := by
  rw [modularEuclidQuotients]
  simp [h]

theorem modularEuclidQuotients_of_lowerLeft_ne_zero
    (A : FixedDetMatrix (Fin 2) ℤ 1)
    (h : A.val 1 0 ≠ 0) :
    modularEuclidQuotients A = (-centeredQuotient (A.val 0 0) (A.val 1 0)) ::
      modularEuclidQuotients (centeredReduceStep A) := by
  rw [modularEuclidQuotients]
  simp [h]

/-- The centered quotient list has logarithmic length: its power-of-two size is controlled by
the original lower-left entry. -/
theorem pow_length_modularEuclidQuotients_le
    (A : FixedDetMatrix (Fin 2) ℤ 1) :
    2 ^ (modularEuclidQuotients A).length ≤
      max 1 (2 * Int.natAbs (A.val 1 0)) := by
  by_cases h : A.val 1 0 = 0
  · rw [modularEuclidQuotients_of_lowerLeft_eq_zero A h]
    simp
  · rw [modularEuclidQuotients_of_lowerLeft_ne_zero A h, List.length_cons, pow_succ]
    let A' := centeredReduceStep A
    by_cases h' : A'.val 1 0 = 0
    · rw [modularEuclidQuotients_of_lowerLeft_eq_zero A' h']
      have hcpos : 0 < Int.natAbs (A.val 1 0) := Int.natAbs_pos.mpr h
      simp only [List.length_nil, pow_zero, one_mul]
      omega
    · have ih := pow_length_modularEuclidQuotients_le A'
      have hhalf := two_mul_natAbs_centeredReduceStep_le A h
      have hcpos : 0 < Int.natAbs (A.val 1 0) := Int.natAbs_pos.mpr h
      have hc'pos : 0 < Int.natAbs (A'.val 1 0) := Int.natAbs_pos.mpr h'
      rw [max_eq_right (by omega : 1 ≤ 2 * Int.natAbs (A'.val 1 0))] at ih
      rw [max_eq_right (by omega : 1 ≤ 2 * Int.natAbs (A.val 1 0))]
      nlinarith
termination_by Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ h

/-- Any fixed exponential block bound becomes polynomial after centered Euclidean reduction. -/
theorem exists_pow_modularEuclidQuotients_length_le (B : ℝ) (hB : 1 ≤ B) :
    ∃ m : ℕ, ∀ A : FixedDetMatrix (Fin 2) ℤ 1,
      B ^ (modularEuclidQuotients A).length ≤
        ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, fun A ↦ ?_⟩
  have hlength := pow_length_modularEuclidQuotients_le A
  have hlengthR : (2 : ℝ) ^ (modularEuclidQuotients A).length ≤
      ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) := by
    exact_mod_cast hlength
  calc
    B ^ (modularEuclidQuotients A).length ≤
        ((2 : ℝ) ^ m) ^ (modularEuclidQuotients A).length := by
      gcongr
    _ = ((2 : ℝ) ^ (modularEuclidQuotients A).length) ^ m := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((max 1 (2 * Int.natAbs (A.val 1 0)) : ℕ) : ℝ) ^ m := by
      gcongr

/-- The terminal matrix produced by the same Euclidean reduction. -/
noncomputable def modularEuclidReduced :
    FixedDetMatrix (Fin 2) ℤ 1 → FixedDetMatrix (Fin 2) ℤ 1 := fun A ↦
  if _h : A.val 1 0 = 0 then A
  else modularEuclidReduced (centeredReduceStep A)
termination_by A => Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ (by assumption)

@[simp]
theorem modularEuclidReduced_of_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ 1) (h : A.val 1 0 = 0) :
    modularEuclidReduced A = A := by
  rw [modularEuclidReduced]
  simp [h]

theorem modularEuclidReduced_of_lowerLeft_ne_zero
    (A : FixedDetMatrix (Fin 2) ℤ 1) (h : A.val 1 0 ≠ 0) :
    modularEuclidReduced A = modularEuclidReduced (centeredReduceStep A) := by
  rw [modularEuclidReduced]
  simp [h]

/-- Euclidean reduction always terminates at a matrix with zero lower-left entry. -/
theorem modularEuclidReduced_lowerLeft_eq_zero
    (A : FixedDetMatrix (Fin 2) ℤ 1) : (modularEuclidReduced A).val 1 0 = 0 := by
  rw [modularEuclidReduced]
  split
  · assumption
  · apply modularEuclidReduced_lowerLeft_eq_zero
termination_by Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ (by assumption)

/-- The reversed quotient block word carries the original matrix to its Euclidean reduction. -/
theorem modularEuclidReduced_eq_blockWord_mul
    (A : FixedDetMatrix (Fin 2) ℤ 1) :
    modularEuclidReduced A = modularBlockWord (modularEuclidQuotients A).reverse • A := by
  by_cases h : A.val 1 0 = 0
  · rw [modularEuclidReduced_of_lowerLeft_eq_zero A h,
      modularEuclidQuotients_of_lowerLeft_eq_zero A h]
    simp [modularBlockWord]
  · rw [modularEuclidReduced_of_lowerLeft_ne_zero A h,
      modularEuclidQuotients_of_lowerLeft_ne_zero A h,
      modularEuclidReduced_eq_blockWord_mul (centeredReduceStep A)]
    simp only [List.reverse_cons, modularBlockWord_append, modularBlockWord]
    simp [centeredReduceStep, mul_smul]
termination_by Int.natAbs (A.val 1 0)
decreasing_by
  zify
  exact abs_centeredReduceStep_lt _ h

/-- Regard a determinant-one fixed matrix as an element of the special linear group. -/
def fixedDetOneToSL (A : FixedDetMatrix (Fin 2) ℤ 1) : SL(2, ℤ) :=
  ⟨A.val, A.property⟩

@[simp]
theorem fixedDetOneToSL_apply (A : FixedDetMatrix (Fin 2) ℤ 1) (i j : Fin 2) :
    fixedDetOneToSL A i j = A.val i j := rfl

/-- Solving the centered Euclidean reduction identity recovers the original modular matrix. -/
theorem eq_blockWord_inv_mul_modularEuclidReduced (A : SL(2, ℤ)) :
    A = (modularBlockWord (modularEuclidQuotients A).reverse)⁻¹ *
      fixedDetOneToSL (modularEuclidReduced A) := by
  let W := modularBlockWord (modularEuclidQuotients A).reverse
  have h := modularEuclidReduced_eq_blockWord_mul A
  have hgroup : fixedDetOneToSL (modularEuclidReduced A) = W * A := by
    ext i j
    exact congrArg (fun M : FixedDetMatrix (Fin 2) ℤ 1 ↦ M.val i j) h
  calc
    A = W⁻¹ * (W * A) := by simp
    _ = W⁻¹ * fixedDetOneToSL (modularEuclidReduced A) := by rw [hgroup]

/-- An integral determinant-one matrix with zero lower-left entry is a translation, possibly
multiplied by the central element `-1`. -/
theorem eq_T_zpow_or_eq_neg_T_zpow_of_lowerLeft_eq_zero (g : SL(2, ℤ))
    (hc : g 1 0 = 0) : ∃ n : ℤ, g = T ^ n ∨ g = -(T ^ n) := by
  have had := g.det_coe
  have had' : g 0 0 * g 1 1 = 1 := by
    rw [det_fin_two, hc] at had
    lia
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had' with (⟨ha, hd⟩ | ⟨ha, hd⟩)
  · refine ⟨g 0 1, Or.inl ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
  · refine ⟨-(g 0 1), Or.inr ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ha, hc, hd, coe_T_zpow, show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]

/-- Terminal Euclidean factors have uniformly bounded representation norm. -/
theorem TranslationEigenbasis.exists_opNorm_terminal_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : SL(2, ℤ), g 1 0 = 0 →
      ‖(ρ g).toContinuousLinearMap‖ ≤ C := by
  obtain ⟨CT, hCT, hT⟩ := E.exists_opNorm_map_zpow_le
  let C := max CT (‖(ρ (-1)).toContinuousLinearMap‖ * CT)
  refine ⟨C, hCT.trans (le_max_left _ _), ?_⟩
  intro g hg
  obtain ⟨n, rfl | rfl⟩ := eq_T_zpow_or_eq_neg_T_zpow_of_lowerLeft_eq_zero g hg
  · exact (hT n).trans (le_max_left _ _)
  · rw [neg_eq_neg_one_mul]
    exact (representation_opNorm_mul_le ρ (-1) (T ^ n)).trans
      ((mul_le_mul_of_nonneg_left (hT n) (norm_nonneg _)).trans (le_max_right _ _))

/-- The representation norm has polynomial growth in the lower-left entry. -/
theorem TranslationEigenbasis.exists_opNorm_polynomial_lowerLeft_le {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ A : SL(2, ℤ),
      ‖(ρ A).toContinuousLinearMap‖ ≤
        C * ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := by
  obtain ⟨B, hB, hword⟩ := E.exists_opNorm_modularBlockWord_inv_le
  obtain ⟨m, hpoly⟩ := exists_pow_modularEuclidQuotients_length_le B hB
  obtain ⟨C, hC, hterminal⟩ := E.exists_opNorm_terminal_le
  refine ⟨m, C, hC, fun A ↦ ?_⟩
  let qs := modularEuclidQuotients A
  let R := fixedDetOneToSL (modularEuclidReduced A)
  have hw : ‖(ρ (modularBlockWord qs.reverse)⁻¹).toContinuousLinearMap‖ ≤
      B ^ qs.length := by
    simpa [qs] using hword qs.reverse
  have hR : R 1 0 = 0 := by
    exact modularEuclidReduced_lowerLeft_eq_zero A
  have ht : ‖(ρ R).toContinuousLinearMap‖ ≤ C := hterminal R hR
  have hp : B ^ qs.length ≤
      ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := by
    simpa [qs] using hpoly A
  calc
    ‖(ρ A).toContinuousLinearMap‖ =
        ‖(ρ ((modularBlockWord qs.reverse)⁻¹ * R)).toContinuousLinearMap‖ := by
      rw [eq_blockWord_inv_mul_modularEuclidReduced A]
    _ ≤ ‖(ρ (modularBlockWord qs.reverse)⁻¹).toContinuousLinearMap‖ *
        ‖(ρ R).toContinuousLinearMap‖ :=
      representation_opNorm_mul_le ρ _ _
    _ ≤ B ^ qs.length * C := mul_le_mul hw ht (norm_nonneg _) (pow_nonneg (by linarith) _)
    _ ≤ ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m * C :=
      mul_le_mul_of_nonneg_right hp hC
    _ = C * ((max 1 (2 * Int.natAbs (A 1 0)) : ℕ) : ℝ) ^ m := mul_comm _ _

/-- Canonical integral offsets make every frequency nonnegative and separate coordinates into
disjoint intervals of width one. -/
noncomputable def TranslationEigenbasis.canonicalOffset {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℤ :=
  ⌈-E.shift j⌉ + 2 * ((j : ℕ) : ℤ)

/-- The effective frequency after applying the canonical integral offset. -/
noncomputable def TranslationEigenbasis.canonicalFrequency {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℝ :=
  E.shift j + (E.canonicalOffset j : ℝ)

/-- Every canonically shifted translation frequency is nonnegative. -/
theorem TranslationEigenbasis.shift_add_canonicalOffset_nonneg {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    0 ≤ E.shift j + (E.canonicalOffset j : ℝ) := by
  have hceil : -E.shift j ≤ (⌈-E.shift j⌉ : ℤ) := Int.le_ceil _
  rw [canonicalOffset, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have hj : 0 ≤ ((j : ℕ) : ℝ) := by positivity
  linarith [hj]

/-- The canonical frequency for coordinate `j` lies at or above `2j`. -/
theorem TranslationEigenbasis.two_mul_le_canonicalFrequency {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    2 * (j : ℕ) ≤ E.canonicalFrequency j := by
  have hceil : -E.shift j ≤ (⌈-E.shift j⌉ : ℤ) := Int.le_ceil _
  simp only [canonicalFrequency, canonicalOffset, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  linarith

/-- The canonical frequency for coordinate `j` is strictly below `2j+1`. -/
theorem TranslationEigenbasis.canonicalFrequency_lt_two_mul_add_one {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) :
    E.canonicalFrequency j < 2 * (j : ℕ) + 1 := by
  have hceil : ((⌈-E.shift j⌉ : ℤ) : ℝ) < -E.shift j + 1 :=
    Int.ceil_lt_add_one _
  simp only [canonicalFrequency, canonicalOffset, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  linarith

/-- Canonical frequencies are strictly increasing, so repeated translation eigenvalues still
produce distinct leading frequencies. -/
theorem TranslationEigenbasis.canonicalFrequency_strictMono {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    StrictMono E.canonicalFrequency := by
  intro i j hij
  have hsep : 2 * (i : ℕ) + 1 ≤ 2 * (j : ℕ) := by omega
  have hsepR : 2 * ((i : ℕ) : ℝ) + 1 ≤ 2 * ((j : ℕ) : ℝ) := by
    exact_mod_cast hsep
  exact (E.canonicalFrequency_lt_two_mul_add_one i).trans_le
    (hsepR.trans (E.two_mul_le_canonicalFrequency j))

/-- The positive real base obtained by sampling a canonical seed one unit up the imaginary
axis. -/
noncomputable def TranslationEigenbasis.canonicalCuspBase {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) (j : Fin d) : ℂ :=
  Complex.exp ((-2 * Real.pi * E.canonicalFrequency j : ℝ) : ℂ)

/-- Strict frequency separation gives distinct positive cusp bases. -/
theorem TranslationEigenbasis.canonicalCuspBase_injective {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Function.Injective E.canonicalCuspBase := by
  intro i j hij
  have hreal : Real.exp (-2 * Real.pi * E.canonicalFrequency i) =
      Real.exp (-2 * Real.pi * E.canonicalFrequency j) := by
    have hh := congrArg Complex.re hij
    change (Complex.exp ((-2 * Real.pi * E.canonicalFrequency i : ℝ) : ℂ)).re =
      (Complex.exp ((-2 * Real.pi * E.canonicalFrequency j : ℝ) : ℂ)).re at hh
    simpa only [Complex.exp_ofReal_re] using hh
  have hfreq : E.canonicalFrequency i = E.canonicalFrequency j := by
    have harg := Real.exp_injective hreal
    nlinarith [Real.pi_pos]
  exact E.canonicalFrequency_strictMono.injective hfreq

/-- The imaginary-sample matrix of the separated scalar exponentials is a row-scaled
Vandermonde matrix and hence nonsingular. -/
theorem TranslationEigenbasis.det_canonicalCuspBase_succPow_ne_zero {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Matrix.det (fun i j : Fin d ↦ E.canonicalCuspBase i ^ ((j : ℕ) + 1)) ≠ 0 := by
  let q : Fin d → ℂ := E.canonicalCuspBase
  have hq : Function.Injective q := E.canonicalCuspBase_injective
  have hV : Matrix.det (Matrix.vandermonde q) ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hq
  have hD : Matrix.det (Matrix.diagonal q) ≠ 0 := by
    simp only [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _
  have hfactor : (fun i j : Fin d ↦ q i ^ ((j : ℕ) + 1)) =
      Matrix.diagonal q * Matrix.vandermonde q := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ']
  rw [hfactor, Matrix.det_mul]
  exact mul_ne_zero hD hV

/-- Shifting every Vandermonde exponent by two preserves nonsingularity. -/
theorem TranslationEigenbasis.det_canonicalCuspBase_add_two_pow_ne_zero {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    Matrix.det (fun i j : Fin d ↦ E.canonicalCuspBase i ^ ((j : ℕ) + 2)) ≠ 0 := by
  let q : Fin d → ℂ := E.canonicalCuspBase
  let Q : Matrix (Fin d) (Fin d) ℂ := fun i j ↦ q i ^ ((j : ℕ) + 1)
  have hD : Matrix.det (Matrix.diagonal q) ≠ 0 := by
    simp only [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.exp_ne_zero _
  have hQ : Matrix.det Q ≠ 0 := E.det_canonicalCuspBase_succPow_ne_zero
  have hfactor : (fun i j : Fin d ↦ q i ^ ((j : ℕ) + 2)) =
      Matrix.diagonal q * Q := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Q, pow_succ']
  rw [hfactor, Matrix.det_mul]
  exact mul_ne_zero hD hQ

/-- The `j`th fixed sampling point on the positive imaginary axis. -/
noncomputable def TranslationEigenbasis.canonicalCuspSample {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (_E : TranslationEigenbasis ρ) (j : Fin d) : ℍ :=
  ⟨(((j : ℕ) + 2 : ℝ) : ℂ) * Complex.I, by
    have hj : 0 < ((j : ℕ) + 2 : ℝ) := by positivity
    simpa only [mul_im, ofReal_re, Complex.I_im, mul_one, ofReal_im, Complex.I_re, zero_mul,
      add_zero] using hj⟩

/-- A primitive integral bottom row.  This is the concrete index set for the left cosets of the
translation subgroup that occur in the Poincare series. -/
abbrev PrimitiveBottomRow :=
  {cd : Fin 2 → ℤ // IsCoprime (cd 0) (cd 1)}

/-- The positive horizontal primitive row. -/
def primitiveBottomRowOne : PrimitiveBottomRow :=
  ⟨![0, 1], by change IsCoprime (0 : ℤ) 1; exact isCoprime_one_right⟩

/-- The negative horizontal primitive row. -/
def primitiveBottomRowNegOne : PrimitiveBottomRow :=
  ⟨![0, -1], by
    change IsCoprime (0 : ℤ) (-1)
    exact (isCoprime_one_right : IsCoprime (0 : ℤ) 1).neg_right⟩

/-- The only primitive rows with vanishing lower-left entry are the two horizontal rows. -/
theorem PrimitiveBottomRow.eq_one_or_negOne_of_apply_zero (cd : PrimitiveBottomRow)
    (hc : cd.val 0 = 0) : cd = primitiveBottomRowOne ∨ cd = primitiveBottomRowNegOne := by
  have hd : IsUnit (cd.val 1) := by
    apply isCoprime_zero_left.mp
    rw [← hc]
    exact cd.property
  rcases Int.isUnit_iff.mp hd with hd | hd
  · left
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [primitiveBottomRowOne, hc, hd]
  · right
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [primitiveBottomRowNegOne, hc, hd]

/-- A primitive bottom row is nonzero. -/
theorem PrimitiveBottomRow.ne_zero (cd : PrimitiveBottomRow) : cd.val ≠ 0 := by
  intro h
  have h0 : cd.val 0 = 0 := by simpa using congrFun h (0 : Fin 2)
  have h1 : cd.val 1 = 0 := by simpa using congrFun h (1 : Fin 2)
  have hc := cd.property
  rw [h0, h1] at hc
  exact not_isCoprime_zero_zero hc

/-- The norm of a primitive bottom row is positive. -/
theorem PrimitiveBottomRow.norm_pos (cd : PrimitiveBottomRow) : 0 < ‖cd.val‖ :=
  norm_pos_iff.mpr cd.ne_zero

/-- Absorbing integral polynomial growth into an integral denominator weight gives the expected
real decay exponent. -/
theorem PrimitiveBottomRow.zpow_mul_pow_eq_rpow_sub (cd : PrimitiveBottomRow)
    (k : ℤ) (m : ℕ) :
    ‖cd.val‖ ^ (-k) * ‖cd.val‖ ^ m =
      ‖cd.val‖ ^ (-((k : ℝ) - (m : ℝ))) := by
  rw [← Real.rpow_intCast, ← Real.rpow_natCast]
  rw [← Real.rpow_add cd.norm_pos]
  congr 1
  push_cast
  ring

/-- A fixed determinant-one completion of a primitive bottom row. -/
noncomputable def PrimitiveBottomRow.completion (cd : PrimitiveBottomRow) : SL(2, ℤ) :=
  Classical.choose (cd.property.exists_SL2_row 1)

/-- Polynomial growth of the chosen primitive-row representatives.  The exponent is integral,
which is the form needed when it is absorbed into a sufficiently large integral weight. -/
def HasPolynomialCompletionGrowth {d : ℕ}
    (ρ : FullModularGroupRepresentation d) (m : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ cd : PrimitiveBottomRow,
    ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ ≤ C * ‖cd.val‖ ^ m

@[simp]
theorem PrimitiveBottomRow.completion_apply_one_zero (cd : PrimitiveBottomRow) :
    cd.completion 1 0 = cd.val 0 :=
  (Classical.choose_spec (cd.property.exists_SL2_row 1)).left

@[simp]
theorem PrimitiveBottomRow.completion_apply_one_one (cd : PrimitiveBottomRow) :
    cd.completion 1 1 = cd.val 1 :=
  (Classical.choose_spec (cd.property.exists_SL2_row 1)).right

@[simp]
theorem PrimitiveBottomRow.completion_inv_apply_one_zero (cd : PrimitiveBottomRow) :
    cd.completion⁻¹ 1 0 = -cd.val 0 := by
  change Matrix.adjugate (cd.completion : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
  rw [Matrix.adjugate_fin_two]
  simp

/-- Semisimple unitary translation spectrum forces polynomial growth of the canonical
primitive-row completions. -/
theorem TranslationEigenbasis.exists_polynomialCompletionGrowth {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ) :
    ∃ m : ℕ, ∃ C : ℝ, HasPolynomialCompletionGrowth ρ m C := by
  obtain ⟨m, C, hC, hbound⟩ := E.exists_opNorm_polynomial_lowerLeft_le
  refine ⟨m, C * 2 ^ m, mul_nonneg hC (pow_nonneg (by norm_num) _), ?_⟩
  intro cd
  have hcoord : ((Int.natAbs (cd.val 0) : ℕ) : ℝ) ≤ ‖cd.val‖ := by
    have h := norm_le_pi_norm cd.val (0 : Fin 2)
    rw [Int.norm_eq_abs] at h
    calc
      ((Int.natAbs (cd.val 0) : ℕ) : ℝ) = ((|cd.val 0| : ℤ) : ℝ) := Nat.cast_natAbs _
      _ = |((cd.val 0 : ℤ) : ℝ)| := Int.cast_abs
      _ ≤ ‖cd.val‖ := h
  have hnorm_one : (1 : ℝ) ≤ ‖cd.val‖ := by
    obtain ⟨i, hi⟩ : ∃ i, cd.val i ≠ 0 := by
      by_contra h
      apply cd.ne_zero
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    have hnat : 1 ≤ Int.natAbs (cd.val i) := (Int.natAbs_pos.mpr hi)
    have hcoord_i : ((Int.natAbs (cd.val i) : ℕ) : ℝ) ≤ ‖cd.val‖ := by
      have h := norm_le_pi_norm cd.val i
      rw [Int.norm_eq_abs] at h
      calc
        ((Int.natAbs (cd.val i) : ℕ) : ℝ) = ((|cd.val i| : ℤ) : ℝ) := Nat.cast_natAbs _
        _ = |((cd.val i : ℤ) : ℝ)| := Int.cast_abs
        _ ≤ ‖cd.val‖ := h
    have hnatR : (1 : ℝ) ≤ ((Int.natAbs (cd.val i) : ℕ) : ℝ) := by exact_mod_cast hnat
    exact hnatR.trans hcoord_i
  have hbase :
      ((max 1 (2 * Int.natAbs (cd.completion⁻¹ 1 0)) : ℕ) : ℝ) ≤
        2 * ‖cd.val‖ := by
    rw [cd.completion_inv_apply_one_zero, Int.natAbs_neg, Nat.cast_max,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    exact max_le (by linarith) (mul_le_mul_of_nonneg_left hcoord (by norm_num))
  calc
    ‖(ρ cd.completion⁻¹).toContinuousLinearMap‖ ≤
        C * ((max 1 (2 * Int.natAbs (cd.completion⁻¹ 1 0)) : ℕ) : ℝ) ^ m :=
      hbound cd.completion⁻¹
    _ ≤ C * (2 * ‖cd.val‖) ^ m := by gcongr
    _ = (C * 2 ^ m) * ‖cd.val‖ ^ m := by rw [mul_pow]; ring

/-- The automorphy denominator of the chosen completion only depends on its primitive bottom
row. -/
theorem PrimitiveBottomRow.denom_completion (cd : PrimitiveBottomRow) (τ : ℍ) :
    denom cd.completion τ = (cd.val 0 : ℂ) * (τ : ℂ) + cd.val 1 := by
  simp [denom]

/-- At every canonical sampling point above height one, every nonhorizontal primitive row has
automorphy denominator of norm strictly greater than one. -/
theorem PrimitiveBottomRow.one_lt_norm_denom_completion_canonicalCuspSample {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (cd : PrimitiveBottomRow) (hc : cd.val 0 ≠ 0) (j : Fin d) :
    1 < ‖denom cd.completion (E.canonicalCuspSample j)‖ := by
  rw [← Complex.one_lt_normSq_iff, cd.denom_completion]
  have hcabsZ : (1 : ℤ) ≤ |cd.val 0| := Int.one_le_abs hc
  have hcabsR : (1 : ℝ) ≤ |((cd.val 0 : ℤ) : ℝ)| := by exact_mod_cast hcabsZ
  have hj : (2 : ℝ) ≤ ((j : ℕ) + 2 : ℕ) := by exact_mod_cast (Nat.le_add_left 2 j)
  have hy : (0 : ℝ) ≤ ((j : ℕ) + 2 : ℕ) := by positivity
  have hprod : (2 : ℝ) ≤
      |((cd.val 0 : ℤ) : ℝ)| * (((j : ℕ) + 2 : ℕ) : ℝ) := by
    calc
      (2 : ℝ) = 1 * 2 := by ring
      _ ≤ |((cd.val 0 : ℤ) : ℝ)| * (((j : ℕ) + 2 : ℕ) : ℝ) :=
        mul_le_mul hcabsR hj (by norm_num) (abs_nonneg _)
  have him : (((cd.val 0 : ℂ) * (E.canonicalCuspSample j : ℂ) + cd.val 1)).im =
      ((cd.val 0 : ℤ) : ℝ) * (((j : ℕ) + 2 : ℕ) : ℝ) := by
    simp [TranslationEigenbasis.canonicalCuspSample]
  rw [Complex.normSq_apply, him]
  have himsq : (4 : ℝ) ≤
      (((cd.val 0 : ℤ) : ℝ) * (((j : ℕ) + 2 : ℕ) : ℝ)) ^ 2 := by
    have habs :
        |((cd.val 0 : ℤ) : ℝ) * (((j : ℕ) + 2 : ℕ) : ℝ)| =
          |((cd.val 0 : ℤ) : ℝ)| * (((j : ℕ) + 2 : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg hy]
    nlinarith [sq_abs (((cd.val 0 : ℤ) : ℝ) * (((j : ℕ) + 2 : ℕ) : ℝ))]
  nlinarith [sq_nonneg
    (((cd.val 0 : ℂ) * (E.canonicalCuspSample j : ℂ) + cd.val 1).re)]

/-- Every primitive-row denominator has norm at least one at a canonical sample. -/
theorem PrimitiveBottomRow.one_le_norm_denom_completion_canonicalCuspSample {d : ℕ}
    {ρ : FullModularGroupRepresentation d} (E : TranslationEigenbasis ρ)
    (cd : PrimitiveBottomRow) (j : Fin d) :
    1 ≤ ‖denom cd.completion (E.canonicalCuspSample j)‖ := by
  by_cases hc : cd.val 0 = 0
  · rcases cd.eq_one_or_negOne_of_apply_zero hc with rfl | rfl <;>
      simp [PrimitiveBottomRow.denom_completion, primitiveBottomRowOne,
        primitiveBottomRowNegOne]
  · exact (cd.one_lt_norm_denom_completion_canonicalCuspSample E hc j).le

/-- Right multiplication by a modular-group element permutes primitive bottom rows. -/
noncomputable def PrimitiveBottomRow.rightMul (γ : SL(2, ℤ)) :
    PrimitiveBottomRow ≃ PrimitiveBottomRow where
  toFun cd := ⟨cd.val ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ), cd.property.vecMulSL γ⟩
  invFun cd := ⟨cd.val ᵥ* (γ⁻¹ : SL(2, ℤ)).val, cd.property.vecMulSL γ⁻¹⟩
  left_inv cd := by
    apply Subtype.ext
    change (cd.val ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ*
      (γ⁻¹ : SL(2, ℤ)).val = cd.val
    rw [Matrix.vecMul_vecMul]
    have hmat : (γ : Matrix (Fin 2) (Fin 2) ℤ) * (γ⁻¹ : SL(2, ℤ)).val = 1 := by
      exact congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ))
        (mul_inv_cancel γ)
    rw [hmat]
    exact Matrix.vecMul_one cd.val
  right_inv cd := by
    apply Subtype.ext
    change (cd.val ᵥ* (γ⁻¹ : SL(2, ℤ)).val) ᵥ*
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = cd.val
    rw [Matrix.vecMul_vecMul]
    have hmat : (γ⁻¹ : SL(2, ℤ)).val * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      exact congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ))
        (inv_mul_cancel γ)
    rw [hmat]
    exact Matrix.vecMul_one cd.val

/-- Two determinant-one completions of the same primitive bottom row differ by a unique kind of
translation on the left.  Existence is all that the Poincare reindexing argument needs. -/
theorem exists_eq_T_zpow_mul_of_bottom_row_eq (A B : SL(2, ℤ))
    (h0 : A 1 0 = B 1 0) (h1 : A 1 1 = B 1 1) :
    ∃ n : ℤ, A = T ^ n * B := by
  let g : SL(2, ℤ) := A * B⁻¹
  have gc : g 1 0 = 0 := by
    simp only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl B]
    rw [h0, h1]
    change B 1 0 * B 1 1 + B 1 1 * (-B 1 0) = 0
    ring
  have gd : g 1 1 = 1 := by
    simp only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl B]
    rw [h0, h1]
    change B 1 0 * (-B 0 1) + B 1 1 * B 0 0 = 1
    have hdet := B.property
    rw [det_fin_two] at hdet
    linear_combination hdet
  have ga : g 0 0 = 1 := by
    have hg := g.property
    rw [det_fin_two, gc, gd] at hg
    simpa using hg
  have hg : g = T ^ (g 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ga, gc, gd, coe_T_zpow]
  refine ⟨g 0 1, ?_⟩
  calc
    A = g * B := by simp [g, mul_assoc]
    _ = T ^ (g 0 1) * B := congrArg (fun x : SL(2, ℤ) ↦ x * B) hg

/-- The chosen completion of the positive horizontal row is a translation. -/
theorem primitiveBottomRowOne_exists_completion_eq_T_zpow :
    ∃ n : ℤ, primitiveBottomRowOne.completion = T ^ n := by
  simpa using
    (exists_eq_T_zpow_mul_of_bottom_row_eq primitiveBottomRowOne.completion 1
      (by simp [primitiveBottomRowOne]) (by simp [primitiveBottomRowOne]))

/-- The chosen completion of the negative horizontal row is a translation followed by the
central element. -/
theorem primitiveBottomRowNegOne_exists_completion_eq_T_zpow_mul_negOne :
    ∃ n : ℤ, primitiveBottomRowNegOne.completion = T ^ n * (-1) := by
  exact exists_eq_T_zpow_mul_of_bottom_row_eq primitiveBottomRowNegOne.completion (-1)
    (by simp [primitiveBottomRowNegOne]) (by simp [primitiveBottomRowNegOne])

/-- The chosen completion after right reindexing agrees with the naively multiplied completion,
up to a translation on the left. -/
theorem PrimitiveBottomRow.exists_completion_rightMul_eq (cd : PrimitiveBottomRow)
    (γ : SL(2, ℤ)) :
    ∃ n : ℤ, (PrimitiveBottomRow.rightMul γ cd).completion =
      T ^ n * (cd.completion * γ) := by
  apply exists_eq_T_zpow_mul_of_bottom_row_eq
  · simp only [PrimitiveBottomRow.completion_apply_one_zero,
      PrimitiveBottomRow.rightMul, Equiv.coe_fn_mk]
    rw [Matrix.vecMul_apply_eq_sum, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> simp
  · simp only [PrimitiveBottomRow.completion_apply_one_one,
      PrimitiveBottomRow.rightMul, Equiv.coe_fn_mk]
    rw [Matrix.vecMul_apply_eq_sum, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    fin_cases j <;> simp

/-- The elementary exponential seed attached to a translation eigenvector. -/
noncomputable def poincareSeed {d : ℕ} (r : ℝ) (b : Fin d → ℂ) (τ : ℍ) : Fin d → ℂ :=
  Complex.exp (2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I) • b

/-- Every component of an exponential seed is holomorphic. -/
theorem poincareSeed_component_mdifferentiable {d : ℕ} (r : ℝ) (b : Fin d → ℂ)
    (j : Fin d) : MDiff fun τ ↦ poincareSeed r b τ j := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (2 * Real.pi * (r : ℂ) * z * Complex.I) * b j) := by
    fun_prop
  refine h.differentiableOn.congr ?_
  intro z hz
  simp [poincareSeed, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

/-- A seed with nonnegative frequency has norm at most the norm of its eigenvector. -/
theorem norm_poincareSeed_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (b : Fin d → ℂ) (τ : ℍ) : ‖poincareSeed r b τ‖ ≤ ‖b‖ := by
  unfold poincareSeed
  rw [norm_smul, Complex.norm_exp]
  have hre : (2 * Real.pi * (r : ℂ) * (τ : ℂ) * Complex.I).re =
      -(2 * Real.pi * r * τ.im) := by
    simp [mul_re, mul_im]
  rw [hre]
  have hnonneg : 0 ≤ 2 * Real.pi * r * τ.im := by positivity
  have hnonpos : -(2 * Real.pi * r * τ.im) ≤ 0 := neg_nonpos.mpr hnonneg
  calc
    Real.exp (-(2 * Real.pi * r * τ.im)) * ‖b‖ ≤ 1 * ‖b‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hnonpos) (norm_nonneg b)
    _ = ‖b‖ := one_mul _

end TauCeti
