/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.ScaledInduction.Forms
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.Analysis.Asymptotics.FiniteCoordinates
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Complex.UpperHalfPlane.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.Diagonal
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-!
# Cusp expansions of scaled induced forms

This file constructs width-one cusp data from a chosen eigenbasis of the translation
operator of the induced form. The resulting coordinate expansions have a common finite
lower support bound. The identity block is described by `inducedForm_one` in `Forms`.
The q-parameter transformation under scaling is `TauCeti.qParam_scaleGL_smul`.

The shifts use Calegari–Dimitrov–Tang, Remark 7.3.2, cited in `Basic`.

-/

public noncomputable section

open Asymptotics Filter Function Matrix Matrix.SpecialLinearGroup Set UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open scoped Manifold MatrixGroups Topology

namespace TauCeti.ScaledRepresentationInduction

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Translation by one acts on the induced form by the induced operator of `T`. -/
theorem inducedForm_translation (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation M ρ ModularGroup.T (inducedForm M k ρ F hF τ) := by
  have hfull := inducedForm_covariant M k ρ F hF
  rw [isSlashCovariant_iff] at hfull
  have hcov := congrFun
    (hfull
      (⟨ModularGroup.T, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  have hT : (SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T) • τ =
      (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  simpa [vslash_apply, UpperHalfPlane.denom, hT, inducedTopRepresentation_apply] using hcov

/-- The induced form expressed via a supplied coordinate equivalence. -/
noncomputable def inducedCoordinateForm {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) : ℍ → (ι → ℂ) :=
  fun τ ↦ e (inducedForm M k ρ F hF τ)

/-- Applying the coordinate form applies the supplied equivalence to the induced value. -/
theorem inducedCoordinateForm_apply {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm M k ρ F hF e τ = e (inducedForm M k ρ F hF τ) := by
  rfl

/-- Translation transported to the supplied coordinate carrier. -/
noncomputable def inducedCoordinateMonodromy {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  e.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
    ((inducedRepresentation M ρ).asGroupHom ModularGroup.T) ≪≫ₗ e

/-- The coordinate monodromy is the conjugated induced translation operator. -/
theorem inducedCoordinateMonodromy_apply {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (v : ι → ℂ) :
    inducedCoordinateMonodromy M ρ e v =
      e (inducedRepresentation M ρ ModularGroup.T (e.symm v)) := by
  rfl

/-- The width-one monodromy equation holds in any supplied coordinate equivalence. -/
theorem inducedCoordinateForm_monodromy {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm M k ρ F hF e ((1 : ℝ) +ᵥ τ) =
      inducedCoordinateMonodromy M ρ e (inducedCoordinateForm M k ρ F hF e τ) := by
  rw [inducedCoordinateForm_apply, inducedForm_translation, inducedCoordinateMonodromy_apply,
    inducedCoordinateForm_apply, e.symm_apply_apply]

/-- Coordinatewise holomorphy assembles into holomorphy of the complete finite
right-coset coordinate vector. -/
theorem mdifferentiable_indVEquivPi_inducedForm (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, RightCosetIndex M → V)
      (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
        (inducedForm M k ρ F hF τ)) := by
  classical
  exact mdifferentiable_pi_space_iff.mpr fun q ↦ by
    simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
      inducedForm_coordinate_mdifferentiable M k ρ F hF hhol (Quotient.out q)

/-- An arbitrary finite coordinate equivalence preserves holomorphy of the induced form. -/
theorem inducedCoordinateForm_mdifferentiable {ι : Type*} [Fintype ι]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ)
      (inducedCoordinateForm M k ρ F hF e) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e
  have hh := mdifferentiable_linearEquiv_comp c
    (mdifferentiable_indVEquivPi_inducedForm M k ρ F hF hhol)
  convert hh using 1
  funext τ
  simp only [inducedCoordinateForm, c, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- The induced form in finite right-coset coordinates has an exponential bound on each strip. -/
theorem indVEquivPi_inducedForm_isBigO_exp
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
      (inducedForm M k ρ F (scale_covariant M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  apply finite_pi_isBigO_exp_of_each (fun τ : ℍ ↦ τ.im) (fun τ : ℍ ↦ τ.im_pos.le)
  intro q
  simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
    inducedForm_coordinate_exponentialGrowth_of_original M k ρ F hF hgrowth q.out a b

/-- The induced form has an exponential bound on each strip in any finite coordinates. -/
theorem inducedCoordinateForm_exponentialGrowth_of_original
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (a b : ℝ) :
    ∃ C : ℝ, inducedCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    indVEquivPi_inducedForm_isBigO_exp M k ρ F hF hgrowth a b
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e
  refine ⟨C, ?_⟩
  convert isBigO_linearEquiv_comp c hC using 1
  funext τ
  simp [inducedCoordinateForm, c]

/-- The finite coordinates of the induced form share an exponential bound on the width-one strip. -/
theorem inducedCoordinateForm_components_expBoundedOnStrip_of_original
    {ι : Type*} [Finite ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Ico 0 1 →
      ‖inducedCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ j‖ ≤
        A * Real.exp (C * τ.im) := by
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨C, hC⟩ :=
    inducedCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth e 0 1
  obtain ⟨A, Y, hA, hbound⟩ := finite_pi_components_literal_exp_bound hC
  exact ⟨C, A, Y, hA, fun j τ hτ hstrip ↦ hbound j τ hτ ⟨hstrip.1, hstrip.2.le⟩⟩

/-- Choose a basis and its normalized exponents together from the diagonalization theorem. -/
noncomputable def inducedTranslationBasis
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    { p : Module.Basis (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ (InducedCarrier M ρ) ×
        (Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ) //
      (∀ j, (p.2 j).re ∈ Set.Ico 0 1) ∧
        ∀ j, inducedRepresentation M ρ ModularGroup.T (p.1 j) =
          Complex.exp (2 * Real.pi * Complex.I * p.2 j) • p.1 j } :=
  Classical.choice (by
    have hu : IsUnit (inducedRepresentation M ρ ModularGroup.T) :=
      ((inducedRepresentation M ρ).asGroupHom ModularGroup.T).isUnit
    obtain ⟨b, r, hr, hb⟩ := Module.End.exists_basis_apply_eq_exp_smul_iff.mpr
      ⟨hu, inducedRepresentation_translation_isSemisimple M ρ hT⟩
    exact ⟨⟨(b, r), hr, hb⟩⟩)

/-- The shifts of the chosen basis have real parts in `[0, 1)`. -/
theorem inducedTranslationBasis_shift_re (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V]
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    ((inducedTranslationBasis M ρ hT).val.2 j).re ∈ Set.Ico 0 1 :=
  (inducedTranslationBasis M ρ hT).property.1 j

/-- Induced translation acts on the chosen basis by the exponentials of its shifts. -/
theorem inducedTranslationBasis_eigenvector (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V]
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    inducedRepresentation M ρ ModularGroup.T ((inducedTranslationBasis M ρ hT).val.1 j) =
      Complex.exp (2 * Real.pi * Complex.I * (inducedTranslationBasis M ρ hT).val.2 j) •
        (inducedTranslationBasis M ρ hT).val.1 j :=
  (inducedTranslationBasis M ρ hT).property.2 j

/-- The induced form expressed in the chosen translation eigenbasis. -/
noncomputable def chosenInducedEigenCoordinateForm
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ℍ → Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  inducedCoordinateForm M k ρ F hF
    (inducedTranslationBasis M ρ hT).val.1.equivFun

/-- The chosen coordinates give the coefficients of the induced form in its translation basis. -/
theorem chosenInducedEigenCoordinateForm_apply
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT τ =
      (inducedTranslationBasis M ρ hT).val.1.equivFun (inducedForm M k ρ F hF τ) := by
  rfl

section Eigencomponents

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
  (F : ℍ → V) [FiniteDimensional ℂ V]
  (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (scale M F))
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
  (j : Fin (Module.finrank ℂ (InducedCarrier M ρ)))

local notation "shift" => Prod.snd (Subtype.val (inducedTranslationBasis M ρ hT)) j

/-- Translation through the width-one cusp acts on the chosen component by its eigenvalue. -/
theorem chosenInducedEigenCoordinateForm_translate (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT ((1 : ℝ) +ᵥ τ) j =
      Complex.exp (2 * Real.pi * Complex.I * shift) *
        chosenInducedEigenCoordinateForm M k ρ F hF hT τ j := by
  let b := (inducedTranslationBasis M ρ hT).val.1
  let L := inducedRepresentation M ρ ModularGroup.T
  have hdiag := (b.toMatrix_eq_diagonal_iff b L _).mpr
    (inducedTranslationBasis M ρ hT).property.2
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L (inducedForm M k ρ F hF τ)) j
  rw [hdiag, Matrix.mulVec_diagonal] at h
  simpa only [chosenInducedEigenCoordinateForm_apply, inducedForm_translation,
    ← Module.Basis.equivFun_apply] using h.symm

/-- The chosen induced eigencomponent is holomorphic. -/
theorem chosenInducedEigenCoordinateForm_component_mdifferentiable (hhol : MDiff F) :
    MDiff (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F hF hT τ j) := by
  have hwhole := inducedCoordinateForm_mdifferentiable M k ρ F hF hhol
    (inducedTranslationBasis M ρ hT).val.1.equivFun
  exact mdifferentiable_pi_space_iff.mp hwhole j

/-- The width-one exponent gauge of a chosen eigencomponent of the induced form. -/
noncomputable def chosenInducedEigenCoordinateGauge : ℍ → ℂ :=
  TauCeti.UpperHalfPlane.exponentGauge 1 shift
    (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F hF hT τ j)

/-- The gauge is the native exponent gauge on the chosen eigencomponent. -/
theorem chosenInducedEigenCoordinateGauge_eq :
    chosenInducedEigenCoordinateGauge M k ρ F hF hT j =
      TauCeti.UpperHalfPlane.exponentGauge 1 shift
        (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F hF hT τ j) := by
  rfl

/-- The gauged induced eigencomponent is periodic of period one. -/
theorem chosenInducedEigenCoordinateGauge_periodic :
    Function.Periodic
      (chosenInducedEigenCoordinateGauge M k ρ F hF hT j ∘ UpperHalfPlane.ofComplex) 1 := by
  rw [chosenInducedEigenCoordinateGauge_eq, ← Complex.ofReal_one]
  exact (TauCeti.UpperHalfPlane.periodic_exponentGauge_comp_ofComplex_iff
    (h := 1) one_ne_zero).2 (chosenInducedEigenCoordinateForm_translate M k ρ F hF hT j)

end Eigencomponents

section CuspExpansion

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
  (F : ℍ → V) [FiniteDimensional ℂ V]
  (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
    (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
  (j : Fin (Module.finrank ℂ (InducedCarrier M ρ)))

local notation "scaleCov" => scale_covariant M k ρ F hF
local notation "shift" => Prod.snd (Subtype.val (inducedTranslationBasis M ρ hT)) j
local notation "component" => fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F scaleCov hT τ j
local notation "gauge" => chosenInducedEigenCoordinateGauge M k ρ F scaleCov hT j

private theorem chosenInducedEigenCoordinateGauge_isBigO (hgrowth : HasCuspExponentialGrowth k F) :
    ∃ C : ℝ, gauge =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  let b := (inducedTranslationBasis M ρ hT).val.1
  obtain ⟨C, A, Y, _, hbound⟩ :=
    inducedCoordinateForm_components_expBoundedOnStrip_of_original M k ρ F hF hgrowth b.equivFun
  let r := shift
  let K := Real.exp (2 * Real.pi * |r.im|)
  refine ⟨C + 2 * Real.pi * r.re, IsBigO.of_bound (A * K) ?_⟩
  have hy : ∀ᶠ τ : ℍ in atImInfty, Y ≤ τ.im :=
    (atImInfty_mem _).mpr ⟨Y, fun _ hτ ↦ hτ⟩
  filter_upwards [hy] with τ hτ
  -- Move horizontally by an integer period so the strip bound applies at the original height.
  let n : ℤ := -⌊τ.re⌋
  let z : ℍ := (n : ℝ) +ᵥ τ
  have him : z.im = τ.im := by simp [z]
  have hre : z.re = Int.fract τ.re := by
    simp [z, n, Int.fract, sub_eq_add_neg, add_comm]
  have hz : z.re ∈ Ico 0 1 := hre ▸ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hp := (chosenInducedEigenCoordinateGauge_periodic M k ρ F scaleCov hT j).int_mul n
  have hp' : Periodic (gauge ∘ UpperHalfPlane.ofComplex) ((n : ℝ) : ℂ) := by
    simpa only [mul_one, Complex.ofReal_intCast] using hp
  have hgz : gauge z = gauge τ := UpperHalfPlane.periodic_comp_ofComplex_iff.mp hp' τ
  have hb : ‖(component) z‖ ≤ A * Real.exp (C * z.im) := hbound j z (him.symm ▸ hτ) hz
  have hr : r.im * z.re ≤ |r.im| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hz.1).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg r.im))
  have hexp : (-(2 * (Real.pi : ℂ) * Complex.I * r * (z : ℂ))).re =
      2 * Real.pi * (r.re * z.im + r.im * z.re) := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    ring
  rw [← hgz, chosenInducedEigenCoordinateGauge_eq, TauCeti.UpperHalfPlane.exponentGauge_apply,
    Complex.ofReal_one, div_one, norm_mul, Complex.norm_exp, hexp, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (2 * Real.pi * (r.re * z.im + |r.im|)) * (A * Real.exp (C * z.im)) := by
      gcongr
    _ = (A * K) * Real.exp ((C + 2 * Real.pi * r.re) * τ.im) := by
      rw [him, show 2 * Real.pi * (r.re * τ.im + |r.im|) =
        2 * Real.pi * |r.im| + 2 * Real.pi * r.re * τ.im by ring,
        Real.exp_add, show (C + 2 * Real.pi * r.re) * τ.im =
          C * τ.im + 2 * Real.pi * r.re * τ.im by ring, Real.exp_add]
      dsimp [K]
      ring

/-- Each gauged eigencomponent descends to a function meromorphic at the width-one cusp. -/
theorem chosenInducedEigenCoordinateForm_gauge_meromorphic
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    MeromorphicAt (cuspFunction 1 gauge) 0 := by
  obtain ⟨C, hC⟩ := chosenInducedEigenCoordinateGauge_isBigO M k ρ F hF hT j hgrowth
  refine TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_isBigO_exp one_pos
    (chosenInducedEigenCoordinateGauge_periodic M k ρ F scaleCov hT j) (.of_forall ?_) hC
  have hg : MDiff (fun τ : ℍ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * shift * (τ : ℂ)))) :=
    Complex.differentiable_exp.comp_mdifferentiable
      ((mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe).neg)
  have hgauge : gauge =
      (fun τ : ℍ ↦ Complex.exp (-(2 * Real.pi * Complex.I * shift * (τ : ℂ)))) * component := by
    funext τ
    simp only [chosenInducedEigenCoordinateGauge_eq, TauCeti.UpperHalfPlane.exponentGauge_apply,
      Complex.ofReal_one, div_one, Pi.mul_apply]
  rw [hgauge]
  exact hg.mul (chosenInducedEigenCoordinateForm_component_mdifferentiable
    M k ρ F scaleCov hT j hhol)

/-- Each shifted Laurent series sums to its chosen eigencomponent for sufficiently large
imaginary part. See `chosenInducedEigenCoordinateForm_exists_locallyUniform_twistedExpansion`
for the locally uniform expansion after a finite twist. -/
theorem chosenInducedEigenCoordinateForm_eventually_hasSum_component
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I * shift * (τ : ℂ) / 1) *
        ((UpperHalfPlane.laurentQExpansion 1 gauge).coeff n *
          Function.Periodic.qParam 1 τ ^ n))
      ((component) τ) := by
  have h := UpperHalfPlane.hasSum_laurentQExpansion one_pos
    (chosenInducedEigenCoordinateGauge_periodic M k ρ F scaleCov hT j)
    (chosenInducedEigenCoordinateForm_gauge_meromorphic M k ρ F hF hT j hhol hgrowth)
  filter_upwards [h] with τ hτ
  have hsum := hτ.mul_left (Complex.exp (2 * Real.pi * Complex.I * shift * (τ : ℂ) / (1 : ℝ)))
  simp only [chosenInducedEigenCoordinateGauge_eq] at hsum ⊢
  rw [TauCeti.UpperHalfPlane.exp_mul_exponentGauge] at hsum
  simpa only [Complex.ofReal_one] using hsum

/-- A finite Laurent twist of the chosen eigencomponent's gauge gives a locally uniformly
convergent power series on a disc at the cusp. -/
theorem chosenInducedEigenCoordinateForm_exists_locallyUniform_twistedExpansion
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    ∃ (twist : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction 1 fun τ ↦ Function.Periodic.qParam 1 τ ^ twist * gauge τ) p 0 r ∧
      UpperHalfPlane.laurentQExpansion 1 gauge =
        HahnSeries.single (-(twist : ℤ)) 1 *
          (UpperHalfPlane.qExpansion 1 fun τ ↦
            Function.Periodic.qParam 1 τ ^ twist * gauge τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction 1 fun τ ↦ Function.Periodic.qParam 1 τ ^ twist * gauge τ)
        atTop (Metric.eball 0 r) := by
  have hmero := chosenInducedEigenCoordinateForm_gauge_meromorphic M k ρ F hF hT j hhol hgrowth
  obtain ⟨twist, htwist⟩ :=
    TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 gauge
  obtain ⟨p, r, hp⟩ := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero htwist
  exact ⟨twist, p, r, hp, UpperHalfPlane.laurentQExpansion_eq one_pos hmero htwist,
    by simpa using hp.tendstoLocallyUniformlyOn⟩

/-- The chosen components share one lower bound for their nonzero Laurent coefficients. -/
theorem chosenInducedEigenCoordinateForm_exists_common_lowerBound :
    ∃ N : ℤ, ∀ i n, n < N →
      (UpperHalfPlane.laurentQExpansion 1 (chosenInducedEigenCoordinateGauge
        M k ρ F scaleCov hT i)).coeff n = 0 := by
  let v := fun i ↦ (UpperHalfPlane.laurentQExpansion 1
    (chosenInducedEigenCoordinateGauge M k ρ F scaleCov hT i)).order
  refine ⟨-∑ i, |v i|, fun i n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le ?_)⟩
  exact (neg_le_neg <| Finset.single_le_sum
    (fun q _ ↦ abs_nonneg (v q)) (Finset.mem_univ i)).trans (neg_abs_le _)

end CuspExpansion

end TauCeti.ScaledRepresentationInduction
