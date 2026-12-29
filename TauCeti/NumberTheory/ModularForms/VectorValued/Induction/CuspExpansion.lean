/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.Induction.Forms
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.Analysis.Asymptotics.FiniteCoordinates
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
import TauCeti.Analysis.Complex.UpperHalfPlane.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Cusp expansions of induced vector-valued forms

For an arbitrary finite-index subgroup `Γ ≤ SL₂(ℤ)` whose induced translation operator is
semisimple, this module chooses an eigenbasis of that operator together with normalized shifts,
writes the induced form in those coordinates, and shows the result is a vector-valued weak form
for the matrix realization of the induced representation. Its gauged components are meromorphic
at the width-one cusp and expand in shifted Fourier series, with a common lower bound on the
Laurent support.

Nothing here refers to a level or to a scaling matrix. `ModularForms.VectorValued.ScaledInduction`
specializes every declaration to `Γ = Γ₀(M)` and the coefficient representation conjugated by
`diag(M, 1)`.

The shifts follow Calegari–Dimitrov–Tang, Remark 7.3.2, cited in `Induction.Basic`.
-/

public noncomputable section

open Asymptotics Filter Function Matrix Matrix.SpecialLinearGroup Set UpperHalfPlane
open TauCeti.UpperHalfPlane TauCeti.VectorValuedModularForm
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped Manifold MatrixGroups Topology

namespace TauCeti.RepresentationInduction

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex


variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The induced form written in arbitrary finite complex coordinates. -/
noncomputable def inducedCoordinateForm {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W)
    (hf : IsSlashCovariant k Γ σ f) (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    ℍ → ι → ℂ := fun τ ↦ e (inducedForm Γ k σ f hf τ)

/-- The coordinate form applies the supplied equivalence to the induced value. -/
theorem inducedCoordinateForm_apply {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm Γ k σ f hf e τ = e (inducedForm Γ k σ f hf τ) := by
  rfl

/-- The arbitrary coordinate form is the canonical right-coset coordinate form followed by the
chosen linear coordinate change. -/
theorem inducedCoordinateForm_eq_comp {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ)
    (σ : Representation ℂ Γ W) (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    inducedCoordinateForm Γ k σ f hf e = fun τ ↦
      ((Representation.indVEquivPi σ).symm.trans e)
        (Representation.indVEquivPi σ (inducedForm Γ k σ f hf τ)) := by
  funext τ
  simp [inducedCoordinateForm_apply]

/-- Translation by one acts on the induced form by the induced operator of `T`. -/
theorem inducedForm_translation (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f) (τ : ℍ) :
    inducedForm Γ k σ f hf ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation Γ σ ModularGroup.T (inducedForm Γ k σ f hf τ) := by
  have hfull := isSlashCovariant_inducedForm Γ k σ f hf
  rw [isSlashCovariant_iff] at hfull
  have hcov := congrFun
    (hfull (⟨ModularGroup.T, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  have hT : (SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T) • τ =
      (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  simpa [vslash_apply, UpperHalfPlane.denom, hT, inducedTopRepresentation_apply] using hcov

/-- Translation transported to the supplied coordinate carrier. -/
noncomputable def inducedCoordinateMonodromy {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  e.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
    ((inducedRepresentation Γ σ).asGroupHom ModularGroup.T) ≪≫ₗ e

/-- The coordinate monodromy is the conjugated induced translation operator. -/
theorem inducedCoordinateMonodromy_apply {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    (σ : Representation ℂ Γ W) (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) (v : ι → ℂ) :
    inducedCoordinateMonodromy Γ σ e v =
      e (inducedRepresentation Γ σ ModularGroup.T (e.symm v)) := by
  rfl

/-- The width-one monodromy equation holds in any supplied coordinate equivalence. -/
theorem inducedCoordinateForm_monodromy {ι : Type*} (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) (hf : IsSlashCovariant k Γ σ f)
    (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm Γ k σ f hf e ((1 : ℝ) +ᵥ τ) =
      inducedCoordinateMonodromy Γ σ e (inducedCoordinateForm Γ k σ f hf e τ) := by
  rw [inducedCoordinateForm_apply, inducedForm_translation, inducedCoordinateMonodromy_apply,
    inducedCoordinateForm_apply, e.symm_apply_apply]

/-- Arbitrary finite coordinates preserve holomorphy of an induced form. -/
theorem mdifferentiable_inducedCoordinateForm {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hhol : MDiff f) (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ) (inducedCoordinateForm Γ k σ f hf e) := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have hpi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, RightCosetIndex Γ → Z)
      (fun τ ↦ Representation.indVEquivPi σ (inducedForm Γ k σ f hf τ)) :=
    mdifferentiable_pi_space_iff.mpr fun q ↦ by
      simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
        mdifferentiable_inducedForm_coordinate Γ k σ f hf hhol (Quotient.out q)
  let c : (RightCosetIndex Γ → Z) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi σ).symm.trans e
  rw [inducedCoordinateForm_eq_comp]
  exact c.toLinearMap.comp_mdifferentiable hpi

/-- Arbitrary finite coordinates preserve rational-cusp exponential bounds of an induced form. -/
theorem exists_isBigO_exp_inducedCoordinateForm {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hgrowth : HasCuspExponentialGrowth k f)
    (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) (a b : ℝ) :
    ∃ C : ℝ, inducedCoordinateForm Γ k σ f hf e =O[atImInftyOnStrip a b]
      fun τ ↦ Real.exp (C * τ.im) := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  have hpi : ∃ C : ℝ, (fun τ ↦ Representation.indVEquivPi σ
      (inducedForm Γ k σ f hf τ)) =O[atImInftyOnStrip a b]
        fun τ ↦ Real.exp (C * τ.im) := by
    apply exists_isBigO_exp_pi_of_forall (fun τ : ℍ ↦ τ.im) (fun τ : ℍ ↦ τ.im_pos.le)
    intro q
    simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
      exists_isBigO_exp_inducedForm_coordinate Γ k σ f hf hgrowth q.out a b
  obtain ⟨C, hC⟩ := hpi
  let c : (RightCosetIndex Γ → Z) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi σ).symm.trans e
  rw [inducedCoordinateForm_eq_comp]
  exact ⟨C, c.toLinearMap.isBigO_comp hC⟩

/-- A chosen eigenbasis and normalized shifts for semisimple induced translation. -/
private noncomputable def inducedTranslationEigendata (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    { p : Module.Basis (Fin (Module.finrank ℂ (InducedCarrier Γ σ))) ℂ
          (InducedCarrier Γ σ) ×
        (Fin (Module.finrank ℂ (InducedCarrier Γ σ)) → ℂ) //
      (∀ j, (p.2 j).re ∈ Set.Ico 0 1) ∧
        ∀ j, inducedRepresentation Γ σ ModularGroup.T (p.1 j) =
          Complex.exp (2 * Real.pi * Complex.I * p.2 j) • p.1 j } :=
  Classical.choice (by
    have hu : IsUnit (inducedRepresentation Γ σ ModularGroup.T) :=
      ((inducedRepresentation Γ σ).asGroupHom ModularGroup.T).isUnit
    obtain ⟨b, r, hr, hb⟩ := Module.End.exists_basis_apply_eq_exp_smul_iff.mpr ⟨hu, hT⟩
    exact ⟨⟨(b, r), hr, hb⟩⟩)

/-- A chosen translation eigenbasis for an arbitrary induced representation. -/
noncomputable def inducedTranslationEigenbasis (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    Module.Basis (Fin (Module.finrank ℂ (InducedCarrier Γ σ))) ℂ (InducedCarrier Γ σ) :=
  (inducedTranslationEigendata Γ σ hT).val.1

/-- Normalized shifts for the chosen translation eigenbasis: the real part of each shift `r j`
lies in `[0, 1)`, and induced translation acts on the `j`th basis vector by `exp (2 π i * r j)`. -/
noncomputable def inducedTranslationShift (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    Fin (Module.finrank ℂ (InducedCarrier Γ σ)) → ℂ :=
  (inducedTranslationEigendata Γ σ hT).val.2

/-- The chosen shifts are normalized: their real parts lie in `[0, 1)`. -/
theorem inducedTranslationShift_re_mem_Ico (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    (inducedTranslationShift Γ σ hT j).re ∈ Set.Ico 0 1 :=
  (inducedTranslationEigendata Γ σ hT).property.1 j

/-- Induced translation acts diagonally in the chosen eigenbasis. -/
theorem inducedRepresentation_T_inducedTranslationEigenbasis (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    inducedRepresentation Γ σ ModularGroup.T (inducedTranslationEigenbasis Γ σ hT j) =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift Γ σ hT j) •
        inducedTranslationEigenbasis Γ σ hT j :=
  (inducedTranslationEigendata Γ σ hT).property.2 j

/-- The induced form in the chosen translation eigenbasis. -/
noncomputable def chosenInducedEigenCoordinateForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) [FiniteDimensional ℂ W] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    ℍ → Fin (Module.finrank ℂ (InducedCarrier Γ σ)) → ℂ :=
  inducedCoordinateForm Γ k σ f hf (inducedTranslationEigenbasis Γ σ hT).equivFun

/-- The chosen coordinates are the coefficients of the induced form in its translation basis. -/
theorem chosenInducedEigenCoordinateForm_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) [FiniteDimensional ℂ W] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) (τ : ℍ) :
    chosenInducedEigenCoordinateForm Γ k σ f hf hT τ =
      (inducedTranslationEigenbasis Γ σ hT).equivFun (inducedForm Γ k σ f hf τ) := by
  rfl

/-- Translation through the width-one cusp scales each chosen component by its eigenvalue. -/
theorem chosenInducedEigenCoordinateForm_translate (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel Γ)] (k : ℤ) (σ : Representation ℂ Γ W)
    (f : ℍ → W) [FiniteDimensional ℂ W] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) (τ : ℍ) :
    chosenInducedEigenCoordinateForm Γ k σ f hf hT ((1 : ℝ) +ᵥ τ) j =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift Γ σ hT j) *
        chosenInducedEigenCoordinateForm Γ k σ f hf hT τ j := by
  let b := inducedTranslationEigenbasis Γ σ hT
  let L := inducedRepresentation Γ σ ModularGroup.T
  have hdiag := (b.toMatrix_eq_diagonal_iff b L _).mpr
    (inducedRepresentation_T_inducedTranslationEigenbasis Γ σ hT)
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L (inducedForm Γ k σ f hf τ)) j
  rw [hdiag, Matrix.mulVec_diagonal] at h
  simpa only [chosenInducedEigenCoordinateForm_apply, inducedForm_translation,
    ← Module.Basis.equivFun_apply] using h.symm

/-- The induced representation as matrices in the chosen translation eigenbasis. -/
noncomputable def chosenInducedMatrixRepresentation (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    SL(2, ℤ) →* GL (Fin (Module.finrank ℂ (InducedCarrier Γ σ))) ℂ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (inducedTranslationEigenbasis Γ σ hT)).toMonoidHom).comp
    (inducedRepresentation Γ σ).asGroupHom

/-- The chosen matrix representation evaluates to the matrix of the induced action. -/
@[simp]
theorem chosenInducedMatrixRepresentation_coe_apply (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (g : SL(2, ℤ)) :
    (chosenInducedMatrixRepresentation Γ σ hT g :
      Matrix (Fin (Module.finrank ℂ (InducedCarrier Γ σ)))
        (Fin (Module.finrank ℂ (InducedCarrier Γ σ))) ℂ) =
      LinearMap.toMatrix (inducedTranslationEigenbasis Γ σ hT)
        (inducedTranslationEigenbasis Γ σ hT) (inducedRepresentation Γ σ g) := by
  rfl

/-- The chosen shifts form an exponent for the induced matrix representation. -/
theorem isExponent_chosenInducedMatrixRepresentation (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    IsExponent (chosenInducedMatrixRepresentation Γ σ hT) (inducedTranslationShift Γ σ hT) := by
  rw [isExponent_iff, chosenInducedMatrixRepresentation_coe_apply]
  exact ((inducedTranslationEigenbasis Γ σ hT).toMatrix_eq_diagonal_iff
    (inducedTranslationEigenbasis Γ σ hT) (inducedRepresentation Γ σ ModularGroup.T) _).mpr
      (inducedRepresentation_T_inducedTranslationEigenbasis Γ σ hT)

/-- Each chosen eigencomponent of an induced form is holomorphic. -/
theorem mdifferentiable_chosenInducedEigenCoordinateForm_component {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z) [FiniteDimensional ℂ Z]
    (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) (hhol : MDiff f) :
    MDiff (fun τ ↦ chosenInducedEigenCoordinateForm Γ k σ f hf hT τ j) :=
  mdifferentiable_pi_space_iff.mp (mdifferentiable_inducedCoordinateForm Γ k σ f hf hhol
    (inducedTranslationEigenbasis Γ σ hT).equivFun) j

/-- All finite coordinates of an induced form obey one exponential bound on the width-one strip. -/
theorem exists_forall_norm_inducedCoordinateForm_apply_le_mul_exp {ι Z : Type*} [Finite ι]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z) [FiniteDimensional ℂ Z]
    (hf : IsSlashCovariant k Γ σ f) (hgrowth : HasCuspExponentialGrowth k f)
    (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc 0 1 →
      ‖inducedCoordinateForm Γ k σ f hf e τ j‖ ≤ A * Real.exp (C * τ.im) := by
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨C, hC⟩ := exists_isBigO_exp_inducedCoordinateForm Γ k σ f hf hgrowth e 0 1
  obtain ⟨A, Y, hA, hbound⟩ := exists_forall_norm_apply_le_mul_exp_of_isBigO hC
  exact ⟨C, A, Y, hA, hbound⟩

/-- The chosen coordinates of an arbitrary induced form satisfy the vector weak-form API. -/
theorem isVectorWeakForm_chosenInducedEigenCoordinateForm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z)
    [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (hhol : MDiff f) (hgrowth : HasCuspExponentialGrowth k f) :
    IsVectorWeakForm k (chosenInducedMatrixRepresentation Γ σ hT)
      (chosenInducedEigenCoordinateForm Γ k σ f hf hT) where
  mdifferentiable i := mdifferentiable_pi_space_iff.mp
    (mdifferentiable_inducedCoordinateForm Γ k σ f hf hhol
      (inducedTranslationEigenbasis Γ σ hT).equivFun) i
  slash_eq γ i := by
    funext τ
    let b := inducedTranslationEigenbasis Γ σ hT
    have hcov := congrFun
      (isSlashCovariant_iff.mp (isSlashCovariant_inducedForm Γ k σ f hf)
        (⟨γ, Subgroup.mem_top γ⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
    have hi := congrArg (fun x ↦ b.repr x i) hcov
    rw [vslash_apply, inducedTopRepresentation_apply] at hi
    rw [ModularForm.SL_slash_apply]
    simpa only [chosenInducedEigenCoordinateForm, inducedCoordinateForm, b, map_smul,
      smul_apply, smul_eq_mul, mul_comm, Module.Basis.equivFun_apply,
      chosenInducedMatrixRepresentation_coe_apply, LinearMap.toMatrix_mulVec_repr] using hi
  exists_bound i a b C hC := by
    obtain ⟨B, hB⟩ := exists_isBigO_exp_inducedCoordinateForm Γ k σ f hf hgrowth
      (inducedTranslationEigenbasis Γ σ hT).equivFun a b
    have hi : (fun τ ↦ chosenInducedEigenCoordinateForm Γ k σ f hf hT τ i)
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (B * τ.im) :=
      (LinearMap.proj i :
        (Fin (Module.finrank ℂ (InducedCarrier Γ σ)) → ℂ) →ₗ[ℂ] ℂ).isBigO_comp hB
    exact exists_norm_le_mul_exp_of_isBigO_of_continuous hi
      (mdifferentiable_pi_space_iff.mp
        (mdifferentiable_inducedCoordinateForm Γ k σ f hf hhol
          (inducedTranslationEigenbasis Γ σ hT).equivFun) i).continuous C hC

/-- Every chosen gauged eigencomponent of an arbitrary induced form is meromorphic at the cusp. -/
theorem meromorphicAt_cuspFunction_gaugeComponent_chosenInducedEigenCoordinateForm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (hhol : MDiff f) (hgrowth : HasCuspExponentialGrowth k f)
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    MeromorphicAt (cuspFunction 1 (gaugeComponent (inducedTranslationShift Γ σ hT)
      (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j)) 0 :=
  (isVectorWeakForm_chosenInducedEigenCoordinateForm Γ k σ f hf hT hhol hgrowth)
    |>.meromorphicAt_cuspFunction_gaugeComponent
      (isExponent_chosenInducedMatrixRepresentation Γ σ hT) j

/-- The shifted Fourier series of every chosen eigencomponent sums to that component high in the
upper half-plane. -/
theorem eventually_hasSum_chosenInducedEigenCoordinateForm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (hhol : MDiff f) (hgrowth : HasCuspExponentialGrowth k f)
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ gaugeCoeff (inducedTranslationShift Γ σ hT)
        (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j n *
          Complex.exp (2 * Real.pi * Complex.I * (inducedTranslationShift Γ σ hT j + n) *
            (τ : ℂ)))
      (chosenInducedEigenCoordinateForm Γ k σ f hf hT τ j) :=
  (isVectorWeakForm_chosenInducedEigenCoordinateForm Γ k σ f hf hT hhol hgrowth)
    |>.hasSum_gaugeCoeff (isExponent_chosenInducedMatrixRepresentation Γ σ hT) j

/-- A finite Laurent twist of a chosen gauged eigencomponent is a locally uniformly convergent
power series on a disc at the width-one cusp. -/
theorem exists_locallyUniform_twistedExpansion_chosenInducedEigenCoordinateForm
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (hhol : MDiff f) (hgrowth : HasCuspExponentialGrowth k f)
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    ∃ (twist : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction 1 fun τ ↦ Function.Periodic.qParam 1 τ ^ twist *
          gaugeComponent (inducedTranslationShift Γ σ hT)
            (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j τ) p 0 r ∧
      UpperHalfPlane.laurentQExpansion 1 (gaugeComponent (inducedTranslationShift Γ σ hT)
          (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j) =
        HahnSeries.single (-(twist : ℤ)) 1 *
          (UpperHalfPlane.qExpansion 1 fun τ ↦ Function.Periodic.qParam 1 τ ^ twist *
            gaugeComponent (inducedTranslationShift Γ σ hT)
              (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction 1 fun τ ↦ Function.Periodic.qParam 1 τ ^ twist *
          gaugeComponent (inducedTranslationShift Γ σ hT)
            (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j τ)
        atTop (Metric.eball 0 r) := by
  have hmero := meromorphicAt_cuspFunction_gaugeComponent_chosenInducedEigenCoordinateForm
    Γ k σ f hf hT hhol hgrowth j
  obtain ⟨twist, htwist⟩ := TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction
    1 (gaugeComponent (inducedTranslationShift Γ σ hT)
      (chosenInducedEigenCoordinateForm Γ k σ f hf hT) j)
  obtain ⟨p, r, hp⟩ := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero htwist
  exact ⟨twist, p, r, hp, UpperHalfPlane.laurentQExpansion_eq one_pos hmero htwist,
    by simpa using hp.tendstoLocallyUniformlyOn⟩

/-- One integer bounds the Laurent support of every gauged chosen eigencomponent from below. -/
theorem exists_forall_coeff_laurentQExpansion_gaugeComponent_eq_zero
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [DecidableRel (QuotientGroup.rightRel Γ)]
    (k : ℤ) (σ : Representation ℂ Γ Z)
    (f : ℍ → Z) [FiniteDimensional ℂ Z] (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    ∃ N : ℤ, ∀ i n, n < N →
      (UpperHalfPlane.laurentQExpansion 1 (gaugeComponent (inducedTranslationShift Γ σ hT)
        (chosenInducedEigenCoordinateForm Γ k σ f hf hT) i)).coeff n = 0 := by
  obtain ⟨N, hN⟩ := Finite.exists_ge fun i ↦ (UpperHalfPlane.laurentQExpansion 1
    (gaugeComponent (inducedTranslationShift Γ σ hT)
      (chosenInducedEigenCoordinateForm Γ k σ f hf hT) i)).order
  exact ⟨N, fun i n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le (hN i))⟩

end TauCeti.RepresentationInduction
