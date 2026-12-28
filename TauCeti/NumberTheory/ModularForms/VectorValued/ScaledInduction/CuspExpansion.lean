/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.ScaledInduction.Forms
public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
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
open TauCeti.PrincipalPartsOfVectorValuedModularForms
open scoped Manifold MatrixGroups Topology

namespace TauCeti.ScaledRepresentationInduction

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-! ### Cusp expansion for arbitrary finite-index induction -/

section GeneralClassical

/-- Classical decidability of the right coset relation, used to index coset representatives. -/
local instance instDecidableRelRightRel (S : Subgroup SL(2, ℤ)) :
    DecidableRel (QuotientGroup.rightRel S) :=
  Classical.decRel _

namespace General

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The induced form written in arbitrary finite complex coordinates. -/
noncomputable def inducedCoordinateForm {ι : Type*} (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ W) (f : ℍ → W)
    (hf : IsSlashCovariant k Γ σ f) (e : InducedCarrier Γ σ ≃ₗ[ℂ] (ι → ℂ)) :
    ℍ → ι → ℂ := fun τ ↦ e (inducedForm Γ k σ f hf τ)

/-- Arbitrary finite coordinates preserve holomorphy of an induced form. -/
theorem mdifferentiable_inducedCoordinateForm {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ Z)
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
  change MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ) (fun τ ↦ e (inducedForm Γ k σ f hf τ))
  simpa [inducedCoordinateForm, c] using c.toLinearMap.comp_mdifferentiable hpi

/-- Arbitrary finite coordinates preserve rational-cusp exponential bounds of an induced form. -/
theorem exists_isBigO_exp_inducedCoordinateForm {ι Z : Type*} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ Z)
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
  refine ⟨C, ?_⟩
  simpa [inducedCoordinateForm, c] using c.toLinearMap.isBigO_comp hC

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

/-- Normalized shifts for the chosen translation eigenbasis. -/
noncomputable def inducedTranslationShift (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :
    Fin (Module.finrank ℂ (InducedCarrier Γ σ)) → ℂ :=
  (inducedTranslationEigendata Γ σ hT).val.2

/-- Induced translation acts diagonally in the chosen eigenbasis. -/
theorem inducedTranslationEigenbasis_eigenvector (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (σ : Representation ℂ Γ W) [FiniteDimensional ℂ W]
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier Γ σ))) :
    inducedRepresentation Γ σ ModularGroup.T (inducedTranslationEigenbasis Γ σ hT j) =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift Γ σ hT j) •
        inducedTranslationEigenbasis Γ σ hT j :=
  (inducedTranslationEigendata Γ σ hT).property.2 j

/-- The induced form in the chosen translation eigenbasis. -/
noncomputable def chosenInducedEigenCoordinateForm (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (k : ℤ) (σ : Representation ℂ Γ W) (f : ℍ → W) [FiniteDimensional ℂ W]
    (hf : IsSlashCovariant k Γ σ f)
    (hT : Module.End.IsSemisimple (inducedRepresentation Γ σ ModularGroup.T)) :=
  inducedCoordinateForm Γ k σ f hf (inducedTranslationEigenbasis Γ σ hT).equivFun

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
      (inducedTranslationEigenbasis_eigenvector Γ σ hT)

/-- The chosen coordinates of an arbitrary induced form satisfy the vector weak-form API. -/
theorem isVectorWeakForm_chosenInducedEigenCoordinateForm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (Γ : Subgroup SL(2, ℤ))
    [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ Z) (f : ℍ → Z)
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
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ Z)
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
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (k : ℤ) (σ : Representation ℂ Γ Z)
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

end General

end GeneralClassical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Translation by one acts on the induced form by the induced operator of `T`. -/
theorem inducedForm_translation (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation M ρ ModularGroup.T (inducedForm M k ρ F hF τ) := by
  have hfull := isSlashCovariant_inducedForm M k ρ F hF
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

/-- The arbitrary coordinate form is the canonical right-coset coordinate form followed by the
chosen linear coordinate change. -/
theorem inducedCoordinateForm_eq_comp {ι : Type*}
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    inducedCoordinateForm M k ρ F hF e = fun τ ↦
      ((Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e)
        (Representation.indVEquivPi (scaledRepresentation M ρ)
          (inducedForm M k ρ F hF τ)) := by
  funext τ
  simp [inducedCoordinateForm]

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
      mdifferentiable_inducedForm_coordinate M k ρ F hF hhol (Quotient.out q)

/-- An arbitrary finite coordinate equivalence preserves holomorphy of the induced form. -/
theorem mdifferentiable_inducedCoordinateForm {ι : Type*} [Fintype ι]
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
  have hh := c.toLinearMap.comp_mdifferentiable
    (mdifferentiable_indVEquivPi_inducedForm M k ρ F hF hhol)
  rw [inducedCoordinateForm_eq_comp]
  exact hh

/-- The induced form in finite right-coset coordinates has an exponential bound on each strip. -/
theorem exists_isBigO_exp_indVEquivPi_inducedForm_of_hasCuspExponentialGrowth
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
      (inducedForm M k ρ F (isSlashCovariant_scale M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  apply exists_isBigO_exp_pi_of_forall (fun τ : ℍ ↦ τ.im) (fun τ : ℍ ↦ τ.im_pos.le)
  intro q
  simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
    exists_isBigO_exp_inducedForm_coordinate_of_hasCuspExponentialGrowth
      M k ρ F hF hgrowth q.out a b

/-- The induced form has an exponential bound on each strip in any finite coordinates. -/
theorem exists_isBigO_exp_inducedCoordinateForm_of_hasCuspExponentialGrowth
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (a b : ℝ) :
    ∃ C : ℝ, inducedCoordinateForm M k ρ F (isSlashCovariant_scale M k ρ F hF) e
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    exists_isBigO_exp_indVEquivPi_inducedForm_of_hasCuspExponentialGrowth
      M k ρ F hF hgrowth a b
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e
  rw [inducedCoordinateForm_eq_comp]
  exact ⟨C, c.toLinearMap.isBigO_comp hC⟩

/-- The finite coordinates of the induced form share an exponential bound on the width-one strip. -/
theorem exists_components_expBoundedOnStrip_inducedCoordinateForm_of_hasCuspExponentialGrowth
    {ι : Type*} [Finite ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc 0 1 →
      ‖inducedCoordinateForm M k ρ F (isSlashCovariant_scale M k ρ F hF) e τ j‖ ≤
        A * Real.exp (C * τ.im) := by
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨C, hC⟩ :=
    exists_isBigO_exp_inducedCoordinateForm_of_hasCuspExponentialGrowth
      M k ρ F hF hgrowth e 0 1
  obtain ⟨A, Y, hA, hbound⟩ :=
    exists_forall_norm_apply_le_mul_exp_of_isBigO hC
  exact ⟨C, A, Y, hA, hbound⟩

/-- The private simultaneous choice underlying the public translation eigenbasis and shifts. -/
private noncomputable def inducedTranslationEigendata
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
      ⟨hu, isSemisimple_inducedRepresentation_T M ρ hT⟩
    exact ⟨⟨(b, r), hr, hb⟩⟩)

/-- A chosen eigenbasis for the action of translation on the induced representation. -/
noncomputable def inducedTranslationEigenbasis
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Module.Basis (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ (InducedCarrier M ρ) :=
  (inducedTranslationEigendata M ρ hT).val.1

/-- Normalized exponents for the chosen translation eigenbasis. -/
noncomputable def inducedTranslationShift
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  (inducedTranslationEigendata M ρ hT).val.2

/-- The shifts of the chosen basis have real parts in `[0, 1)`. -/
theorem inducedTranslationShift_re (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V]
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    (inducedTranslationShift M ρ hT j).re ∈ Set.Ico 0 1 :=
  (inducedTranslationEigendata M ρ hT).property.1 j

/-- Induced translation acts on the chosen basis by the exponentials of its shifts. -/
theorem inducedTranslationEigenbasis_eigenvector (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V]
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    inducedRepresentation M ρ ModularGroup.T (inducedTranslationEigenbasis M ρ hT j) =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift M ρ hT j) •
        inducedTranslationEigenbasis M ρ hT j :=
  (inducedTranslationEigendata M ρ hT).property.2 j

/-- The induced form expressed in the chosen translation eigenbasis. -/
noncomputable def chosenInducedEigenCoordinateForm
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ℍ → Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  inducedCoordinateForm M k ρ F hF
    (inducedTranslationEigenbasis M ρ hT).equivFun

/-- The chosen coordinates give the coefficients of the induced form in its translation basis. -/
theorem chosenInducedEigenCoordinateForm_apply
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT τ =
      (inducedTranslationEigenbasis M ρ hT).equivFun (inducedForm M k ρ F hF τ) := by
  rfl

/-- The induced representation written as invertible matrices in the chosen translation
eigenbasis. -/
noncomputable def chosenInducedMatrixRepresentation
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    SL(2, ℤ) →* GL (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ :=
  (Units.map (LinearMap.toMatrixAlgEquiv (inducedTranslationEigenbasis M ρ hT)).toMonoidHom).comp
    (inducedRepresentation M ρ).asGroupHom

/-- The chosen matrix representation evaluates to the matrix of the induced action. -/
@[simp]
theorem chosenInducedMatrixRepresentation_coe_apply
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (g : SL(2, ℤ)) :
    (chosenInducedMatrixRepresentation M ρ hT g :
      Matrix (Fin (Module.finrank ℂ (InducedCarrier M ρ)))
        (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ) =
      LinearMap.toMatrix (inducedTranslationEigenbasis M ρ hT)
        (inducedTranslationEigenbasis M ρ hT) (inducedRepresentation M ρ g) := by
  rfl

/-- The chosen translation shifts form an exponent for the induced matrix representation. -/
theorem isExponent_chosenInducedMatrixRepresentation
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    IsExponent (chosenInducedMatrixRepresentation M ρ hT)
      (inducedTranslationShift M ρ hT) := by
  rw [isExponent_iff, chosenInducedMatrixRepresentation_coe_apply]
  exact ((inducedTranslationEigenbasis M ρ hT).toMatrix_eq_diagonal_iff
    (inducedTranslationEigenbasis M ρ hT) (inducedRepresentation M ρ ModularGroup.T) _).mpr
      (inducedTranslationEigenbasis_eigenvector M ρ hT)

section Eigencomponents

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
  (F : ℍ → V) [FiniteDimensional ℂ V]
  (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (scale M F))
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
  (j : Fin (Module.finrank ℂ (InducedCarrier M ρ)))

local notation "shift" => inducedTranslationShift M ρ hT j

/-- Translation through the width-one cusp acts on the chosen component by its eigenvalue. -/
theorem chosenInducedEigenCoordinateForm_translate (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT ((1 : ℝ) +ᵥ τ) j =
      Complex.exp (2 * Real.pi * Complex.I * shift) *
        chosenInducedEigenCoordinateForm M k ρ F hF hT τ j := by
  let b := inducedTranslationEigenbasis M ρ hT
  let L := inducedRepresentation M ρ ModularGroup.T
  have hdiag := (b.toMatrix_eq_diagonal_iff b L _).mpr
    (inducedTranslationEigenbasis_eigenvector M ρ hT)
  have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L (inducedForm M k ρ F hF τ)) j
  rw [hdiag, Matrix.mulVec_diagonal] at h
  simpa only [chosenInducedEigenCoordinateForm_apply, inducedForm_translation,
    ← Module.Basis.equivFun_apply] using h.symm

/-- The chosen induced eigencomponent is holomorphic. -/
theorem mdifferentiable_chosenInducedEigenCoordinateForm_component (hhol : MDiff F) :
    MDiff (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F hF hT τ j) := by
  have hwhole := mdifferentiable_inducedCoordinateForm M k ρ F hF hhol
    (inducedTranslationEigenbasis M ρ hT).equivFun
  exact mdifferentiable_pi_space_iff.mp hwhole j

end Eigencomponents

section CuspExpansion

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
  (F : ℍ → V) [FiniteDimensional ℂ V]
  (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
    (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
  (j : Fin (Module.finrank ℂ (InducedCarrier M ρ)))

local notation "scaleCov" => isSlashCovariant_scale M k ρ F hF
local notation "shift" => inducedTranslationShift M ρ hT j
local notation "component" => fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F scaleCov hT τ j
local notation "gauge" => gaugeComponent (inducedTranslationShift M ρ hT)
  (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) j

/-- In the chosen translation eigenbasis, the scaled induced form is a vector-valued weak form
for the matrix realization of its induced representation. -/
theorem isVectorWeakForm_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    IsVectorWeakForm k (chosenInducedMatrixRepresentation M ρ hT)
      (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) where
  mdifferentiable i :=
    mdifferentiable_chosenInducedEigenCoordinateForm_component
      M k ρ F scaleCov hT i hhol
  slash_eq γ i := by
    funext τ
    let b := inducedTranslationEigenbasis M ρ hT
    have hcov := congrFun
      (isSlashCovariant_iff.mp (isSlashCovariant_inducedForm M k ρ F scaleCov)
        (⟨γ, Subgroup.mem_top γ⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
    have hi := congrArg (fun x ↦ b.repr x i) hcov
    rw [vslash_apply, inducedTopRepresentation_apply] at hi
    rw [ModularForm.SL_slash_apply]
    simpa only [chosenInducedEigenCoordinateForm_apply, b, map_smul, smul_apply,
      smul_eq_mul, mul_comm, Module.Basis.equivFun_apply,
      chosenInducedMatrixRepresentation_coe_apply, LinearMap.toMatrix_mulVec_repr] using hi
  exists_bound i a b C hC := by
    obtain ⟨B, hB⟩ :=
      exists_isBigO_exp_inducedCoordinateForm_of_hasCuspExponentialGrowth
        M k ρ F hF hgrowth (inducedTranslationEigenbasis M ρ hT).equivFun a b
    have hi : (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F scaleCov hT τ i)
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (B * τ.im) :=
      (LinearMap.proj i :
        (Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ) →ₗ[ℂ] ℂ).isBigO_comp hB
    exact exists_norm_le_mul_exp_of_isBigO_of_continuous hi
      (mdifferentiable_chosenInducedEigenCoordinateForm_component
        M k ρ F scaleCov hT i hhol).continuous C hC

/-- Each gauged eigencomponent descends to a function meromorphic at the width-one cusp. -/
theorem meromorphicAt_cuspFunction_gaugeComponent_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    MeromorphicAt (cuspFunction 1 gauge) 0 := by
  exact (isVectorWeakForm_chosenInducedEigenCoordinateForm
    M k ρ F hF hT hhol hgrowth).meromorphicAt_cuspFunction_gaugeComponent
      (isExponent_chosenInducedMatrixRepresentation M ρ hT) j

/-- Each shifted Laurent series sums to its chosen eigencomponent for sufficiently large
imaginary part. See `chosenInducedEigenCoordinateForm_exists_locallyUniform_twistedExpansion`
for the locally uniform expansion after a finite twist. -/
theorem eventually_hasSum_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ gaugeCoeff (inducedTranslationShift M ρ hT)
        (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) j n *
          Complex.exp (2 * Real.pi * Complex.I * (shift + n) * (τ : ℂ)))
      ((component) τ) := by
  exact (isVectorWeakForm_chosenInducedEigenCoordinateForm
    M k ρ F hF hT hhol hgrowth).hasSum_gaugeCoeff
      (isExponent_chosenInducedMatrixRepresentation M ρ hT) j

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
  have hmero := meromorphicAt_cuspFunction_gaugeComponent_chosenInducedEigenCoordinateForm
    M k ρ F hF hT j hhol hgrowth
  obtain ⟨twist, htwist⟩ :=
    TauCeti.UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction 1 gauge
  obtain ⟨p, r, hp⟩ := UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hmero htwist
  exact ⟨twist, p, r, hp, UpperHalfPlane.laurentQExpansion_eq one_pos hmero htwist,
    by simpa using hp.tendstoLocallyUniformlyOn⟩

/-- There is one integer below which every gauged component's Laurent coefficients vanish. -/
theorem chosenInducedEigenCoordinateForm_exists_common_lowerBound :
    ∃ N : ℤ, ∀ i n, n < N →
      (UpperHalfPlane.laurentQExpansion 1 (gaugeComponent (inducedTranslationShift M ρ hT)
        (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) i)).coeff n = 0 := by
  let v := fun i ↦ (UpperHalfPlane.laurentQExpansion 1
    (gaugeComponent (inducedTranslationShift M ρ hT)
      (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) i)).order
  refine ⟨-∑ i, |v i|, fun i n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_le ?_)⟩
  exact (neg_le_neg <| Finset.single_le_sum
    (fun q _ ↦ abs_nonneg (v q)) (Finset.mem_univ i)).trans (neg_abs_le _)

end CuspExpansion

end TauCeti.ScaledRepresentationInduction
