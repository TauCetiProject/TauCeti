/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ScaledRepresentationInduction.Expansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.LinearAlgebra.Eigenspace.Split.Complex
import TauCeti.LinearAlgebra.Matrix.Diagonal
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Canonical cusp expansions of scaled induced forms

This file assembles the semisimple expansion into canonical induced translation coordinates,
with a common principal part. Identity-block, linearity and injectivity results are in `Forms`.

The semisimple shifted Laurent expansions are required by `ModularFormsPartII` §§7.8 and 8.5,
whose Examples and Suppliers explicitly use `QSeriesPartitionsAndMockModularForms` §8.4a
(semisimple monodromy, arbitrary complex exponents and a finite principal part). This is the
component-expansion input after the §7.3 induction construction; no unitary multiplier is assumed.
Roadmap source: `TauCetiRoadmap` commit `f8794a74caba33ee158cd3dc6c5d07e324397bd8`,
`ModularFormsPartII/README.md`, Examples following §7.3 and Suppliers §8.4a.

-/

public noncomputable section

open Asymptotics Filter Function Matrix Matrix.SpecialLinearGroup Set UpperHalfPlane
open scoped Manifold MatrixGroups Topology

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Full covariance of the actual native induced form specializes to its genuine translation
law.  The weight factor is one because the lower row of `T` is `(0,1)`. -/
theorem inducedForm_translation (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation M ρ ModularGroup.T (inducedForm M k ρ F hF τ) := by
  have hfull := inducedForm_covariant M k ρ F hF
  unfold Covariant at hfull
  have hcov := congrFun
    (hfull
      (⟨ModularGroup.T, Subgroup.mem_top _⟩ : (⊤ : Subgroup SL(2, ℤ)))) τ
  have hT : (SpecialLinearGroup.map (Int.castRingHom ℝ) ModularGroup.T) • τ =
      (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  simpa [vslash_apply, UpperHalfPlane.denom, hT, inducedTopRepresentation] using hcov

/-- The actual induced form expressed in any finite eigen-coordinate equivalence. -/
@[expose] noncomputable def inducedEigenCoordinateForm {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) : ℍ → (ι → ℂ) :=
  fun τ ↦ e (inducedForm M k ρ F hF τ)

/-- Translation transported to the chosen finite eigen-coordinate carrier. -/
@[expose] noncomputable def inducedCoordinateMonodromy {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  e.symm ≪≫ₗ LinearMap.GeneralLinearGroup.toLinearEquiv
    ((inducedRepresentation M ρ).asGroupHom ModularGroup.T) ≪≫ₗ e

/-- The width-one monodromy equation follows from actual induced-form covariance after
transporting by the chosen eigen-coordinate equivalence. -/
theorem inducedEigenCoordinateForm_monodromy {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedEigenCoordinateForm M k ρ F hF e ((1 : ℝ) +ᵥ τ) =
      inducedCoordinateMonodromy M ρ e (inducedEigenCoordinateForm M k ρ F hF e τ) := by
  rw [inducedEigenCoordinateForm, inducedForm_translation]
  change e _ = e ((inducedRepresentation M ρ ModularGroup.T)
    (e.symm (e (inducedForm M k ρ F hF τ))))
  rw [e.symm_apply_apply]

/-- The actual native coordinatewise holomorphy assembles into holomorphy of the complete finite
right-coset coordinate vector. -/
theorem inducedFiniteCoordinateForm_mdifferentiable (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, RightCosetIndex M → V)
      (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
        (inducedForm M k ρ F hF τ)) := by
  exact mdifferentiable_pi_space_iff.mpr fun q ↦ by
    simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
      inducedForm_coordinate_mdifferentiable M k ρ F hF hhol (Quotient.out q)

/-- Any finite eigen-coordinate equivalence therefore preserves holomorphy of the actual induced
form.  Continuity is obtained from finite-dimensionality, not added as a hypothesis. -/
theorem inducedEigenCoordinateForm_mdifferentiable {ι : Type*} [Fintype ι]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ)
      (inducedEigenCoordinateForm M k ρ F hF e) := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e
  have hh := mdifferentiable_linearEquiv_comp c
    (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
      (inducedForm M k ρ F hF τ)) (fun q ↦ by
      simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
        inducedForm_coordinate_mdifferentiable M k ρ F hF hhol (Quotient.out q))
  convert hh using 1
  funext τ
  simp only [inducedEigenCoordinateForm, c, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- The genuine rational-cusp bounds of all native induced coordinates combine into one
whole-vector exponential bound in canonical finite right-coset coordinates. -/
theorem inducedFiniteCoordinateForm_exponentialGrowth_of_original
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) (a b : ℝ) :
    ∃ C : ℝ, (fun τ ↦ Representation.indVEquivPi (scaledRepresentation M ρ)
      (inducedForm M k ρ F (scale_covariant M k ρ F hF) τ))
        =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  apply finite_pi_isBigO_exp_of_each (fun τ : ℍ ↦ τ.im) (fun τ : ℍ ↦ τ.im_pos.le)
  intro q
  simpa only [Representation.indVEquivPi_apply, inducedCoordinate_apply] using
    inducedForm_coordinate_exponentialGrowth_of_original M k ρ F hF hgrowth q.out a b

/-- The same whole-vector bound after passing to the semisimple translation eigen-coordinates.
The coordinate change is bounded automatically by finite-dimensionality. -/
theorem inducedEigenCoordinateForm_exponentialGrowth_of_original
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (a b : ℝ) :
    ∃ C : ℝ, inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    inducedFiniteCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth a b
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (Representation.indVEquivPi (scaledRepresentation M ρ)).symm.trans e
  refine ⟨C, ?_⟩
  convert isBigO_linearEquiv_comp c hC using 1
  funext τ
  simp [inducedEigenCoordinateForm, c]

/-- The preceding whole-vector bound yields the exact uniform literal component bound on the
width-one standard strip required by `SemisimpleCuspData.AreComponentsExpBoundedOnStrip`.
The strip membership is retained throughout the growth transport and finite-coordinate change. -/
theorem inducedEigenCoordinateForm_components_expBoundedOnStrip_of_original
    {ι : Type*} [Finite ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Ico 0 1 →
      ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ j‖ ≤
        A * Real.exp (C * τ.im) := by
  let : Fintype ι := Fintype.ofFinite _
  obtain ⟨C, hC⟩ :=
    inducedEigenCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth e 0 1
  obtain ⟨A, Y, hA, hbound⟩ := finite_pi_components_literal_exp_bound hC
  exact ⟨C, A, Y, hA, fun j τ hτ hstrip ↦ hbound j τ hτ ⟨hstrip.1, hstrip.2.le⟩⟩

end TauCeti.ScaledRepresentationInduction.Expansion

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The actual induced translation endomorphism. -/
private noncomputable abbrev inducedTranslationEnd (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) : Module.End ℂ (InducedCarrier M ρ) :=
  inducedRepresentation M ρ ModularGroup.T

/-- Choose a basis and its normalized exponents together from the diagonalization theorem. -/
private noncomputable def inducedTranslationBasis
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    { p : Module.Basis (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ (InducedCarrier M ρ) ×
        (Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ) //
      (∀ j, (p.2 j).re ∈ Set.Ico 0 1) ∧
        ∀ j, inducedTranslationEnd M ρ (p.1 j) =
          Complex.exp (2 * Real.pi * Complex.I * p.2 j) • p.1 j } :=
  Classical.choice (by
    have hu : IsUnit (inducedTranslationEnd M ρ) :=
      ((inducedRepresentation M ρ).asGroupHom ModularGroup.T).isUnit
    obtain ⟨b, r, hr, hb⟩ := Module.End.exists_basis_apply_eq_exp_smul_iff.mpr
      ⟨hu, inducedRepresentation_translation_isSemisimple M ρ hT⟩
    exact ⟨⟨(b, r), hr, hb⟩⟩)

/-- Canonical eigen-coordinates for the actual induced form. -/
noncomputable def canonicalInducedEigenCoordinateForm
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ℍ → Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  inducedEigenCoordinateForm M k ρ F hF
    (inducedTranslationBasis M ρ hT).val.1.equivFun

/-- Exact width-one semisimple cusp data for native induced translation. -/
noncomputable def inducedSemisimpleCuspData
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    InducedSemisimpleCuspData (Fin (Module.finrank ℂ (InducedCarrier M ρ))) := by
  let data := inducedTranslationBasis M ρ hT
  let b := data.val.1
  exact
    { width := 1
      width_pos := one_pos
      monodromy := inducedCoordinateMonodromy M ρ b.equivFun
      eigenbasis := LinearEquiv.refl ℂ _
      shift := data.val.2
      shift_re_nonneg := fun j ↦ (data.property.1 j).1
      shift_re_lt_one := fun j ↦ (data.property.1 j).2
      eigenbasis_monodromy := by
        intro v j
        let f := inducedTranslationEnd M ρ
        change b.equivFun (f (b.equivFun.symm v)) j =
          Complex.exp (2 * Real.pi * Complex.I * data.val.2 j) * v j
        have hd := (b.toMatrix_eq_diagonal_iff b f _).mpr data.property.2
        have h := congrFun (LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)) j
        rw [hd, Matrix.mulVec_diagonal] at h
        simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using h.symm }

/-- The monodromy premise is discharged by actual full-group covariance. -/
theorem canonicalInducedEigenCoordinateForm_hasMonodromy
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    (inducedSemisimpleCuspData M ρ hT).HasMonodromy
      (canonicalInducedEigenCoordinateForm M k ρ F hF hT) := by
  intro τ
  exact inducedEigenCoordinateForm_monodromy M k ρ F hF
    (inducedTranslationBasis M ρ hT).val.1.equivFun τ

/-- Every transformed actual component is holomorphic. -/
theorem canonicalInducedEigenCoordinateForm_component_mdifferentiable
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    MDiff ((inducedSemisimpleCuspData M ρ hT).component
      (canonicalInducedEigenCoordinateForm M k ρ F hF hT) j) := by
  have hwhole := inducedEigenCoordinateForm_mdifferentiable M k ρ F hF hhol
    (inducedTranslationBasis M ρ hT).val.1.equivFun
  change MDiff fun τ ↦ canonicalInducedEigenCoordinateForm M k ρ F hF hT τ j
  simpa [canonicalInducedEigenCoordinateForm] using mdifferentiable_pi_space_iff.mp hwhole j

/-- One uniform standard-strip bound for every transformed actual component. -/
theorem canonicalInducedEigenCoordinateForm_componentsExpBounded
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ∃ C : ℝ, (inducedSemisimpleCuspData M ρ hT).AreComponentsExpBoundedOnStrip
      (canonicalInducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) hT) C := by
  obtain ⟨C, A, Y, hA, hbound⟩ :=
    inducedEigenCoordinateForm_components_expBoundedOnStrip_of_original M k ρ F hF hgrowth
      (inducedTranslationBasis M ρ hT).val.1.equivFun
  refine ⟨C, A, Y, hA, fun j τ hY hstrip ↦ ?_⟩
  simpa [InducedSemisimpleCuspData.component, inducedSemisimpleCuspData,
    canonicalInducedEigenCoordinateForm] using hbound j τ hY hstrip

/-- Actual normally convergent shifted Laurent expansion of every induced eigen-component. -/
theorem canonicalInducedEigenCoordinateForm_eventually_hasSum_component
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ Complex.exp (2 * Real.pi * Complex.I *
          (inducedSemisimpleCuspData M ρ hT).shift j * (τ : ℂ) /
          (inducedSemisimpleCuspData M ρ hT).width) *
        ((inducedSemisimpleCuspData M ρ hT).coeff
            (canonicalInducedEigenCoordinateForm M k ρ F
              (scale_covariant M k ρ F hF) hT) j n *
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ n))
      ((inducedSemisimpleCuspData M ρ hT).component
        (canonicalInducedEigenCoordinateForm M k ρ F
          (scale_covariant M k ρ F hF) hT) j τ) := by
  obtain ⟨C, hbound⟩ := canonicalInducedEigenCoordinateForm_componentsExpBounded
    M k ρ F hF hgrowth hT
  exact (inducedSemisimpleCuspData M ρ hT).eventually_hasSum_component_of_componentsStrip
    (canonicalInducedEigenCoordinateForm_hasMonodromy M k ρ F
      (scale_covariant M k ρ F hF) hT)
    (fun q ↦ canonicalInducedEigenCoordinateForm_component_mdifferentiable M k ρ F
      (scale_covariant M k ρ F hF) hhol hT q)
    hbound j

/-- The actual gauge descended to the punctured disc is meromorphic. -/
theorem canonicalInducedEigenCoordinateForm_gauge_meromorphic
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    MeromorphicAt
      (cuspFunction (inducedSemisimpleCuspData M ρ hT).width
        ((inducedSemisimpleCuspData M ρ hT).gauge
          (canonicalInducedEigenCoordinateForm M k ρ F
            (scale_covariant M k ρ F hF) hT) j)) 0 := by
  obtain ⟨C, hbound⟩ := canonicalInducedEigenCoordinateForm_componentsExpBounded
    M k ρ F hF hgrowth hT
  exact (inducedSemisimpleCuspData M ρ hT).meromorphicAt_cuspFunction_gauge_of_strip
    (canonicalInducedEigenCoordinateForm_hasMonodromy M k ρ F
      (scale_covariant M k ρ F hF) hT)
    (fun q ↦ canonicalInducedEigenCoordinateForm_component_mdifferentiable M k ρ F
      (scale_covariant M k ρ F hF) hhol hT q) j
    ((inducedSemisimpleCuspData M ρ hT).isExpBoundedOnStrip_gauge_of_components hbound j)

/-- Every `WithTop ℤ` order admits a finite Laurent twist below it. -/
private theorem exists_nat_neg_le_withTop (w : WithTop ℤ) :
    ∃ k : ℕ, ((-k : ℤ) : WithTop ℤ) ≤ w := by
  by_cases hw : w = ⊤
  · exact ⟨0, by simp [hw]⟩
  obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp hw
  cases n with
  | ofNat n => exact ⟨0, by simp⟩
  | negSucc n =>
      refine ⟨n + 1, ?_⟩
      norm_cast

/-- The finite Laurent twist has an actual locally uniformly convergent power-series
certificate on a disc at the cusp. -/
theorem canonicalInducedEigenCoordinateForm_exists_locallyUniform_twistedExpansion
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    ∃ (twist : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ENNReal),
      HasFPowerSeriesOnBall
        (cuspFunction (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
            (inducedSemisimpleCuspData M ρ hT).gauge
              (canonicalInducedEigenCoordinateForm M k ρ F
                (scale_covariant M k ρ F hF) hT) j τ) p 0 r ∧
      UpperHalfPlane.laurentQExpansion (inducedSemisimpleCuspData M ρ hT).width
          ((inducedSemisimpleCuspData M ρ hT).gauge
            (canonicalInducedEigenCoordinateForm M k ρ F
              (scale_covariant M k ρ F hF) hT) j) =
        HahnSeries.single (-(twist : ℤ)) 1 *
          (UpperHalfPlane.qExpansion (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
            Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
              (inducedSemisimpleCuspData M ρ hT).gauge
                (canonicalInducedEigenCoordinateForm M k ρ F
                  (scale_covariant M k ρ F hF) hT) j τ : LaurentSeries ℂ) ∧
      TendstoLocallyUniformlyOn (fun n q ↦ p.partialSum n q)
        (cuspFunction (inducedSemisimpleCuspData M ρ hT).width fun τ ↦
          Function.Periodic.qParam (inducedSemisimpleCuspData M ρ hT).width τ ^ twist *
            (inducedSemisimpleCuspData M ρ hT).gauge
              (canonicalInducedEigenCoordinateForm M k ρ F
                (scale_covariant M k ρ F hF) hT) j τ)
        atTop (Metric.eball 0 r) := by
  let D := inducedSemisimpleCuspData M ρ hT
  let G := canonicalInducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) hT
  have hmero : MeromorphicAt (cuspFunction D.width (D.gauge G j)) 0 :=
    canonicalInducedEigenCoordinateForm_gauge_meromorphic M k ρ F hF hhol hgrowth hT j
  obtain ⟨twist, htwist⟩ :=
    exists_nat_neg_le_withTop (meromorphicOrderAt (cuspFunction D.width (D.gauge G j)) 0)
  obtain ⟨p, r, hp, hLaurent, hunif⟩ :=
    D.exists_locallyUniform_twistedExpansion j hmero htwist
  exact ⟨twist, p, r, hp, hLaurent, hunif⟩

/-- All actual eigen-components have one finite lower Laurent support bound. -/
theorem canonicalInducedEigenCoordinateForm_exists_common_lowerBound
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ∃ N : ℤ, ∀ j n, n < N →
      (inducedSemisimpleCuspData M ρ hT).coeff
        (canonicalInducedEigenCoordinateForm M k ρ F hF hT) j n = 0 :=
  (inducedSemisimpleCuspData M ρ hT).exists_common_lowerBound
    (canonicalInducedEigenCoordinateForm M k ρ F hF hT)


end TauCeti.ScaledRepresentationInduction.Expansion
