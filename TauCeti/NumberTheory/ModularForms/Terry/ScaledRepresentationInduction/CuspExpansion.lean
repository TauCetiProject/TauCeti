/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ScaledRepresentationInduction.Expansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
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
with a common principal part, the identity block, and linearity and injectivity.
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
  simpa [vslash, UpperHalfPlane.denom, hT, inducedTopRepresentation] using hcov

/-- Native induced translation is injective, with left inverse supplied by `T⁻¹`. -/
theorem inducedRepresentation_translation_injective (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    Function.Injective (inducedRepresentation M ρ ModularGroup.T) :=
  Function.LeftInverse.injective
      (g := inducedRepresentation M ρ ModularGroup.T⁻¹) fun x ↦ by
        simp

/-- Translation on the native induced carrier is an actual linear equivalence.  Its inverse is
the representation action of `T⁻¹`; no finite-image or unitarity hypothesis is used. -/
noncomputable def inducedTranslationEquiv (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) :
    InducedCarrier M ρ ≃ₗ[ℂ] InducedCarrier M ρ :=
  LinearEquiv.ofLinearMap (inducedRepresentation M ρ ModularGroup.T)
    (inducedRepresentation M ρ ModularGroup.T⁻¹)
    (by
      apply LinearMap.ext
      intro x
      simp)
    (by
      apply LinearMap.ext
      intro x
      simp)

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
  e.symm ≪≫ₗ inducedTranslationEquiv M ρ ≪≫ₗ e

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

/-- Evaluation of the canonical finite-coordinate equivalence is exactly the already-proved
native induced coordinate at the canonical right-coset representative. -/
@[simp]
theorem inducedFiniteCoordinateEquiv_apply (M : ℕ) [NeZero M]
    (ρ : Representation ℂ SL(2, ℤ) V) (x : InducedCarrier M ρ)
    (q : RightCosetIndex M) :
    inducedFiniteCoordinateEquiv M ρ x q = inducedCoordinate M ρ (Quotient.out q) x := rfl

/-- The actual native coordinatewise holomorphy assembles into holomorphy of the complete finite
right-coset coordinate vector. -/
theorem inducedFiniteCoordinateForm_mdifferentiable (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, RightCosetIndex M → V)
      (fun τ ↦ inducedFiniteCoordinateEquiv M ρ (inducedForm M k ρ F hF τ)) := by
  exact mdifferentiable_pi_space_iff.mpr fun q ↦ by
    simpa only [inducedFiniteCoordinateEquiv_apply] using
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
    (inducedFiniteCoordinateEquiv M ρ).symm.trans e
  let cc : (RightCosetIndex M → V) ≃L[ℂ] (ι → ℂ) := c.toContinuousLinearEquiv
  have hcc : MDiff fun _ : ℍ ↦
      (cc : (RightCosetIndex M → V) →L[ℂ] (ι → ℂ)) := mdifferentiable_const
  convert hcc.clm_apply (inducedFiniteCoordinateForm_mdifferentiable M k ρ F hF hhol) using 1
  funext τ
  simp [inducedEigenCoordinateForm, c, cc]

/-- The genuine rational-cusp bounds of all native induced coordinates combine into one
whole-vector exponential bound in canonical finite right-coset coordinates. -/
theorem inducedFiniteCoordinateForm_exponentialGrowth_of_original
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F) :
    ∃ C : ℝ, (fun τ ↦ inducedFiniteCoordinateEquiv M ρ
      (inducedForm M k ρ F (scale_covariant M k ρ F hF) τ))
        =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  choose C hC using fun q : RightCosetIndex M ↦
    inducedForm_coordinate_exponentialGrowth_of_original M k ρ F hF hgrowth (Quotient.out q)
  let B : ℝ := ∑ q, |C q|
  refine ⟨B, isBigO_pi.mpr fun q ↦ (hC q).trans ?_⟩
  refine isBigO_iff.mpr ⟨1, .of_forall fun τ ↦ ?_⟩
  have hqB : C q ≤ B := (le_abs_self (C q)).trans <|
    Finset.single_le_sum (fun r _ ↦ abs_nonneg (C r)) (Finset.mem_univ q)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hqB τ.im_pos.le)

/-- The same whole-vector bound after passing to the semisimple translation eigen-coordinates.
The coordinate change is bounded automatically by finite-dimensionality. -/
theorem inducedEigenCoordinateForm_exponentialGrowth_of_original
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C : ℝ, inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e
      =O[atImInfty] fun τ ↦ Real.exp (C * τ.im) := by
  obtain ⟨C, hC⟩ :=
    inducedFiniteCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth
  let c : (RightCosetIndex M → V) ≃ₗ[ℂ] (ι → ℂ) :=
    (inducedFiniteCoordinateEquiv M ρ).symm.trans e
  let cc : (RightCosetIndex M → V) ≃L[ℂ] (ι → ℂ) := c.toContinuousLinearEquiv
  refine ⟨C, ?_⟩
  convert (cc.toContinuousLinearMap.isBoundedLinearMap.isBigO_comp atImInfty).trans hC using 1
  funext τ
  simp [inducedEigenCoordinateForm, c, cc]

/-- The preceding whole-vector bound yields the exact uniform literal component bound on the
width-one standard strip required by `SemisimpleCuspData.AreComponentsExpBoundedOnStrip`.
The strip membership is a restriction of a bound already valid on the full high half-plane. -/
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
    inducedEigenCoordinateForm_exponentialGrowth_of_original M k ρ F hF hgrowth e
  rw [isBigO_iff] at hC
  rcases hC with ⟨c, hc⟩
  obtain ⟨Y, hY⟩ := (UpperHalfPlane.atImInfty_mem _).mp hc
  refine ⟨C, max c 0, Y, le_max_right _ _, fun j τ hτ _ ↦ ?_⟩
  calc
    ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ j‖ ≤
        ‖inducedEigenCoordinateForm M k ρ F (scale_covariant M k ρ F hF) e τ‖ :=
      norm_le_pi_norm _ j
    _ ≤ c * ‖Real.exp (C * τ.im)‖ := hY τ hτ
    _ ≤ max c 0 * ‖Real.exp (C * τ.im)‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ = max c 0 * Real.exp (C * τ.im) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

end TauCeti.ScaledRepresentationInduction.Expansion

namespace TauCeti.ScaledRepresentationInduction.Expansion

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The identity block remains exactly `F(Mτ)`, and its width-one local parameter is exactly
`q(τ)^M`.  This records the original level-raising scaling independently of the later eigenbasis
change, which may mix the finite induced coordinates. -/
theorem inducedForm_identityBlock_and_qParam_scale
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    ((Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).hom.hom
        (inducedForm M k ρ F hF τ)) 1 = F (TauCeti.scaleGL M • τ) ∧
      Function.Periodic.qParam 1 (((TauCeti.scaleGL M • τ : ℍ) : ℂ)) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ M := by
  exact ⟨inducedForm_one M k ρ F hF τ, qParam_scaleGL_smul 1 τ⟩

/-- The actual induced translation endomorphism. -/
noncomputable abbrev inducedTranslationEnd (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V) : Module.End ℂ (InducedCarrier M ρ) :=
  inducedRepresentation M ρ ModularGroup.T

/-- Canonical eigen-coordinates for the actual induced form. -/
noncomputable def canonicalInducedEigenCoordinateForm
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    ℍ → EigenbasisIndex (inducedTranslationEnd M ρ) → ℂ :=
  inducedEigenCoordinateForm M k ρ F hF
    (eigenbasisEquiv (inducedTranslationEnd M ρ)
      (inducedRepresentation_translation_isSemisimple M ρ hT))

/-- Exact width-one semisimple cusp data for native induced translation. -/
noncomputable def inducedSemisimpleCuspData
    (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V)
    [FiniteDimensional ℂ V] (hT : Module.End.IsSemisimple (ρ ModularGroup.T)) :
    InducedSemisimpleCuspData (EigenbasisIndex (inducedTranslationEnd M ρ)) := by
  let f := inducedTranslationEnd M ρ
  let hf := inducedRepresentation_translation_isSemisimple M ρ hT
  let hinj := inducedRepresentation_translation_injective M ρ
  exact
    { width := 1
      width_pos := one_pos
      monodromy := coordinateMonodromy f hf hinj
      eigenbasis := LinearEquiv.refl ℂ _
      shift := normalizedShift ∘ eigenvalue f hf
      shift_re_nonneg := fun j ↦ normalizedShift_re_nonneg (eigenvalue f hf j)
      shift_re_lt_one := fun j ↦ normalizedShift_re_lt_one (eigenvalue f hf j)
      eigenbasis_monodromy := by
        intro v j
        simpa only [LinearEquiv.refl_apply, Function.comp_apply] using
          coordinateMonodromy_apply_exp f hf hinj v j }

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
  let f := inducedTranslationEnd M ρ
  let hf := inducedRepresentation_translation_isSemisimple M ρ hT
  let hinj := inducedRepresentation_translation_injective M ρ
  have hmon : inducedCoordinateMonodromy M ρ (eigenbasisEquiv f hf) =
      coordinateMonodromy f hf hinj := by
    ext x
    rfl
  simpa [inducedSemisimpleCuspData, canonicalInducedEigenCoordinateForm, f, hf, hinj, hmon]
    using inducedEigenCoordinateForm_monodromy M k ρ F hF (eigenbasisEquiv f hf) τ

/-- Every transformed actual component is holomorphic. -/
theorem canonicalInducedEigenCoordinateForm_component_mdifferentiable
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
    (F : ℍ → V) [FiniteDimensional ℂ V]
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
    MDiff ((inducedSemisimpleCuspData M ρ hT).component
      (canonicalInducedEigenCoordinateForm M k ρ F hF hT) j) := by
  have hwhole := inducedEigenCoordinateForm_mdifferentiable M k ρ F hF hhol
    (eigenbasisEquiv (inducedTranslationEnd M ρ)
      (inducedRepresentation_translation_isSemisimple M ρ hT))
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
      (eigenbasisEquiv (inducedTranslationEnd M ρ)
        (inducedRepresentation_translation_isSemisimple M ρ hT))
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
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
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
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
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
    (j : EigenbasisIndex (inducedTranslationEnd M ρ)) :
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

/-! ### Linearity and injectivity of the actual induction construction -/

/-- Coinduction is additive in the original form. -/
theorem coinducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    coinducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      coinducedForm M k ρ F hF + coinducedForm M k ρ G hG := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_add]

/-- Coinduction is complex-linear in the original form. -/
theorem coinducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    coinducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • coinducedForm M k ρ F hF := by
  funext τ
  apply Subtype.ext
  funext g
  simp [coinducedForm_apply, scale_smul, smul_smul, mul_comm]

/-- The actual level-raising/coinduction construction is injective. -/
theorem coinducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : coinducedForm M k ρ F hF = coinducedForm M k ρ G hG) : F = G := by
  apply scale_injective M
  funext τ
  have hτ := congrFun h τ
  have h₁ := congrArg (fun x : CoinducedCarrier M ρ ↦ x 1) hτ
  simpa [coinducedForm] using h₁

/-- The native induced construction is additive. -/
theorem inducedForm_add (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G)) :
    inducedForm M k ρ (F + G)
        (by simpa only [scale_add] using covariant_add k _ _ _ _ hF hG) =
      inducedForm M k ρ F hF + inducedForm M k ρ G hG := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (F + G) _ τ) =
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ) +
    (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ G hG τ)
  rw [congrFun (coinducedForm_add M k ρ F G hF hG) τ, Pi.add_apply, map_add]

/-- The native induced construction is complex-linear. -/
theorem inducedForm_smul (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (c : ℂ) (F : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) :
    inducedForm M k ρ (c • F)
        (by simpa only [scale_smul] using covariant_smul k _ _ c _ hF) =
      c • inducedForm M k ρ F hF := by
  classical
  funext τ
  change (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ (c • F) _ τ) =
    c • (Rep.indCoindIso (Rep.of (scaledRepresentation M ρ))).inv.hom
      (coinducedForm M k ρ F hF τ)
  rw [congrFun (coinducedForm_smul M k ρ c F hF) τ, Pi.smul_apply, map_smul]

/-- The native induced construction is injective. -/
theorem inducedForm_injective (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F G : ℍ → V)
    (hF : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hG : Covariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M G))
    (h : inducedForm M k ρ F hF = inducedForm M k ρ G hG) : F = G := by
  classical
  apply coinducedForm_injective M k ρ F G hF hG
  funext τ
  rw [← inducedForm_toCoinduced M k ρ F hF τ,
    ← inducedForm_toCoinduced M k ρ G hG τ, h]

end TauCeti.ScaledRepresentationInduction.Expansion
