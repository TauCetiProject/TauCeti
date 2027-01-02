/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.ScaledInduction.Forms
public import TauCeti.NumberTheory.ModularForms.VectorValued.Induction.CuspExpansion
public import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge

/-!
# Cusp expansions of scaled induced forms

This file specializes the width-one cusp data of
`ModularForms.VectorValued.Induction.CuspExpansion` to `Γ₀(M)` and the scaled coefficient
representation: a chosen eigenbasis of the induced translation operator, the induced form in
those coordinates, its vector weak-form structure and its shifted expansions with a common
finite lower support bound. The identity block is described by `inducedForm_one` in `Forms`.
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


variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Translation by one acts on the induced form by the induced operator of `T`. -/
theorem inducedForm_translation (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (τ : ℍ) :
    inducedForm M k ρ F hF ((1 : ℝ) +ᵥ τ) =
      inducedRepresentation M ρ ModularGroup.T (inducedForm M k ρ F hF τ) := by
  classical
  rw [inducedForm_def, inducedRepresentation_eq]
  exact RepresentationInduction.inducedForm_translation (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF τ

open Classical in
/-- The induced form expressed via a supplied coordinate equivalence. -/
noncomputable def inducedCoordinateForm {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) : ℍ → (ι → ℂ) :=
  RepresentationInduction.inducedCoordinateForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF e

open Classical in
/-- The level-raised coordinate form is the general coordinate form of the scaled function. -/
theorem inducedCoordinateForm_def {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    inducedCoordinateForm M k ρ F hF e =
      RepresentationInduction.inducedCoordinateForm (CongruenceSubgroup.Gamma0 M) k
        (scaledRepresentation M ρ) (scale M F) hF e := by
  rfl

/-- Applying the coordinate form applies the supplied equivalence to the induced value. -/
theorem inducedCoordinateForm_apply {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm M k ρ F hF e τ = e (inducedForm M k ρ F hF τ) := by
  classical
  rw [inducedCoordinateForm_def, inducedForm_def]
  exact RepresentationInduction.inducedCoordinateForm_apply (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF e τ

/-- Translation transported to the supplied coordinate carrier. -/
noncomputable def inducedCoordinateMonodromy {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  RepresentationInduction.inducedCoordinateMonodromy (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) e

/-- The coordinate monodromy is the conjugated induced translation operator. -/
theorem inducedCoordinateMonodromy_apply {ι : Type*} (M : ℕ)
    (ρ : Representation ℂ SL(2, ℤ) V)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (v : ι → ℂ) :
    inducedCoordinateMonodromy M ρ e v =
      e (inducedRepresentation M ρ ModularGroup.T (e.symm v)) := by
  rw [inducedRepresentation_eq]
  exact RepresentationInduction.inducedCoordinateMonodromy_apply (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) e v

/-- The width-one monodromy equation holds in any supplied coordinate equivalence. -/
theorem inducedCoordinateForm_monodromy {ι : Type*} (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) V) (F : ℍ → V)
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (τ : ℍ) :
    inducedCoordinateForm M k ρ F hF e ((1 : ℝ) +ᵥ τ) =
      inducedCoordinateMonodromy M ρ e (inducedCoordinateForm M k ρ F hF e τ) := by
  classical
  rw [inducedCoordinateForm_def, inducedCoordinateMonodromy]
  exact RepresentationInduction.inducedCoordinateForm_monodromy (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF e τ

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
  classical
  simp only [inducedCoordinateForm_def, inducedForm_def]
  exact RepresentationInduction.inducedCoordinateForm_eq_comp (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF e

section Eigenbasis

variable (M : ℕ) [NeZero M] (ρ : Representation ℂ SL(2, ℤ) V) [FiniteDimensional ℂ V]
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))

/-- A chosen eigenbasis for the action of translation on the induced representation. -/
noncomputable def inducedTranslationEigenbasis :
    Module.Basis (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ (InducedCarrier M ρ) :=
  RepresentationInduction.inducedTranslationEigenbasis (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

/-- Normalized exponents for the chosen translation eigenbasis: the real part of each shift `r j`
lies in `[0, 1)`, and induced translation acts on the `j`th basis vector by `exp (2 π i * r j)`. -/
noncomputable def inducedTranslationShift :
    Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  RepresentationInduction.inducedTranslationShift (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

/-- The shifts of the chosen basis have real parts in `[0, 1)`. -/
theorem inducedTranslationShift_re_mem_Ico
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    (inducedTranslationShift M ρ hT j).re ∈ Set.Ico 0 1 :=
  RepresentationInduction.inducedTranslationShift_re_mem_Ico (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (isSemisimple_inducedRepresentation_T_scaled M ρ hT) j

/-- Induced translation acts on the chosen basis by the exponentials of its shifts. -/
theorem inducedRepresentation_T_inducedTranslationEigenbasis
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) :
    inducedRepresentation M ρ ModularGroup.T (inducedTranslationEigenbasis M ρ hT j) =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift M ρ hT j) •
        inducedTranslationEigenbasis M ρ hT j := by
  rw [inducedRepresentation_eq]
  exact RepresentationInduction.inducedRepresentation_T_inducedTranslationEigenbasis
    (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT) j

/-- The induced representation written as invertible matrices in the chosen translation
eigenbasis. -/
noncomputable def chosenInducedMatrixRepresentation :
    SL(2, ℤ) →* GL (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ :=
  RepresentationInduction.chosenInducedMatrixRepresentation (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

/-- The chosen matrix representation evaluates to the matrix of the induced action. -/
@[simp]
theorem chosenInducedMatrixRepresentation_coe_apply (g : SL(2, ℤ)) :
    (chosenInducedMatrixRepresentation M ρ hT g :
      Matrix (Fin (Module.finrank ℂ (InducedCarrier M ρ)))
        (Fin (Module.finrank ℂ (InducedCarrier M ρ))) ℂ) =
      LinearMap.toMatrix (inducedTranslationEigenbasis M ρ hT)
        (inducedTranslationEigenbasis M ρ hT) (inducedRepresentation M ρ g) := by
  rw [inducedRepresentation_eq]
  exact RepresentationInduction.chosenInducedMatrixRepresentation_coe_apply
    (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT) g

/-- The chosen translation shifts form an exponent for the induced matrix representation. -/
theorem isExponent_chosenInducedMatrixRepresentation :
    IsExponent (chosenInducedMatrixRepresentation M ρ hT)
      (inducedTranslationShift M ρ hT) :=
  RepresentationInduction.isExponent_chosenInducedMatrixRepresentation
    (CongruenceSubgroup.Gamma0 M) (scaledRepresentation M ρ)
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

end Eigenbasis

section EigenCoordinates

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) V)
  (F : ℍ → V) [FiniteDimensional ℂ V]
  (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
    (scaledRepresentation M ρ) (scale M F))
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))

open Classical in
/-- The induced form expressed in the chosen translation eigenbasis. -/
noncomputable def chosenInducedEigenCoordinateForm :
    ℍ → Fin (Module.finrank ℂ (InducedCarrier M ρ)) → ℂ :=
  RepresentationInduction.chosenInducedEigenCoordinateForm (CongruenceSubgroup.Gamma0 M) k
    (scaledRepresentation M ρ) (scale M F) hF (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

open Classical in
/-- The level-raised eigencoordinates are the general ones for the scaled function. -/
theorem chosenInducedEigenCoordinateForm_def :
    chosenInducedEigenCoordinateForm M k ρ F hF hT =
      RepresentationInduction.chosenInducedEigenCoordinateForm (CongruenceSubgroup.Gamma0 M) k
        (scaledRepresentation M ρ) (scale M F) hF
        (isSemisimple_inducedRepresentation_T_scaled M ρ hT) := by
  rfl

/-- The chosen coordinates give the coefficients of the induced form in its translation basis. -/
theorem chosenInducedEigenCoordinateForm_apply (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT τ =
      (inducedTranslationEigenbasis M ρ hT).equivFun (inducedForm M k ρ F hF τ) := by
  classical
  rw [chosenInducedEigenCoordinateForm_def, inducedForm_def, inducedTranslationEigenbasis]
  exact RepresentationInduction.chosenInducedEigenCoordinateForm_apply
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F) hF
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT) τ

/-- Translation through the width-one cusp acts on the chosen component by its eigenvalue. -/
theorem chosenInducedEigenCoordinateForm_translate
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) (τ : ℍ) :
    chosenInducedEigenCoordinateForm M k ρ F hF hT ((1 : ℝ) +ᵥ τ) j =
      Complex.exp (2 * Real.pi * Complex.I * inducedTranslationShift M ρ hT j) *
        chosenInducedEigenCoordinateForm M k ρ F hF hT τ j := by
  classical
  rw [chosenInducedEigenCoordinateForm_def, inducedTranslationShift]
  exact RepresentationInduction.chosenInducedEigenCoordinateForm_translate
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F) hF
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT) j τ

end EigenCoordinates

section Analytic

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- An arbitrary finite coordinate equivalence preserves holomorphy of the induced form. -/
theorem mdifferentiable_inducedCoordinateForm {ι : Type*} [Fintype ι]
    (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
    (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F)) (hhol : MDiff F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ι → ℂ)
      (inducedCoordinateForm M k ρ F hF e) := by
  classical
  rw [inducedCoordinateForm_def]
  exact RepresentationInduction.mdifferentiable_inducedCoordinateForm (CongruenceSubgroup.Gamma0 M)
    k (scaledRepresentation M ρ) (scale M F) hF (mdifferentiable_scale M F hhol) e

/-- Each chosen induced eigencomponent is holomorphic. -/
theorem mdifferentiable_chosenInducedEigenCoordinateForm_component (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (CongruenceSubgroup.Gamma0 M)
      (scaledRepresentation M ρ) (scale M F))
    (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
    (j : Fin (Module.finrank ℂ (InducedCarrier M ρ))) (hhol : MDiff F) :
    MDiff (fun τ ↦ chosenInducedEigenCoordinateForm M k ρ F hF hT τ j) := by
  classical
  rw [chosenInducedEigenCoordinateForm_def]
  exact RepresentationInduction.mdifferentiable_chosenInducedEigenCoordinateForm_component
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F) hF
    (isSemisimple_inducedRepresentation_T_scaled M ρ hT) j (mdifferentiable_scale M F hhol)

/-- The induced form has an exponential bound on each strip in any finite coordinates. -/
theorem exists_isBigO_exp_inducedCoordinateForm_of_hasCuspExponentialGrowth
    {ι : Type*} [Fintype ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) (a b : ℝ) :
    ∃ C : ℝ, inducedCoordinateForm M k ρ F (isSlashCovariant_scale M k ρ F hF) e
      =O[atImInftyOnStrip a b] fun τ ↦ Real.exp (C * τ.im) := by
  classical
  simp only [inducedCoordinateForm_def]
  exact RepresentationInduction.exists_isBigO_exp_inducedCoordinateForm
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F)
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) e a b

/-- The finite coordinates of the induced form share an exponential bound on the width-one strip. -/
theorem exists_forall_norm_inducedCoordinateForm_apply_le_mul_exp_of_hasCuspExponentialGrowth
    {ι : Type*} [Finite ι] (M : ℕ) [NeZero M] (k : ℤ)
    (ρ : Representation ℂ SL(2, ℤ) W) (F : ℍ → W) [FiniteDimensional ℂ W]
    (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
      (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
    (hgrowth : HasCuspExponentialGrowth k F)
    (e : InducedCarrier M ρ ≃ₗ[ℂ] (ι → ℂ)) :
    ∃ C A Y : ℝ, 0 ≤ A ∧ ∀ (j : ι) (τ : ℍ), Y ≤ τ.im → τ.re ∈ Set.Icc 0 1 →
      ‖inducedCoordinateForm M k ρ F (isSlashCovariant_scale M k ρ F hF) e τ j‖ ≤
        A * Real.exp (C * τ.im) := by
  classical
  simp only [inducedCoordinateForm_def]
  exact RepresentationInduction.exists_forall_norm_inducedCoordinateForm_apply_le_mul_exp
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F)
    (isSlashCovariant_scale M k ρ F hF) (hgrowth.scale M k ρ F hF) e

variable (M : ℕ) [NeZero M] (k : ℤ) (ρ : Representation ℂ SL(2, ℤ) W)
  (F : ℍ → W) [FiniteDimensional ℂ W]
  (hF : IsSlashCovariant k (⊤ : Subgroup SL(2, ℤ))
    (ρ.comp (⊤ : Subgroup SL(2, ℤ)).subtype) F)
  (hT : Module.End.IsSemisimple (ρ ModularGroup.T))
  (j : Fin (Module.finrank ℂ (InducedCarrier M ρ)))

local notation "scaleCov" => isSlashCovariant_scale M k ρ F hF
local notation "gauge" => gaugeComponent (inducedTranslationShift M ρ hT)
  (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) j

/-- In the chosen translation eigenbasis, the scaled induced form is a vector-valued weak form
for the matrix realization of its induced representation. -/
theorem isVectorWeakForm_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    IsVectorWeakForm k (chosenInducedMatrixRepresentation M ρ hT)
      (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) := by
  classical
  rw [chosenInducedEigenCoordinateForm_def, chosenInducedMatrixRepresentation]
  exact RepresentationInduction.isVectorWeakForm_chosenInducedEigenCoordinateForm
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F)
    (isSlashCovariant_scale M k ρ F hF) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)
    (mdifferentiable_scale M F hhol) (hgrowth.scale M k ρ F hF)

/-- Each gauged eigencomponent descends to a function meromorphic at the width-one cusp. -/
theorem meromorphicAt_cuspFunction_gaugeComponent_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    MeromorphicAt (cuspFunction 1 gauge) 0 :=
  (isVectorWeakForm_chosenInducedEigenCoordinateForm M k ρ F hF hT hhol hgrowth)
    |>.meromorphicAt_cuspFunction_gaugeComponent
      (isExponent_chosenInducedMatrixRepresentation M ρ hT) j

/-- Each shifted Laurent series sums to its chosen eigencomponent for sufficiently large
imaginary part. See
`exists_locallyUniform_twistedExpansion_chosenInducedEigenCoordinateForm`
for the locally uniform expansion after a finite twist. -/
theorem eventually_hasSum_chosenInducedEigenCoordinateForm
    (hhol : MDiff F) (hgrowth : HasCuspExponentialGrowth k F) :
    ∀ᶠ τ : ℍ in atImInfty, HasSum
      (fun n : ℤ ↦ gaugeCoeff (inducedTranslationShift M ρ hT)
        (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) j n *
          Complex.exp (2 * Real.pi * Complex.I *
            (inducedTranslationShift M ρ hT j + n) * (τ : ℂ)))
      (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT τ j) :=
  (isVectorWeakForm_chosenInducedEigenCoordinateForm M k ρ F hF hT hhol hgrowth)
    |>.hasSum_gaugeCoeff (isExponent_chosenInducedMatrixRepresentation M ρ hT) j

/-- A finite Laurent twist of the chosen eigencomponent's gauge gives a locally uniformly
convergent power series on a disc at the cusp. -/
theorem exists_locallyUniform_twistedExpansion_chosenInducedEigenCoordinateForm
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
  classical
  rw [chosenInducedEigenCoordinateForm_def, inducedTranslationShift]
  exact
    RepresentationInduction.exists_locallyUniform_twistedExpansion_chosenInducedEigenCoordinateForm
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F)
    (isSlashCovariant_scale M k ρ F hF) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)
    (mdifferentiable_scale M F hhol) (hgrowth.scale M k ρ F hF) j

/-- There is one integer below which every gauged component's Laurent coefficients vanish. -/
theorem exists_forall_coeff_laurentQExpansion_chosenInducedEigenCoordinateForm_eq_zero :
    ∃ N : ℤ, ∀ i n, n < N →
      (UpperHalfPlane.laurentQExpansion 1 (gaugeComponent (inducedTranslationShift M ρ hT)
        (chosenInducedEigenCoordinateForm M k ρ F scaleCov hT) i)).coeff n = 0 := by
  classical
  rw [chosenInducedEigenCoordinateForm_def, inducedTranslationShift]
  exact RepresentationInduction.exists_forall_coeff_laurentQExpansion_gaugeComponent_eq_zero
    (CongruenceSubgroup.Gamma0 M) k (scaledRepresentation M ρ) (scale M F)
    (isSlashCovariant_scale M k ρ F hF) (isSemisimple_inducedRepresentation_T_scaled M ρ hT)

end Analytic

end TauCeti.ScaledRepresentationInduction
