/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.GenericSpecialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.IntegralForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Localized.Specialization
public import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Generic specialization is a Hopf algebra isomorphism

Let `A = ℤ[v, v⁻¹]`, let `K` be a field over `A` and suppose the image `q` of `v` has
infinite multiplicative order. The map `genericSpecialization` from the presentation
over `K` to the base change of Lusztig's integral form is injective. Its inverse is
specialization in stages, through the Serre coefficient ring `R`. Only the maps
`R → ℚ(v)` and `R → K` are needed, so this applies in arbitrary characteristic and
at algebraic values of the parameter.

The comparison uses the triangular decomposition through `localizedFormBaseChangeEquiv`.
It identifies the given coproducts and counits. As for any bialgebra equivalence of
Hopf algebras, compatibility with antipodes follows from `BialgHomClass.map_antipode`.

## References

* T. Tanisaki, *Characters of integrable highest weight modules over a quantum group*,
  arXiv:1506.00826, §3, for specialization through the localized form.
-/

public section

noncomputable section

open LaurentPolynomial TensorProduct TauCeti.SerreCoefficientRing

namespace TauCeti.QuantizedEnvelopingAlgebra

local notation "𝓐" => ℤ[T;T⁻¹]
local notation "𝓡" => SerreCoefficientRing
local notation "Qv" => FractionRing ℤ[T;T⁻¹]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K : Type*) [Field K] [Algebra 𝓐 K]

section Tower

variable [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]

/-- The composite `K ⊗_A U_A ≃ K ⊗_R (R ⊗_A U_A) ≃ K ⊗_R U_R ≃ U_q`. -/
private def viaLocalization :
    IntegralFormBaseChange D K ≃ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  (specializedBaseChangeEquiv D 𝓡 K).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (integralFormLocalizationEquiv D Qv)).trans <|
    (localizedFormBaseChangeEquiv D Qv K).trans
      (parameterCongr D (algebraMap_parameter_eq_laurentParameter K))

private theorem viaLocalization_specializedMap (u : IntegralFormBaseChange D 𝓡) :
    viaLocalization D K (specializedMap D 𝓡 K u) =
      parameterCongr D (algebraMap_parameter_eq_laurentParameter K)
        (localizedFormSpecialize D Qv K (integralFormLocalizationEquiv D Qv u)) := by
  simp [viaLocalization]

private theorem viaLocalization_one_tmul (x : integralForm D Qv) :
    viaLocalization D K (1 ⊗ₜ x) =
      parameterCongr D (algebraMap_parameter_eq_laurentParameter K)
        (localizedFormSpecialize D Qv K (integralFormToLocalizedForm D Qv x)) := by
  have h : (1 ⊗ₜ[𝓐] x : IntegralFormBaseChange D K) =
      specializedMap D 𝓡 K (1 ⊗ₜ x) := by simp
  rw [h, viaLocalization_specializedMap]
  simp

private theorem viaLocalization_comp_genericSpecialization
    (hq : IsGenericQuantumParameter (laurentParameter K)) :
    (viaLocalization D K).toAlgHom.comp (genericSpecialization D K hq) = AlgHom.id K _ := by
  apply hom_ext
  · intro i
    have h : integralFormToLocalizedForm D Qv
        ⟨_, quantumDividedPower_e_mem_integralForm i 1⟩ =
        ⟨_, e_mem_localizedForm D Qv i⟩ := by
      apply Subtype.ext
      simp [quantumDividedPower_one
        (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv i).sub_inv_ne_zero]
    simp [specializedDividedE_def, viaLocalization_one_tmul, h]
  · intro i
    have h : integralFormToLocalizedForm D Qv
        ⟨_, quantumDividedPower_f_mem_integralForm i 1⟩ =
        ⟨_, f_mem_localizedForm D Qv i⟩ := by
      apply Subtype.ext
      simp [quantumDividedPower_one
        (isGenericQuantumParameter_laurentParameter_pow_symmetrizer D Qv i).sub_inv_ne_zero]
    simp [specializedDividedF_def, viaLocalization_one_tmul, h]
  · intro y
    have h : integralFormToLocalizedForm D Qv ⟨_, k_mem_integralForm y⟩ =
        ⟨_, k_mem_localizedForm D Qv y⟩ := Subtype.ext (by simp)
    simp [specializedK_def, viaLocalization_one_tmul, h]

end Tower

variable (hq : IsGenericQuantumParameter (laurentParameter K))

/-- The generator-preserving map to the specialized integral form is injective for
every generic parameter, including in positive characteristic. -/
theorem genericSpecialization_injective :
    Function.Injective (genericSpecialization D K hq) := by
  let := laurentAlgebra K hq
  have := isScalarTower_laurentAlgebra K hq
  exact Function.LeftInverse.injective (g := viaLocalization D K) fun x =>
    DFunLike.congr_fun (viaLocalization_comp_genericSpecialization D K hq) x

/-- The generator-preserving isomorphism between the presentation and the specialized
integral form at a generic parameter in any field. -/
def genericSpecializationEquiv :
    QuantizedEnvelopingAlgebra D (laurentParameter K) ≃ₐ[K] IntegralFormBaseChange D K :=
  AlgEquiv.ofBijective (genericSpecialization D K hq)
    ⟨genericSpecialization_injective D K hq, genericSpecialization_surjective D K hq⟩

@[simp]
theorem genericSpecializationEquiv_apply (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    genericSpecializationEquiv D K hq x = genericSpecialization D K hq x := (rfl)

@[simp]
theorem genericSpecializationEquiv_symm_genericSpecialization
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    (genericSpecializationEquiv D K hq).symm (genericSpecialization D K hq x) = x := by
  rw [← genericSpecializationEquiv_apply, AlgEquiv.symm_apply_apply]

@[simp]
theorem genericSpecialization_genericSpecializationEquiv_symm (x : IntegralFormBaseChange D K) :
    genericSpecialization D K hq ((genericSpecializationEquiv D K hq).symm x) = x := by
  rw [← genericSpecializationEquiv_apply, AlgEquiv.apply_symm_apply]

/-- The inverse comparison on the entire localized form agrees with specialization
through the triangular decomposition. -/
@[simp]
theorem genericSpecializationEquiv_symm_specializedMap [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]
    (u : IntegralFormBaseChange D 𝓡) :
    (genericSpecializationEquiv D K hq).symm (specializedMap D 𝓡 K u) =
      parameterCongr D (algebraMap_parameter_eq_laurentParameter K)
        (localizedFormSpecialize D Qv K (integralFormLocalizationEquiv D Qv u)) := by
  rw [← viaLocalization_specializedMap]
  obtain ⟨x, hx⟩ := genericSpecialization_surjective D K hq (specializedMap D 𝓡 K u)
  rw [← hx, genericSpecializationEquiv_symm_genericSpecialization]
  exact (DFunLike.congr_fun (viaLocalization_comp_genericSpecialization D K hq) x).symm

@[simp]
theorem genericSpecializationEquiv_symm_specializedK (y : Y) :
    (genericSpecializationEquiv D K hq).symm (specializedK D K y) =
      k D (laurentParameter K) y := by
  apply genericSpecialization_injective D K hq
  simp

@[simp]
theorem genericSpecializationEquiv_symm_specializedDividedE (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedDividedE D K i n) =
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D _ i) n := by
  apply genericSpecialization_injective D K hq
  simp

@[simp]
theorem genericSpecializationEquiv_symm_specializedDividedF (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedDividedF D K i n) =
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (f D _ i) n := by
  apply genericSpecialization_injective D K hq
  simp

@[simp]
theorem genericSpecializationEquiv_symm_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedSimpleToralBinomial D K i n) =
      simpleToralBinomial D (laurentParameter K) i n := by
  apply genericSpecialization_injective D K hq
  simp

@[simp]
theorem genericSpecializationEquiv_symm_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedToralBinomial D K y c n) =
      toralBinomial D (laurentParameter K) (laurentParameter K) y c n := by
  apply genericSpecialization_injective D K hq
  simp

/-! ### The Hopf comparison -/

/-- At a generic parameter the Hopf operations descend to the specialized integral form.
The intermediate localization is a principal ideal domain. -/
theorem IsIntegralFormTensorSeparated.of_isGenericQuantumParameter
    (h : IsGenericQuantumParameter (laurentParameter K)) : IsIntegralFormTensorSeparated D K := by
  let := laurentAlgebra K h
  have := isScalarTower_laurentAlgebra K h
  have : IsIntegralFormTensorSeparated D 𝓡 := .of_isDedekindDomain D 𝓡
    (Algebra.algebraMapSubmonoid 𝓐 serreCoefficientDenominators)
  exact .of_isScalarTower (R := 𝓡) D K

section Hopf

variable [IsIntegralFormTensorSeparated D K]

/-- The generic specialization preserves the counit. -/
@[simp]
theorem counitAlgHom_comp_genericSpecialization :
    (Bialgebra.counitAlgHom K _).comp (genericSpecialization D K hq) =
      Bialgebra.counitAlgHom K _ := by
  apply hom_ext <;> intro <;> simp

/-- The generic specialization intertwines the coproducts. -/
@[simp]
theorem map_genericSpecialization_comp_comulAlgHom :
    (Algebra.TensorProduct.map (genericSpecialization D K hq)
      (genericSpecialization D K hq)).comp (comulAlgHom D (laurentParameter K)) =
        (Bialgebra.comulAlgHom K _).comp (genericSpecialization D K hq) := by
  apply hom_ext
  · intro i
    simp [comul_specializedDividedE, Finset.sum_range_succ, add_comm]
  · intro i
    simp [comul_specializedDividedF, Finset.sum_range_succ, add_comm]
  · intro y
    simp

/-- **Generic specialization of the quantum group as a Hopf algebra isomorphism.**
The specialized Hopf structure is available at every generic parameter by
`IsIntegralFormTensorSeparated.of_isGenericQuantumParameter`. -/
def genericSpecializationBialgEquiv :
    QuantizedEnvelopingAlgebra D (laurentParameter K) ≃ₐc[K] IntegralFormBaseChange D K :=
  BialgEquiv.ofAlgEquiv (genericSpecializationEquiv D K hq)
    (counitAlgHom_comp_genericSpecialization D K hq)
    (by rw [bialgebra_comulAlgHom]; exact map_genericSpecialization_comp_comulAlgHom D K hq)

@[simp]
theorem genericSpecializationBialgEquiv_toAlgEquiv :
    (genericSpecializationBialgEquiv D K hq).toAlgEquiv = genericSpecializationEquiv D K hq :=
  (rfl)

@[simp]
theorem genericSpecializationBialgEquiv_apply
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    genericSpecializationBialgEquiv D K hq x = genericSpecialization D K hq x := (rfl)

@[simp]
theorem genericSpecializationBialgEquiv_symm_apply (x : IntegralFormBaseChange D K) :
    (genericSpecializationBialgEquiv D K hq).symm x =
      (genericSpecializationEquiv D K hq).symm x := (rfl)

/-- The antipode given by the linear equivalence on the presentation specializes to
the antipode induced from the integral form. -/
@[simp]
theorem genericSpecialization_antipodeLinearEquiv
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    genericSpecialization D K hq (antipodeLinearEquiv D (laurentParameter K) x) =
      HopfAlgebra.antipode K (genericSpecialization D K hq x) := by
  simpa only [hopfAlgebra_antipode, LinearEquiv.coe_toLinearMap,
    genericSpecializationBialgEquiv_apply]
    using BialgHomClass.map_antipode (genericSpecializationBialgEquiv D K hq) x

end Hopf

end TauCeti.QuantizedEnvelopingAlgebra
