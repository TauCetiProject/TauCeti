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

local notation "φ" => mapAlg (D := D) (K := K) (L := K)
  (q := algebraMap 𝓡 K (parameter : 𝓡)) (algebraMap_parameter_eq_laurentParameter K)

section Tower

variable [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]

/-- The composite `K ⊗_A U_A ≃ K ⊗_R (R ⊗_A U_A) ≃ K ⊗_R U_R ≃ U_q`. -/
private def viaLocalization :
    IntegralFormBaseChange D K →ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  (φ).comp <| ((specializedBaseChangeEquiv D 𝓡 K).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (integralFormLocalizationEquiv D Qv)).trans
      (localizedFormBaseChangeEquiv D Qv K)).toAlgHom

private theorem viaLocalization_specializedMap (u : IntegralFormBaseChange D 𝓡) :
    viaLocalization D K (specializedMap D 𝓡 K u) =
      φ (localizedFormSpecialize D Qv K (integralFormLocalizationEquiv D Qv u)) := by
  simp [viaLocalization]

private theorem viaLocalization_one_tmul (x : integralForm D Qv) :
    viaLocalization D K (1 ⊗ₜ x) =
      φ (localizedFormSpecialize D Qv K (integralFormToLocalizedForm D Qv x)) := by
  have h : (1 ⊗ₜ[𝓐] x : IntegralFormBaseChange D K) =
      specializedMap D 𝓡 K (1 ⊗ₜ x) := by simp
  rw [h, viaLocalization_specializedMap]
  simp

private theorem viaLocalization_leftInverse
    (hq : IsGenericQuantumParameter (laurentParameter K)) :
    Function.LeftInverse (viaLocalization D K) (genericSpecialization D K hq) := by
  suffices (viaLocalization D K).comp (genericSpecialization D K hq) = AlgHom.id K _ from
    fun x => DFunLike.congr_fun this x
  apply hom_ext
  · intro i
    simp [specializedDividedE_def, viaLocalization_one_tmul]
  · intro i
    simp [specializedDividedF_def, viaLocalization_one_tmul]
  · intro y
    simp [specializedK_def, viaLocalization_one_tmul]

end Tower

variable (hq : IsGenericQuantumParameter (laurentParameter K))

/-- The generator-preserving map to the specialized integral form is injective for
every generic parameter, including in positive characteristic. -/
theorem genericSpecialization_injective :
    Function.Injective (genericSpecialization D K hq) := by
  let := laurentAlgebra K hq
  have := isScalarTower_laurentAlgebra K hq
  exact (viaLocalization_leftInverse D K hq).injective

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

private theorem genericSpecializationEquiv_symm_eq_viaLocalization
    [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K] :
    ⇑(genericSpecializationEquiv D K hq).symm = ⇑(viaLocalization D K) :=
  ((viaLocalization_leftInverse D K hq).eq_rightInverse
    (genericSpecializationEquiv D K hq).rightInverse_symm).symm

/-- The inverse comparison on the entire localized form agrees with specialization
through the triangular decomposition. -/
@[simp]
theorem genericSpecializationEquiv_symm_specializedMap [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]
    (u : IntegralFormBaseChange D 𝓡) :
    (genericSpecializationEquiv D K hq).symm (specializedMap D 𝓡 K u) =
      φ (localizedFormSpecialize D Qv K (integralFormLocalizationEquiv D Qv u)) := by
  rw [genericSpecializationEquiv_symm_eq_viaLocalization, viaLocalization_specializedMap]

/-- On pure tensors, the inverse specializes the integral factor through the localized form. -/
@[simp]
theorem genericSpecializationEquiv_symm_tmul [Algebra 𝓡 K] [IsScalarTower 𝓐 𝓡 K]
    (a : K) (x : integralForm D Qv) :
    (genericSpecializationEquiv D K hq).symm (a ⊗ₜ x) =
      a • φ (localizedFormSpecialize D Qv K (integralFormToLocalizedForm D Qv x)) := by
  rw [genericSpecializationEquiv_symm_eq_viaLocalization, TensorProduct.tmul_eq_smul_one_tmul,
    map_smul, viaLocalization_one_tmul]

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

/-- Specialization sends the shifted binomial at `q^d` and `K_(d y)` to its integral image. -/
@[simp]
theorem genericSpecialization_toralBinomial_pow_smul (d : ℕ) (y : Y) (c : ℤ) (n : ℕ) :
    genericSpecialization D K hq
      (toralBinomial D (laurentParameter K) (laurentParameter K ^ d) (d • y) c n) =
        specializedToralBinomialPow D K d y c n := by
  rw [genericSpecialization_toralBinomial_pow D K hq d _ _
    (toralBinomial_pow_mem_integralForm D (isGenericQuantumParameter_laurentParameter Qv) d y c),
    toSpecialized_apply, specializedToralBinomialPow_def]

/-- The inverse carries each shifted toral binomial at a natural power of the parameter
to the corresponding binomial in the presentation. -/
@[simp]
theorem genericSpecializationEquiv_symm_specializedToralBinomialPow
    (d : ℕ) (y : Y) (c : ℤ) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedToralBinomialPow D K d y c n) =
      toralBinomial D (laurentParameter K) (laurentParameter K ^ d) (d • y) c n := by
  apply genericSpecialization_injective D K hq
  simp

@[simp]
theorem genericSpecializationEquiv_symm_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedSimpleToralBinomial D K i n) =
      simpleToralBinomial D (laurentParameter K) i n := by
  simpa only [specializedToralBinomialPow_symmetrizer_coroot, simpleToralBinomial_def,
    D.simpleTorus_def] using genericSpecializationEquiv_symm_specializedToralBinomialPow
      D K hq (D.symmetrizer i) (D.coroot i) 0 n

@[simp]
theorem genericSpecializationEquiv_symm_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    (genericSpecializationEquiv D K hq).symm (specializedToralBinomial D K y c n) =
      toralBinomial D (laurentParameter K) (laurentParameter K) y c n := by
  simpa only [specializedToralBinomialPow_one_left, pow_one, one_smul] using
    genericSpecializationEquiv_symm_specializedToralBinomialPow D K hq 1 y c n

/-! ### The Hopf comparison -/

/-- The generic specialization preserves the counit. -/
@[simp]
theorem counitAlgHom_comp_genericSpecialization :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    (Bialgebra.counitAlgHom K _).comp (genericSpecialization D K hq) =
      Bialgebra.counitAlgHom K _ := by
  apply hom_ext <;> intro <;> simp

/-- The generic specialization intertwines the coproducts. -/
@[simp]
theorem map_genericSpecialization_comp_comulAlgHom :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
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
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    QuantizedEnvelopingAlgebra D (laurentParameter K) ≃ₐc[K] IntegralFormBaseChange D K :=
  letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
  BialgEquiv.ofAlgEquiv (genericSpecializationEquiv D K hq)
    (counitAlgHom_comp_genericSpecialization D K hq)
    (by rw [bialgebra_comulAlgHom]; exact map_genericSpecialization_comp_comulAlgHom D K hq)

@[simp]
theorem genericSpecializationBialgEquiv_toAlgEquiv :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    (genericSpecializationBialgEquiv D K hq).toAlgEquiv = genericSpecializationEquiv D K hq :=
  (rfl)

@[simp]
theorem genericSpecializationBialgEquiv_apply
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    genericSpecializationBialgEquiv D K hq x = genericSpecialization D K hq x := (rfl)

@[simp]
theorem genericSpecializationBialgEquiv_symm_apply (x : IntegralFormBaseChange D K) :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    (genericSpecializationBialgEquiv D K hq).symm x =
      (genericSpecializationEquiv D K hq).symm x := (rfl)

/-- The antipode given by the linear equivalence on the presentation specializes to
the antipode induced from the integral form. -/
@[simp]
theorem genericSpecialization_antipodeLinearEquiv
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    genericSpecialization D K hq (antipodeLinearEquiv D (laurentParameter K) x) =
      HopfAlgebra.antipode K (genericSpecialization D K hq x) := by
  have := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
  simpa only [hopfAlgebra_antipode, LinearEquiv.coe_toLinearMap,
    genericSpecializationBialgEquiv_apply]
    using BialgHomClass.map_antipode (genericSpecializationBialgEquiv D K hq) x

end TauCeti.QuantizedEnvelopingAlgebra
