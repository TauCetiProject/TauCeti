/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.GenericSpecialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Hopf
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

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  (D : CartanDatum ι X Y) (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

variable (hq : IsGenericQuantumParameter (laurentParameter K))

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
  have h : (genericSpecializationEquiv D K hq).toAlgHom = genericSpecialization D K hq :=
    DFunLike.ext' (coe_genericSpecializationEquiv D K hq)
  BialgEquiv.ofAlgEquiv (genericSpecializationEquiv D K hq)
    (by rw [h, counitAlgHom_comp_genericSpecialization])
    (by rw [h, bialgebra_comulAlgHom, map_genericSpecialization_comp_comulAlgHom])

@[simp]
theorem genericSpecializationBialgEquiv_toAlgEquiv :
    letI := IsIntegralFormTensorSeparated.of_isGenericQuantumParameter D K hq
    (genericSpecializationBialgEquiv D K hq).toAlgEquiv = genericSpecializationEquiv D K hq :=
  (rfl)

@[simp]
theorem genericSpecializationBialgEquiv_apply
    (x : QuantizedEnvelopingAlgebra D (laurentParameter K)) :
    genericSpecializationBialgEquiv D K hq x = genericSpecialization D K hq x :=
  congrFun (coe_genericSpecializationEquiv D K hq) x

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
