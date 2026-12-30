/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.PositiveBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient

/-!
# The Chevalley involution and the modules `U_R 1_μ`

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. The Chevalley involution of `U_R` exchanges the images of `R ⊗ U_A⁺` and `R ⊗ U_A⁻`, and it
maps the left ideal of the weight `μ` onto the left ideal of `-μ`. So it induces an isomorphism of
`R`-modules `U_R 1_μ ≃ U_R 1_(-μ)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientChevalleyEquiv`: the isomorphism
  `U_R 1_μ ≃ U_R 1_(-μ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedChevalleyInvolution_positiveToForm`,
  `TauCeti.QuantizedEnvelopingAlgebra.specializedChevalleyInvolution_negativeToForm`: the Chevalley
  involution of `U_R` restricts to the isomorphism `R ⊗ U_A⁺ ≃ R ⊗ U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.map_specializedChevalleyInvolution_integralFormWeightIdeal`:
  the image of the left ideal of `μ` is the left ideal of `-μ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §3.1 and Chapter 23.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-! ### The two halves -/

/-- On the image of `R ⊗ U_A⁺` the Chevalley involution of `U_R` is the isomorphism
`R ⊗ U_A⁺ ≃ R ⊗ U_A⁻`. -/
@[simp]
theorem specializedChevalleyInvolution_positiveToForm (y : PositiveBaseChange D R) :
    specializedChevalleyInvolution D R (positiveToForm D R R y) =
      negativeToForm D R R (positiveEquivNegative D R y) := by
  have h : (specializedChevalleyInvolution D R).toAlgHom.comp (positiveToForm D R R) =
      (negativeToForm D R R).comp (positiveEquivNegative D R).toAlgHom :=
    positive_algHom_ext fun i n => by simp
  exact DFunLike.congr_fun h y

/-- On the image of `R ⊗ U_A⁻` the Chevalley involution of `U_R` is the inverse of the isomorphism
`R ⊗ U_A⁺ ≃ R ⊗ U_A⁻`. -/
@[simp]
theorem specializedChevalleyInvolution_negativeToForm (x : NegativeBaseChange D R) :
    specializedChevalleyInvolution D R (negativeToForm D R R x) =
      positiveToForm D R R ((positiveEquivNegative D R).symm x) := by
  obtain ⟨y, rfl⟩ := (positiveEquivNegative D R).surjective x
  rw [← specializedChevalleyInvolution_positiveToForm, AlgEquiv.symm_apply_apply,
    specializedChevalleyInvolution_specializedChevalleyInvolution]

/-! ### The modules `U_R 1_μ` -/

variable (D R)

private theorem integralFormWeightIdeal_le_comap (μ : X) :
    integralFormWeightIdeal D R μ ≤
      (integralFormWeightIdeal D R (-μ)).comap (specializedChevalleyInvolution D R) := by
  rw [integralFormWeightIdeal_def D R μ, Ideal.span_le]
  rintro _ (⟨y, rfl⟩ | ⟨p, rfl⟩)
  · rw [SetLike.mem_coe, Ideal.mem_comap, integralFormWeightIdeal_def]
    exact Ideal.subset_span (Or.inl ⟨-y, by simp only [map_sub, RingHom.coe_coe, AlgEquiv.commutes,
      specializedChevalleyInvolution_specializedK, map_neg, LinearMap.neg_apply, neg_neg]⟩)
  · rw [SetLike.mem_coe, Ideal.mem_comap, integralFormWeightIdeal_def]
    exact Ideal.subset_span (Or.inr ⟨(-p.1, p.2), by simp only [map_sub, RingHom.coe_coe,
      AlgEquiv.commutes, specializedChevalleyInvolution_specializedToralBinomial, map_neg,
      LinearMap.neg_apply, neg_neg]⟩)

/-- The Chevalley involution maps the left ideal of `μ` onto the left ideal of `-μ`. -/
theorem map_specializedChevalleyInvolution_integralFormWeightIdeal (μ : X) :
    ((integralFormWeightIdeal D R μ).restrictScalars R).map
        (specializedChevalleyInvolution D R).toLinearEquiv.toLinearMap =
      (integralFormWeightIdeal D R (-μ)).restrictScalars R := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (integralFormWeightIdeal_le_comap D R μ))
    fun u hu => ⟨specializedChevalleyInvolution D R u, ?_,
      specializedChevalleyInvolution_specializedChevalleyInvolution u⟩
  have h := integralFormWeightIdeal_le_comap D R (-μ) hu
  rw [neg_neg] at h
  exact h

/-- The isomorphism of `R`-modules `U_R 1_μ ≃ U_R 1_(-μ)` induced by the Chevalley involution. -/
noncomputable def weightQuotientChevalleyEquiv (μ : X) :
    WeightQuotient D R μ ≃ₗ[R] WeightQuotient D R (-μ) :=
  (Submodule.Quotient.restrictScalarsEquiv R (integralFormWeightIdeal D R μ)).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (specializedChevalleyInvolution D R).toLinearEquiv
      (map_specializedChevalleyInvolution_integralFormWeightIdeal D R μ) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv R (integralFormWeightIdeal D R (-μ))

variable {D R}

@[simp]
theorem weightQuotientChevalleyEquiv_mk (μ : X) (u : IntegralFormBaseChange D R) :
    weightQuotientChevalleyEquiv D R μ (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (specializedChevalleyInvolution D R u) := (rfl)

@[simp]
theorem weightQuotientChevalleyEquiv_symm_mk (μ : X) (u : IntegralFormBaseChange D R) :
    (weightQuotientChevalleyEquiv D R μ).symm (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (specializedChevalleyInvolution D R u) := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientChevalleyEquiv_mk,
    specializedChevalleyInvolution_specializedChevalleyInvolution]

variable (D R) in
/-- The isomorphism `U_R 1_μ ≃ U_R 1_(-μ)` maps `1_μ` to `1_(-μ)`. -/
@[simp]
theorem weightQuotientChevalleyEquiv_weightGenerator (μ : X) :
    weightQuotientChevalleyEquiv D R μ (weightGenerator D R μ) = weightGenerator D R (-μ) := by
  rw [weightGenerator_def, weightQuotientChevalleyEquiv_mk, map_one, weightGenerator_def]

/-- The isomorphism `U_R 1_μ ≃ U_R 1_(-μ)` is semilinear for the Chevalley involution of `U_R`. -/
@[simp]
theorem weightQuotientChevalleyEquiv_smul (μ : X) (u : IntegralFormBaseChange D R)
    (z : WeightQuotient D R μ) : weightQuotientChevalleyEquiv D R μ (u • z) =
      specializedChevalleyInvolution D R u • weightQuotientChevalleyEquiv D R μ z := by
  obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, weightQuotientChevalleyEquiv_mk,
    weightQuotientChevalleyEquiv_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
    map_mul]

end TauCeti.QuantizedEnvelopingAlgebra
