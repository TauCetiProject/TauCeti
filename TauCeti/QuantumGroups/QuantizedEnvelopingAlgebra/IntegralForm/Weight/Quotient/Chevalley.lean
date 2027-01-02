/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Weight.Quotient

/-!
# The Chevalley involution and the modules `U_R 1_μ`

Let `R` be a commutative `ℤ[v, v⁻¹]`-algebra and `U_R` the specialization of Lusztig's integral
form. The Chevalley involution of `U_R` maps the left ideal of the weight `μ` onto the left ideal of
`-μ`. So it induces an isomorphism of `R`-modules `U_R 1_μ ≃ U_R 1_(-μ)`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientChevalleyEquiv`: the isomorphism
  `U_R 1_μ ≃ U_R 1_(-μ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.map_specializedChevalleyInvolution_integralFormWeightIdeal`:
  the image of the left ideal of `μ` is the left ideal of `-μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.weightQuotientChevalleyEquiv_smul`: the isomorphism is
  semilinear for the Chevalley involution of `U_R`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Birkhäuser, 1993, §3.1 and Chapter 23.
-/

public section

open LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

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

variable {D R} in
/-- The Chevalley involution maps `u` into the left ideal of `-μ` if and only if `u` lies in the
left ideal of `μ`. -/
@[simp]
theorem specializedChevalleyInvolution_mem_integralFormWeightIdeal_neg {μ : X}
    {u : IntegralFormBaseChange D R} :
    specializedChevalleyInvolution D R u ∈ integralFormWeightIdeal D R (-μ) ↔
      u ∈ integralFormWeightIdeal D R μ := by
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have h := integralFormWeightIdeal_le_comap D R (-μ) hu
    rwa [Ideal.mem_comap, RingHom.coe_coe, neg_neg,
      specializedChevalleyInvolution_specializedChevalleyInvolution] at h
  · have h := integralFormWeightIdeal_le_comap D R μ hu
    rwa [Ideal.mem_comap, RingHom.coe_coe] at h

/-- The Chevalley involution maps the left ideal of `μ` onto the left ideal of `-μ`. -/
theorem map_specializedChevalleyInvolution_integralFormWeightIdeal (μ : X) :
    ((integralFormWeightIdeal D R μ).restrictScalars R).map
        (specializedChevalleyInvolution D R).toLinearEquiv.toLinearMap =
      (integralFormWeightIdeal D R (-μ)).restrictScalars R := by
  ext u
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, LinearEquiv.coe_toLinearMap,
    AlgEquiv.toLinearEquiv_apply]
  refine ⟨?_, fun hu => ⟨specializedChevalleyInvolution D R u, ?_,
    specializedChevalleyInvolution_specializedChevalleyInvolution u⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact specializedChevalleyInvolution_mem_integralFormWeightIdeal_neg.2 hw
  · rwa [← specializedChevalleyInvolution_mem_integralFormWeightIdeal_neg,
      specializedChevalleyInvolution_specializedChevalleyInvolution]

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
      Submodule.Quotient.mk (specializedChevalleyInvolution D R u) := by
  rw [weightQuotientChevalleyEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply, Submodule.Quotient.restrictScalarsEquiv_mk, LinearEquiv.coe_toLinearMap,
    AlgEquiv.toLinearEquiv_apply]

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

variable (D R) in
/-- The inverse of the isomorphism `U_R 1_μ ≃ U_R 1_(-μ)` maps `1_(-μ)` to `1_μ`. -/
@[simp]
theorem weightQuotientChevalleyEquiv_symm_weightGenerator (μ : X) :
    (weightQuotientChevalleyEquiv D R μ).symm (weightGenerator D R (-μ)) =
      weightGenerator D R μ := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientChevalleyEquiv_weightGenerator]

/-- The isomorphism `U_R 1_μ ≃ U_R 1_(-μ)` is semilinear for the Chevalley involution of `U_R`. -/
@[simp]
theorem weightQuotientChevalleyEquiv_smul (μ : X) (u : IntegralFormBaseChange D R)
    (z : WeightQuotient D R μ) : weightQuotientChevalleyEquiv D R μ (u • z) =
      specializedChevalleyInvolution D R u • weightQuotientChevalleyEquiv D R μ z := by
  obtain ⟨u', rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul, weightQuotientChevalleyEquiv_mk,
    weightQuotientChevalleyEquiv_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
    map_mul]

/-- The inverse of the isomorphism `U_R 1_μ ≃ U_R 1_(-μ)` is semilinear for the Chevalley involution
of `U_R`. -/
@[simp]
theorem weightQuotientChevalleyEquiv_symm_smul (μ : X) (u : IntegralFormBaseChange D R)
    (z : WeightQuotient D R (-μ)) : (weightQuotientChevalleyEquiv D R μ).symm (u • z) =
      specializedChevalleyInvolution D R u • (weightQuotientChevalleyEquiv D R μ).symm z := by
  rw [LinearEquiv.symm_apply_eq, weightQuotientChevalleyEquiv_smul,
    specializedChevalleyInvolution_specializedChevalleyInvolution, LinearEquiv.apply_symm_apply]

end TauCeti.QuantizedEnvelopingAlgebra
