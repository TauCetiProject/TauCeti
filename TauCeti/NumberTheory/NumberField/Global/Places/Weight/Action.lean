/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Reduction
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Galois action on global weights

Transport along the permutation of places preserves total degree and the parity
condition at complex places. It commutes with the inclusion of integral weights
and with reduction of the slopes modulo integers. The formula
`smul_globalWeight_apply` evaluates each transported slope. The lemmas
`smul_integralWeight` and `weightResidue_smul` compare both maps with transport.
-/

public section

open NumberField Finsupp
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Galois automorphisms transport slopes along their permutation of the places. -/
noncomputable instance globalWeightDistribMulAction :
    DistribMulAction (K ≃ₐ[F] K) (globalWeight K) where
  smul σ x := ⟨equivMapDomain (MulAction.toPerm σ) x.val, by
    obtain ⟨hx, h⟩ := (mem_globalWeight K _).mp x.property
    refine (mem_globalWeight K _).mpr ⟨?_, fun w ↦ ?_⟩
    · rw [equivMapDomain_eq_mapDomain, degree_mapDomain, hx]
    · obtain ⟨n, hn, he⟩ := h (σ⁻¹ • w)
      exact ⟨n, hn, fun hw ↦ he (InfinitePlace.isComplex_smul_iff.mpr hw)⟩⟩
  one_smul x := by
    apply Subtype.ext
    ext v
    exact congrArg x.val (by rw [inv_one]; exact one_smul (K ≃ₐ[F] K) v :
      (1 : K ≃ₐ[F] K)⁻¹ • v = v)
  mul_smul σ τ x := by
    apply Subtype.ext
    ext v
    exact congrArg x.val (by rw [mul_inv_rev]; exact mul_smul τ⁻¹ σ⁻¹ v :
      (σ * τ)⁻¹ • v = τ⁻¹ • σ⁻¹ • v)
  smul_zero _ := Subtype.ext (Finsupp.ext fun _ ↦ rfl)
  smul_add _ _ _ := Subtype.ext (Finsupp.ext fun _ ↦ rfl)

/-- The slope at a place comes from its inverse image. -/
@[simp] theorem smul_globalWeight_apply (σ : K ≃ₐ[F] K) (x : globalWeight K) (v : Place K) :
    (σ • x).val v = x.val (σ⁻¹ • v) := (rfl)

/-- Transporting an integral family before inclusion gives the transported weight. -/
-- This expands the integral family into an explicit subtype, so it is not a simp rule.
theorem smul_integralWeight (σ : K ≃ₐ[F] K) (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    σ • integralWeight K x = integralWeight K
      ⟨equivMapDomain (MulAction.toPerm σ) x.val, by
        rw [AddMonoidHom.mem_ker, equivMapDomain_eq_mapDomain, degree_mapDomain]
        exact x.property⟩ := by
  apply Subtype.ext
  ext v
  simp only [smul_globalWeight_apply, integralWeight_apply, equivMapDomain_apply,
    MulAction.toPerm_symm_apply]

/-- Reduction modulo integers commutes with transport of places. -/
-- This introduces a permutation of the domain, so it is not a simp rule.
theorem weightResidue_smul (σ : K ≃ₐ[F] K) (x : globalWeight K) :
    weightResidue K (σ • x) = equivMapDomain (MulAction.toPerm σ) (weightResidue K x) := by
  ext v
  simp only [equivMapDomain_apply, weightResidue_apply, smul_globalWeight_apply,
    MulAction.toPerm_symm_apply]

end TauCeti.GlobalNumberFields
