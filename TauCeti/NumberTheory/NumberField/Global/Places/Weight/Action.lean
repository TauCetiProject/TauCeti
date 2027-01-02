/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.QuotientAddGroup
public import TauCeti.NumberTheory.NumberField.Global.Places.Weight.Reduction
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

/-!
# Galois action on global weights

For a finite Galois extension, the weights of a simple object in Kottwitz's global
category form an orbit at a level where they are defined. A field automorphism
permutes slopes by acting on places. The map `integralWeight` identifies integral
families of degree zero with a stable subgroup. For the negative of a weight,
`AlgEquiv.weightResidue_smul` describes how its local invariants move along the orbit.

The action on unrestricted families is Mathlib's domain action, enabled only locally
to avoid competing with the action on coefficients.
-/

public section

open NumberField Finsupp
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Transport of slopes by the action of field automorphisms on places. -/
noncomputable instance globalWeightDistribMulAction :
    DistribMulAction (K ≃ₐ[F] K) (globalWeight K) :=
  (globalWeight K).restrictDistribMulAction (G := K ≃ₐ[F] K) fun σ x hx ↦ by
    obtain ⟨hx, h⟩ := (mem_globalWeight K _).mp hx
    refine (mem_globalWeight K _).mpr ⟨?_, fun w ↦ ?_⟩
    · rw [comapSMul_def, degree_mapDomain, hx]
    · obtain ⟨n, hn, he⟩ := h (σ⁻¹ • w)
      refine ⟨n, ?_, fun hw ↦ he (InfinitePlace.isComplex_smul_iff.mpr hw)⟩
      rw [comapSMul_apply, Sum.smul_inr, hn]

/-- The slope at a place comes from its inverse image. -/
@[simp] theorem _root_.AlgEquiv.smul_globalWeight_apply (σ : K ≃ₐ[F] K)
    (x : globalWeight K) (v : Place K) :
    (σ • x).val v = x.val (σ⁻¹ • v) :=
  comapSMul_apply σ x.val v

/-- The underlying family is transported by the permutation of places. -/
theorem _root_.AlgEquiv.coe_smul_globalWeight (σ : K ≃ₐ[F] K)
    (x : globalWeight K) :
    (σ • x).val = equivMapDomain (MulAction.toPerm σ) x.val := by
  ext v
  rw [AlgEquiv.smul_globalWeight_apply, equivMapDomain_apply, MulAction.toPerm_symm_apply]

/-- Transport of integral families preserves degree zero. -/
noncomputable instance degreeZeroDistribMulAction :
    DistribMulAction (K ≃ₐ[F] K) (degree : (Place K →₀ ℤ) →+ ℤ).ker :=
  (degree : (Place K →₀ ℤ) →+ ℤ).ker.restrictDistribMulAction (G := K ≃ₐ[F] K)
    fun σ x hx ↦ by
      rw [AddMonoidHom.mem_ker, comapSMul_def, degree_mapDomain]
      exact hx

/-- An integral coefficient is read at the inverse image of the place. -/
@[simp] theorem _root_.AlgEquiv.smul_degreeZero_apply (σ : K ≃ₐ[F] K)
    (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) (v : Place K) :
    (σ • x).val v = x.val (σ⁻¹ • v) :=
  comapSMul_apply σ x.val v

/-- The entire integral family is transported by the permutation of places. -/
theorem _root_.AlgEquiv.coe_smul_degreeZero (σ : K ≃ₐ[F] K)
    (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    (σ • x).val = equivMapDomain (MulAction.toPerm σ) x.val := by
  ext v
  rw [AlgEquiv.smul_degreeZero_apply, equivMapDomain_apply, MulAction.toPerm_symm_apply]

/-- A global weight is fixed by all automorphisms exactly when its slope is constant on each orbit
of places. -/
theorem mem_fixedPoints_globalWeight (x : globalWeight K) :
    x ∈ FixedPoints.addSubgroup (K ≃ₐ[F] K) (globalWeight K) ↔
      ∀ (σ : K ≃ₐ[F] K) (v : Place K), x.val (σ • v) = x.val v := by
  refine ⟨fun h σ v ↦ ?_, fun h σ ↦ Subtype.ext (Finsupp.ext fun v ↦ ?_)⟩
  · have hv := DFunLike.congr_fun (congrArg Subtype.val (h σ)) (σ • v)
    rw [AlgEquiv.smul_globalWeight_apply] at hv
    exact ((congrArg x.val (inv_smul_smul σ v)).symm.trans hv).symm
  · rw [AlgEquiv.smul_globalWeight_apply]
    exact (h σ (σ⁻¹ • v)).symm.trans (congrArg x.val (smul_inv_smul σ v))

/-- Inclusion of the integral families commutes with transport. -/
@[simp] theorem _root_.AlgEquiv.integralWeight_smul (σ : K ≃ₐ[F] K)
    (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    integralWeight K (σ • x) = σ • integralWeight K x := by
  apply Subtype.ext
  ext v
  simp only [integralWeight_apply, AlgEquiv.smul_degreeZero_apply, AlgEquiv.smul_globalWeight_apply]

/-- The weight of an integral family is fixed by all automorphisms exactly when the family is. -/
theorem integralWeight_mem_fixedPoints_iff {x : (degree : (Place K →₀ ℤ) →+ ℤ).ker} :
    integralWeight K x ∈ FixedPoints.addSubgroup (K ≃ₐ[F] K) (globalWeight K) ↔
      x ∈ FixedPoints.addSubgroup (K ≃ₐ[F] K) (degree : (Place K →₀ ℤ) →+ ℤ).ker := by
  simp only [FixedPoints.mem_addSubgroup, ← AlgEquiv.integralWeight_smul,
    (integralWeight_injective K).eq_iff]

/-- An integral family of degree zero is fixed by all automorphisms exactly when its coefficient
is constant on each orbit of places. -/
theorem mem_fixedPoints_degreeZero (x : (degree : (Place K →₀ ℤ) →+ ℤ).ker) :
    x ∈ FixedPoints.addSubgroup (K ≃ₐ[F] K) (degree : (Place K →₀ ℤ) →+ ℤ).ker ↔
      ∀ (σ : K ≃ₐ[F] K) (v : Place K), x.val (σ • v) = x.val v := by
  rw [← integralWeight_mem_fixedPoints_iff, mem_fixedPoints_globalWeight]
  simp only [integralWeight_apply, Int.cast_inj]

/-- Reduction modulo integers commutes with transport of places. -/
@[simp] theorem _root_.AlgEquiv.weightResidue_smul (σ : K ≃ₐ[F] K)
    (x : globalWeight K) :
    weightResidue K (σ • x) = σ • weightResidue K x := by
  ext v
  simp only [weightResidue_apply, AlgEquiv.smul_globalWeight_apply, comapSMul_apply]

end TauCeti.GlobalNumberFields
