/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension

/-! # Continuous quadratic characters of the absolute Galois group

For a quadratic field extension `L/K`, an embedding `ι` into the separable closure gives
separability. Restriction along `ι` followed by the quadratic sign gives
`AlgHom.quadraticGaloisCharacter`. It is continuous (`AlgHom.continuous_quadraticGaloisCharacter`)
and bundled as `AlgHom.quadraticGaloisCharacterContinuous`. Its kernel fixes `ι(L)` pointwise
(`AlgHom.ker_quadraticGaloisCharacter`).
-/

public noncomputable section

/-- A separable quadratic extension has an isomorphic copy inside the separable closure. -/
theorem Algebra.IsQuadraticExtension.exists_intermediateField_algEquiv
    (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] :
    ∃ E : IntermediateField K (SeparableClosure K), Algebra.IsQuadraticExtension K E ∧
      Nonempty (L ≃ₐ[K] E) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  exact ⟨ι.fieldRange, ⟨ι.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
    (Algebra.IsQuadraticExtension.finrank_eq_two K L)⟩, ⟨ι.equivFieldRange⟩⟩

namespace AlgHom
open TauCeti Algebra.IsQuadraticExtension
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- The absolute Galois character of a separable quadratic extension. -/
def quadraticGaloisCharacter : AbsoluteGaloisGroup K →* ℤˣ :=
  (quadraticCharacter K L).comp ι.restrictNormalHom

theorem quadraticGaloisCharacter_apply (σ : AbsoluteGaloisGroup K) :
    quadraticGaloisCharacter ι σ = quadraticCharacter K L (ι.restrictNormalHom σ) := by
  rw [quadraticGaloisCharacter, MonoidHom.comp_apply]

/-- The kernel is the absolute Galois subgroup of the quadratic field. -/
@[simp] theorem ker_quadraticGaloisCharacter :
    (quadraticGaloisCharacter ι).ker = ι.fieldRange.fixingSubgroup := by
  rw [quadraticGaloisCharacter, MonoidHom.ker_comp_of_injective _ _
    (quadraticCharacter_injective K L), ι.ker_restrictNormalHom]

/-- The sign is positive precisely on automorphisms fixing the embedded field. -/
@[simp] theorem quadraticGaloisCharacter_eq_one_iff {σ : AbsoluteGaloisGroup K} :
    ι.quadraticGaloisCharacter σ = 1 ↔ σ ∈ ι.fieldRange.fixingSubgroup := by
  rw [← MonoidHom.mem_ker, ker_quadraticGaloisCharacter]

/-- The sign is negative precisely when some element of the embedded field moves. -/
@[simp] theorem quadraticGaloisCharacter_eq_neg_one_iff {σ : AbsoluteGaloisGroup K} :
    ι.quadraticGaloisCharacter σ = -1 ↔ σ ∉ ι.fieldRange.fixingSubgroup := by
  rw [← Int.units_ne_iff_eq_neg, Ne, quadraticGaloisCharacter_eq_one_iff]

/-- The absolute Galois character is continuous into the discrete group of integer signs. -/
theorem continuous_quadraticGaloisCharacter : Continuous (quadraticGaloisCharacter ι) :=
  MonoidHom.continuous_of_isOpen_ker _ (by
    rw [ker_quadraticGaloisCharacter]
    exact isOpen_fixingSubgroup_fieldRange K L ι)
/-- The quadratic sign on the absolute Galois group as a continuous homomorphism. -/
def quadraticGaloisCharacterContinuous : AbsoluteGaloisGroup K →ₜ* ℤˣ :=
  ⟨ι.quadraticGaloisCharacter, ι.continuous_quadraticGaloisCharacter⟩
@[simp] theorem coe_quadraticGaloisCharacterContinuous :
    (ι.quadraticGaloisCharacterContinuous : AbsoluteGaloisGroup K →* ℤˣ) =
      ι.quadraticGaloisCharacter := (rfl)
@[simp] theorem quadraticGaloisCharacterContinuous_apply (σ : AbsoluteGaloisGroup K) :
    ι.quadraticGaloisCharacterContinuous σ = ι.quadraticGaloisCharacter σ := (rfl)
end AlgHom
