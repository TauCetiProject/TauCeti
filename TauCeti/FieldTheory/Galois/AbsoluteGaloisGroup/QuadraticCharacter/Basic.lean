/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.FiniteExtension
public import TauCeti.FieldTheory.Galois.Basic
import TauCeti.Algebra.Ring.Int.Units.MonoidHom

/-!
# The absolute Galois character of a quadratic field extension

An embedding of a quadratic extension `L/K` into a separable closure of `K` gives a restriction
map from the absolute Galois group of `K` to `Gal(L/K)`. The continuous pullback of
`Algebra.IsQuadraticExtension.quadraticCharacter` cuts out the embedded copy of `L`.
The sign takes values in `ℤˣ`, so this also works for separable extensions in characteristic two.
-/

public noncomputable section

namespace AlgHom

open TauCeti Algebra.IsQuadraticExtension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (ι : L →ₐ[K] SeparableClosure K)

/-- The continuous Galois character of the quadratic field embedded by `ι`. -/
def quadraticGaloisCharacter : AbsoluteGaloisGroup K →ₜ* ℤˣ :=
  ⟨(quadraticCharacter K L).comp ι.restrictNormalHom,
    (continuous_of_discreteTopology (f := quadraticCharacter K L)).comp <|
      ι.restrictNormalHom.continuous_of_isOpen_ker <| by
        rw [ι.ker_restrictNormalHom]
        exact isOpen_fixingSubgroup_fieldRange K L ι⟩

/-- The sign of an automorphism is the quadratic character of its restriction to `L`. -/
@[simp]
theorem quadraticGaloisCharacter_apply (σ : AbsoluteGaloisGroup K) :
    ι.quadraticGaloisCharacter σ = quadraticCharacter K L (ι.restrictNormalHom σ) := by
  rw [quadraticGaloisCharacter, ContinuousMonoidHom.coe_mk, MonoidHom.comp_apply]

/-- The character factors through restriction by a unique isomorphism from `Gal(L/K)` to
the two signs. -/
theorem existsUnique_quadraticGaloisCharacter_eq_comp :
    ∃! ε : Gal(L/K) ≃* ℤˣ, ι.quadraticGaloisCharacter.toMonoidHom =
      ε.toMonoidHom.comp ι.restrictNormalHom := by
  have := Algebra.IsSeparable.of_algHom K (SeparableClosure K) ι
  refine ⟨quadraticCharacterEquiv K L, ?_, fun ε _ ↦ Subsingleton.elim _ _⟩
  ext σ : 1
  simp

/-- The kernel is the open subgroup fixing the embedded quadratic field pointwise. -/
theorem ker_quadraticGaloisCharacter :
    ι.quadraticGaloisCharacter.ker = (galoisSubgroup K L ι).toSubgroup := by
  obtain ⟨ε, hε, -⟩ := ι.existsUnique_quadraticGaloisCharacter_eq_comp
  rw [hε, MulEquiv.toMonoidHom_eq_coe, MonoidHom.ker_mulEquiv_comp, ι.ker_restrictNormalHom,
    galoisSubgroup_toSubgroup]

/-- The character is positive exactly when the automorphism fixes the image of `ι` pointwise. -/
@[simp↓]
theorem quadraticGaloisCharacter_eq_one_iff (σ : AbsoluteGaloisGroup K) :
    ι.quadraticGaloisCharacter σ = 1 ↔ ∀ x, σ (ι x) = ι x := by
  rw [← MonoidHom.coe_ofClass ι.quadraticGaloisCharacter, ← ContinuousMonoidHom.coe_toMonoidHom,
    ← MonoidHom.mem_ker, ι.ker_quadraticGaloisCharacter,
    OpenSubgroup.mem_toSubgroup, mem_galoisSubgroup_iff]

/-- The character is negative exactly when the automorphism moves an element of the image. -/
@[simp↓]
theorem quadraticGaloisCharacter_eq_neg_one_iff (σ : AbsoluteGaloisGroup K) :
    ι.quadraticGaloisCharacter σ = -1 ↔ ∃ x, σ (ι x) ≠ ι x := by
  rw [← Int.units_ne_iff_eq_neg, ne_eq, ι.quadraticGaloisCharacter_eq_one_iff, not_forall]

end AlgHom
