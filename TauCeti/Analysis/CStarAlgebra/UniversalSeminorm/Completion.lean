/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Completion in the universal C*-seminorm

A complex star algebra with bounded representation seminorms has a universal C*-completion.
The canonical map has dense range, and restriction along it is a bijection between unital
star homomorphisms from the completion and from the original algebra into a unital C*-algebra.
-/

public noncomputable section

open UniformSpace

namespace TauCeti.CStarAlgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (hA : BddAbove (representationSeminorms A))

/-- A copy of the star algebra carrying the universal seminorm. -/
@[expose] def WithUniversalSeminorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (_ : BddAbove (representationSeminorms A)) : Type _ := A

instance : Ring (WithUniversalSeminorm hA) := inferInstanceAs (Ring A)
instance : Algebra ℂ (WithUniversalSeminorm hA) := inferInstanceAs (Algebra ℂ A)
instance : StarRing (WithUniversalSeminorm hA) := inferInstanceAs (StarRing A)
instance : StarModule ℂ (WithUniversalSeminorm hA) := inferInstanceAs (StarModule ℂ A)

instance : SeminormedAddCommGroup (WithUniversalSeminorm hA) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup (WithUniversalSeminorm hA) _
    (universalSeminorm A).toAddGroupSeminorm

instance : SeminormedRing (WithUniversalSeminorm hA) where
  __ : Ring (WithUniversalSeminorm hA) := inferInstance
  __ : SeminormedAddCommGroup (WithUniversalSeminorm hA) := inferInstance
  norm_mul_le x y := universalSeminorm_mul_le (A := A) hA x y

instance : NormedAlgebra ℂ (WithUniversalSeminorm hA) where
  __ : Algebra ℂ (WithUniversalSeminorm hA) := inferInstance
  norm_smul_le c x := (map_smul_eq_mul (universalSeminorm A) c x).le

instance : StarAddMonoid (WithUniversalSeminorm hA) := inferInstanceAs (StarAddMonoid A)

instance : NormedStarGroup (WithUniversalSeminorm hA) where
  norm_star_le x := (universalSeminorm_star (A := A) hA x).le

namespace WithUniversalSeminorm

omit [StarModule ℂ A] in
/-- The underlying star algebra is unchanged when equipped with the universal seminorm. -/
def equiv : A ≃⋆ₐ[ℂ] WithUniversalSeminorm hA :=
  StarAlgEquiv.refl ℂ A

omit [StarModule ℂ A] in
/-- The norm of a core element in the type copy is its universal seminorm. -/
@[simp]
theorem norm_equiv (a : A) : ‖equiv hA a‖ = universalSeminorm A a := (rfl)

omit [StarModule ℂ A] in
/-- The norm on this copy is the universal seminorm of the underlying element. -/
theorem norm_def (a : WithUniversalSeminorm hA) :
    ‖a‖ = universalSeminorm A ((equiv hA).symm a) := (rfl)

end WithUniversalSeminorm

/-- Separated completion for the supremum of the Hilbert-space representation seminorms. -/
def UniversalCompletion : Type _ :=
  Completion (WithUniversalSeminorm hA)

namespace UniversalCompletion

instance : CStarAlgebra (UniversalCompletion hA) :=
  letI : CStarAlgebra (Completion (WithUniversalSeminorm hA)) :=
    { toCStarRing := Completion.cstarRing fun x =>
        (universalSeminorm_star_mul_self (A := A) hA x).ge
      norm_smul_le := norm_smul_le }
  inferInstanceAs (CStarAlgebra (Completion (WithUniversalSeminorm hA)))

local notation "e" => WithUniversalSeminorm.equiv hA

/-- The canonical unital star homomorphism into the universal completion. -/
def of : A →⋆ₐ[ℂ] UniversalCompletion hA where
  toFun a := Completion.coe' (e a)
  map_one' := by
    rw [map_one, Completion.coe_one]
    rfl
  map_zero' := by
    rw [map_zero, Completion.coe_zero]
    rfl
  map_add' a b := by
    rw [map_add, Completion.coe_add]
    rfl
  map_mul' a b := by
    rw [map_mul, Completion.coe_mul']
    rfl
  map_star' a := by
    rw [map_star, Completion.coe_star]
    rfl
  commutes' c := by
    rw [AlgHomClass.commutes]
    exact (Completion.algebraMap_def (WithUniversalSeminorm hA) ℂ c).symm

/-- The canonical homomorphism realizes the universal seminorm. -/
@[simp]
theorem norm_of (a : A) : ‖of hA a‖ = universalSeminorm A a :=
  (Completion.norm_coe (e a)).trans (WithUniversalSeminorm.norm_equiv hA a)

/-- The original star algebra has dense image in the universal completion. -/
theorem denseRange_of : DenseRange (of hA) :=
  Completion.denseRange_coe.comp (e).surjective.denseRange (Completion.continuous_coe _)

variable {B : Type*} [CStarAlgebra B]

open scoped _root_.CStarAlgebra in
/-- Star homomorphisms on the universal completion are determined on the dense core. -/
@[ext]
theorem hom_ext {φ ψ : UniversalCompletion hA →⋆ₐ[ℂ] B}
    (heq : ∀ a, φ (of hA a) = ψ (of hA a)) : φ = ψ :=
  StarAlgHom.ext (fun a =>
    (denseRange_of hA).induction_on a (isClosed_eq (map_continuous φ) (map_continuous ψ)) heq)

/-- Extend a star homomorphism from the core to the universal completion. -/
def extend (φ : A →⋆ₐ[ℂ] B) : UniversalCompletion hA →⋆ₐ[ℂ] B :=
  (φ.comp (e).symm.toStarAlgHom).fromCompletion <|
    AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
      rw [one_mul, WithUniversalSeminorm.norm_def]
      exact norm_apply_le_universalSeminorm hA φ ((e).symm x)

/-- The extension agrees with the original homomorphism on the dense core. -/
@[simp]
theorem extend_of (φ : A →⋆ₐ[ℂ] B) (a : A) : extend hA φ (of hA a) = φ a :=
  (StarAlgHom.fromCompletion_apply_coe _ _ (e a)).trans (by simp)

/-- Restriction along the canonical map is a bijection, with inverse given by extension. -/
def homEquiv : (UniversalCompletion hA →⋆ₐ[ℂ] B) ≃ (A →⋆ₐ[ℂ] B) where
  toFun φ := φ.comp (of hA)
  invFun := extend hA
  left_inv φ := hom_ext hA (fun a => extend_of hA (φ.comp (of hA)) a)
  right_inv φ := StarAlgHom.ext (extend_of hA φ)

/-- Restriction is composition with the core inclusion. -/
@[simp]
theorem homEquiv_apply (φ : UniversalCompletion hA →⋆ₐ[ℂ] B) :
    homEquiv hA φ = φ.comp (of hA) := (rfl)

/-- The inverse to restriction is the continuous extension. -/
@[simp]
theorem homEquiv_symm_apply (φ : A →⋆ₐ[ℂ] B) :
    (homEquiv hA).symm φ = extend hA φ := (rfl)

end UniversalCompletion
end TauCeti.CStarAlgebra
