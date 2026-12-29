/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.UniversalSeminorm.Basic
public import TauCeti.Analysis.CStarAlgebra.Completion
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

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

/-- A copy of the star algebra carrying the universal seminorm. Use
`TauCeti.CStarAlgebra.WithUniversalSeminorm.equiv` to pass to and from the star algebra. -/
def WithUniversalSeminorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (_ : BddAbove (representationSeminorms A)) : Type _ := A

instance : Ring (WithUniversalSeminorm hA) := inferInstanceAs (Ring A)
instance : Algebra ℂ (WithUniversalSeminorm hA) := inferInstanceAs (Algebra ℂ A)
instance : StarRing (WithUniversalSeminorm hA) := inferInstanceAs (StarRing A)
instance : StarModule ℂ (WithUniversalSeminorm hA) := inferInstanceAs (StarModule ℂ A)

namespace WithUniversalSeminorm

omit [StarModule ℂ A] in
/-- The underlying star algebra is unchanged when equipped with the universal seminorm. -/
def equiv : A ≃⋆ₐ[ℂ] WithUniversalSeminorm hA :=
  StarAlgEquiv.refl ℂ A

end WithUniversalSeminorm

instance : SeminormedAddCommGroup (WithUniversalSeminorm hA) :=
  ((universalSeminorm A).comp
    (WithUniversalSeminorm.equiv hA).symm.toAlgEquiv.toLinearMap).toSeminormedAddCommGroup

namespace WithUniversalSeminorm

omit [StarModule ℂ A] in
/-- The norm on this copy is the universal seminorm of the underlying element. -/
theorem norm_def (a : WithUniversalSeminorm hA) :
    ‖a‖ = universalSeminorm A ((equiv hA).symm a) := (rfl)

omit [StarModule ℂ A] in
/-- The norm of a core element in the type copy is its universal seminorm. -/
@[simp]
theorem norm_equiv (a : A) : ‖equiv hA a‖ = universalSeminorm A a := by
  rw [norm_def, StarAlgEquiv.symm_apply_apply]

end WithUniversalSeminorm

open WithUniversalSeminorm (norm_def)

instance : SeminormedRing (WithUniversalSeminorm hA) where
  __ : Ring (WithUniversalSeminorm hA) := inferInstance
  __ : SeminormedAddCommGroup (WithUniversalSeminorm hA) := inferInstance
  norm_mul_le x y := by
    simpa only [norm_def, map_mul] using universalSeminorm_mul_le hA _ _

instance : NormedAlgebra ℂ (WithUniversalSeminorm hA) where
  __ : Algebra ℂ (WithUniversalSeminorm hA) := inferInstance
  norm_smul_le c x := by
    simpa only [norm_def, map_smul] using (map_smul_eq_mul (universalSeminorm A) c _).le

instance : NormedStarGroup (WithUniversalSeminorm hA) where
  norm_star_le x := by
    simpa only [norm_def, map_star] using (universalSeminorm_star hA _).le

/-- Separated completion for the supremum of the Hilbert-space representation seminorms. -/
def UniversalCompletion : Type _ :=
  Completion (WithUniversalSeminorm hA)

namespace UniversalCompletion

instance : CStarAlgebra (UniversalCompletion hA) :=
  letI : CStarAlgebra (Completion (WithUniversalSeminorm hA)) :=
    { toCStarRing := Completion.cstarRing fun x => by
        simpa only [WithUniversalSeminorm.norm_def, map_mul, map_star] using
          (universalSeminorm_star_mul_self hA _).ge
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

/-- The canonical map is the completion coercion of the type copy: `of` and `UniversalCompletion`
are defined through `Completion`, and this lemma is where the two are identified. -/
private theorem coe_equiv_eq_of (a : A) :
    ((e a : Completion (WithUniversalSeminorm hA)) : UniversalCompletion hA) = of hA a := (rfl)

/-- The canonical homomorphism realizes the universal seminorm. -/
@[simp]
theorem norm_of (a : A) : ‖of hA a‖ = universalSeminorm A a := by
  rw [← coe_equiv_eq_of, ← WithUniversalSeminorm.norm_equiv hA]
  exact Completion.norm_coe (e a)

/-- The original star algebra has dense image in the universal completion. -/
theorem denseRange_of : DenseRange (of hA) := by
  rw [← funext (coe_equiv_eq_of hA)]
  exact Completion.denseRange_coe.comp (e).surjective.denseRange (Completion.continuous_coe _)

/-- A set containing the image of algebra generators of the core generates the universal
completion as a closed star subalgebra. -/
theorem topologicalClosure_adjoin_eq_top {s : Set A} {t : Set (UniversalCompletion hA)}
    (hs : Algebra.adjoin ℂ s = ⊤) (ht : of hA '' s ⊆ t) :
    (StarAlgebra.adjoin ℂ t).topologicalClosure = ⊤ := by
  have hle : (of hA).toAlgHom.range ≤ (StarAlgebra.adjoin ℂ t).toSubalgebra := by
    rw [← Algebra.adjoin_image_eq_range (of hA).toAlgHom hs]
    exact Algebra.adjoin_le fun _ hx ↦ StarAlgebra.subset_adjoin ℂ t (ht hx)
  apply StarSubalgebra.dense_iff_topologicalClosure_eq_top.mp
  exact (denseRange_of hA).mono fun _ hx ↦ hle hx

variable {B : Type*} [CStarAlgebra B]

open scoped _root_.CStarAlgebra in
/-- Star homomorphisms on the universal completion are determined on the dense core. -/
@[ext]
theorem hom_ext {φ ψ : UniversalCompletion hA →⋆ₐ[ℂ] B}
    (heq : ∀ a, φ (of hA a) = ψ (of hA a)) : φ = ψ :=
  StarAlgHom.ext (fun a =>
    (denseRange_of hA).induction_on a (isClosed_eq (map_continuous φ) (map_continuous ψ)) heq)

/-- Extend a star homomorphism from the core to the universal completion. By definition this is
`StarAlgHom.fromCompletion` for the corresponding homomorphism on the type copy. -/
def extend (φ : A →⋆ₐ[ℂ] B) : UniversalCompletion hA →⋆ₐ[ℂ] B :=
  (φ.comp (e).symm.toStarAlgHom).fromCompletion <|
    AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
      rw [one_mul, WithUniversalSeminorm.norm_def]
      exact norm_apply_le_universalSeminorm hA φ ((e).symm x)

/-- The extension agrees with the original homomorphism on the dense core. -/
@[simp]
theorem extend_of (φ : A →⋆ₐ[ℂ] B) (a : A) : extend hA φ (of hA a) = φ a := by
  rw [← coe_equiv_eq_of]
  -- `extend` is `fromCompletion`, which is evaluated on the completion coercion.
  exact (StarAlgHom.fromCompletion_apply_coe _ _ (e a)).trans (by simp)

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
