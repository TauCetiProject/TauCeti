/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ContravariantDual
public import TauCeti.Algebra.HopfAlgebra.InverseAntipode

/-!
# Inverse-antipode duals of comodules

For a finite projective right comodule over a Hopf algebra with bijective antipode `S`,
`Comodule.leftDual` puts the coaction with coefficients `S⁻¹(c(φ, m))` on the linear dual.
This is the contravariant dual for the coalgebra map `S⁻²`. Its ordinary dual thus has the
original coefficients, making evaluation into the bidual colinear. This gives the isomorphism
needed to transport the right dual pairing to a left dual pairing.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §5.3 (with left and right duals
named as in Mathlib, opposite to the book).
-/

public noncomputable section

namespace TauCeti.Comodule

open TauCeti.HopfAlgebra

variable {R H M : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid M] [Module R M] [Comodule R H M] [Module.Finite R M] [Module.Projective R M]
  (hS : Function.Bijective (HopfAlgebra.antipode R : H →ₗ[R] H))

variable (M) in
/-- The left dual coaction on the linear dual. This is not a global instance: the right dual
lives on the same module and generally has a different coaction. -/
@[instance_reducible]
def leftDual : Comodule R H (Module.Dual R M) :=
  contravariantDual M (inverseAntipodeSqCoalgHom hS)

/-- Contraction of the left dual coaction against a vector applies the inverse antipode to
the corresponding coefficient. -/
-- Contract before simplifying the underlying corestriction of the right dual.
@[simp↓ high]
theorem dualTensorHom_leftDual_coact_apply (φ : Module.Dual R M) (m : M) :
    dualTensorHom R M H ((leftDual M hS).coact φ) m =
      inverseAntipode hS (matrixCoefficient (C := H) φ m) := by
  simp [dualTensorHom_contravariantDual_coact_apply]

/-- The coefficients of the left dual are the transposed inverse-antipode coefficients. -/
theorem matrixCoefficient_leftDual_eval (φ : Module.Dual R M) (m : M) :
    (letI := leftDual M hS
     matrixCoefficient (C := H) (Module.Dual.eval R M m) φ) =
      inverseAntipode hS (matrixCoefficient (C := H) φ m) := by
  simp [matrixCoefficient_contravariantDual_eval]

/-- The coefficient space of the left dual is the image of the original coefficient space
under the inverse antipode. -/
@[simp]
theorem matrixCoefficientSubmodule_leftDual :
    (letI := leftDual M hS
     matrixCoefficientSubmodule (R := R) (C := H) (M := Module.Dual R M)) =
      (matrixCoefficientSubmodule (R := R) (C := H) (M := M)).map (inverseAntipode hS) := by
  let _ := leftDual M hS
  rw [matrixCoefficientSubmodule_def, matrixCoefficientSubmodule_def, Submodule.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, mem_matrixCoefficientSet_iff]
  constructor
  · rintro ⟨ψ, φ, rfl⟩
    obtain ⟨m, rfl⟩ := (Module.bijective_dual_eval R M).surjective ψ
    exact ⟨_, ⟨φ, m, rfl⟩, (matrixCoefficient_leftDual_eval hS φ m).symm⟩
  · rintro ⟨_, ⟨φ, m, rfl⟩, rfl⟩
    exact ⟨_, φ, matrixCoefficient_leftDual_eval hS φ m⟩

/-- For an involutive antipode, the two dual coactions coincide. -/
theorem leftDual_eq_dual_of_involutive
    (h : Function.Involutive (HopfAlgebra.antipode R : H →ₗ[R] H)) :
    leftDual M h.bijective = dual R H M := by
  have he : inverseAntipodeSqCoalgHom h.bijective = CoalgHom.id R H := by
    ext x
    simp [inverseAntipode_eq_antipode_of_involutive h, h x]
  rw [leftDual, he, contravariantDual_id]

/-- Evaluation into the right dual of the left dual intertwines the coactions. -/
theorem map_coact_leftDual_eval :
    letI := leftDual M hS
    TensorProduct.map (Module.Dual.eval R M) LinearMap.id ∘ₗ coact (C := H) =
      (dual R H (Module.Dual R M)).coact ∘ₗ Module.Dual.eval R M := by
  let _ := leftDual M hS
  ext m
  -- As in `contravariantDualEval`, test bidual tensors against all functionals. Here the
  -- successive twists cancel because they are inverse, not because either is involutive.
  apply (dualTensorHom_bijective (R := R) (M := Module.Dual R M) (N := H)).1
  ext φ
  simp only [LinearMap.comp_apply, dual_coact, dualTensorHom_dualCoact_apply,
    matrixCoefficient_leftDual_eval, antipode_inverseAntipode]
  rw [matrixCoefficient_def]
  generalize coact (R := R) (C := H) m = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul n a => simp

end TauCeti.Comodule
