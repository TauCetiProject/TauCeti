/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Mul
public import TauCeti.LinearAlgebra.TensorPower.DeterminantPairing
public import TauCeti.RingTheory.DividedPowerAlgebra.Coproduct
import Mathlib.LinearAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Duality between the symmetric tensor coproduct and symmetric multiplication

For the determinant pairing of Kings–Loeffler–Zerbes, *Rankin–Eisenstein classes
for modular forms*, §5.1, the transpose of multiplication on symmetric powers
is the consecutive-block coproduct on invariant tensors. The values of the two
block pairings are multiplied in the symmetric powers of the exterior square.
No factorial enters the identity, so it applies integrally in the construction
of Clebsch–Gordan maps.
-/

public section

open scoped TensorProduct
open TauCeti.TensorPower

namespace TensorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a b : ℕ}

/-- Pairing an invariant tensor with a product amounts to splitting the tensor,
pairing the two blocks separately, and multiplying their determinant values. -/
theorem symmetricDeterminantPairing_mul [Module.Projective R M]
    (x : symmetricTensors R M (a + b)) (u : Sym[R]^a M) (v : Sym[R]^b M) :
    symmetricDeterminantPairing x (SymmetricPower.mul R M a b (u ⊗ₜ v)) =
      SymmetricPower.mul R (⋀[R]^2 M) a b
        (TensorProduct.map (symmetricDeterminantPairing.flip u)
          (symmetricDeterminantPairing.flip v) (symmetricTensorsCoproduct R M a b x)) := by
  obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk R (Fin a) M) u
  obtain ⟨v, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk R (Fin b) M) v
  have hx := congrArg mulEquiv (map_subtype_symmetricTensorsCoproduct a b x)
  rw [LinearEquiv.apply_symm_apply] at hx
  rw [SymmetricPower.mul_mk_tmul_mk, symmetricDeterminantPairing_mk, ← hx]
  induction symmetricTensorsCoproduct R M a b x using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂]
  | tmul y z =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.flip_apply,
      symmetricDeterminantPairing_mk, SymmetricPower.tmulTensorPower_mulEquiv_tmul_mulEquiv,
      SymmetricPower.map_mul]

/-- For a free module of rank two the product of the two determinant pairings is
perfect, with values in the total symmetric power of the determinant line. -/
noncomputable def symmetricDeterminantPairingTensorEquiv
    (h : Nonempty (Module.Basis (Fin 2) R M)) (a b : ℕ) :
    symmetricTensors R M a ⊗[R] symmetricTensors R M b ≃ₗ[R]
      Sym[R]^a M ⊗[R] Sym[R]^b M →ₗ[R] Sym[R]^(a + b) (⋀[R]^2 M) := by
  letI := Module.Free.of_basis h.some
  letI := Module.Finite.of_basis h.some
  let e := LinearEquiv.ofBijective _ (SymmetricPower.mul_bijective_of_equiv
    h.some.exteriorPowerTopEquiv a b)
  exact TensorProduct.congr (symmetricDeterminantPairingEquiv h)
    (symmetricDeterminantPairingEquiv h) ≪≫ₗ
    homTensorHomEquiv R _ _ _ _ ≪≫ₗ e.congrRight

/-- Evaluation on a product of two symmetric powers contracts each invariant block
against the corresponding factor. -/
@[simp]
theorem symmetricDeterminantPairingTensorEquiv_apply
    (h : Nonempty (Module.Basis (Fin 2) R M))
    (t : symmetricTensors R M a ⊗[R] symmetricTensors R M b)
    (u : Sym[R]^a M) (v : Sym[R]^b M) :
    symmetricDeterminantPairingTensorEquiv h a b t (u ⊗ₜ v) =
      SymmetricPower.mul R (⋀[R]^2 M) a b
        (TensorProduct.map (symmetricDeterminantPairing.flip u)
          (symmetricDeterminantPairing.flip v) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul x y =>
    simp [symmetricDeterminantPairingTensorEquiv]

/-- Under the determinant dualities in rank two, the coproduct is precomposition
with multiplication on the symmetric powers. -/
@[simp]
theorem symmetricDeterminantPairingTensorEquiv_symmetricTensorsCoproduct
    (h : Nonempty (Module.Basis (Fin 2) R M))
    (x : symmetricTensors R M (a + b)) :
    letI := Module.Free.of_basis h.some
    symmetricDeterminantPairingTensorEquiv h a b (symmetricTensorsCoproduct R M a b x) =
      symmetricDeterminantPairing x ∘ₗ SymmetricPower.mul R M a b := by
  have := Module.Free.of_basis h.some
  refine TensorProduct.ext' fun u v ↦ ?_
  rw [LinearMap.comp_apply, symmetricDeterminantPairing_mul,
    symmetricDeterminantPairingTensorEquiv_apply]

end TensorPower
