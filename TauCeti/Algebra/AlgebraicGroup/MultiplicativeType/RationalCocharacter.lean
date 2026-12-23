/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.LinearAlgebra.Contraction.FractionRing

/-!
# The Galois action on rational cocharacters

Let `L / k` be an extension with automorphism group `Γ`, and let `T` be a group of multiplicative
type over `k` that splits over `L`, for instance a torus, with coordinate Hopf algebra `H`. Its
characters over `L` form the `Γ`-module `X(T)` of group-like elements of `L ⊗[k] H`, and its
rational cocharacters form the `Γ`-module `X_*(T) ⊗ ℚ`, where `X_*(T) = Hom(X(T), ℤ)` carries the
contragredient action and `ℚ` the trivial one. This file defines that module and describes its
action and its invariants by the pairing with characters.

For the integral cocharacters over an algebraic closure, with the action of the absolute Galois
group, see `TauCeti.MultiplicativeTypeCommHopfAlgCat.cocharacterGaloisRepresentation`.

## Main declarations

* `TauCeti.rationalCocharacterRepresentation k L H`: the action of `Γ` on `X_*(T) ⊗ ℚ`.
* `TauCeti.dualTensorHom_rationalCocharacterRepresentation_apply`: this action is adjoint to the
  action on characters.
* `TauCeti.mem_invariants_rationalCocharacterRepresentation_iff`: a rational cocharacter is
  invariant exactly when pairing with it is a `Γ`-invariant function on `X(T)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

/-- The Galois action on the rational cocharacters `X_*(T) ⊗ ℚ` of a group `T` of multiplicative
type with coordinate Hopf algebra `H`: contragredient to the action on the characters of `T` over
`L`, and trivial on `ℚ`. -/
noncomputable def rationalCocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L)
      (Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) :=
  (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H))).dual.tprod
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ)

/-- The Galois action on rational cocharacters is the tensor product of the contragredient of the
action on characters with the trivial representation on `ℚ`. -/
theorem rationalCocharacterRepresentation_def : rationalCocharacterRepresentation k L H =
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H))).dual.tprod
      (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) :=
  (rfl)

variable {k L H}

/-- **The Galois action is adjoint to the action on characters**: pairing `σ x` with the character
`χ` is pairing `x` with `σ⁻¹ χ`. -/
@[simp]
theorem dualTensorHom_rationalCocharacterRepresentation_apply (σ : L ≃ₐ[k] L)
    (x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ) (χ : GroupLike L (L ⊗[k] H)) :
    dualTensorHom ℤ _ ℚ (rationalCocharacterRepresentation k L H σ x) (.ofMul χ) =
      dualTensorHom ℤ _ ℚ x (.ofMul (σ⁻¹ • χ)) := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (Representation.dualTensorHom_comm
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] H)))
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) σ) x) (.ofMul χ)
  simpa only [rationalCocharacterRepresentation_def, LinearMap.comp_apply,
    Representation.linHom_apply, Representation.trivial_apply, Representation.tprod_apply,
    Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul] using h

/-- A rational cocharacter is Galois invariant exactly when pairing with it is a Galois-invariant
function on characters. -/
theorem mem_invariants_rationalCocharacterRepresentation_iff
    {x : Module.Dual ℤ (Additive (GroupLike L (L ⊗[k] H))) ⊗[ℤ] ℚ} :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)),
        dualTensorHom ℤ _ ℚ x (.ofMul (σ • χ)) = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  rw [Representation.mem_invariants]
  constructor
  · intro h σ χ
    rw [← h σ, dualTensorHom_rationalCocharacterRepresentation_apply, inv_smul_smul, h σ]
  · intro h σ
    refine dualTensorHom_injective_of_isFractionRing _ _ _ (LinearMap.ext fun χ ↦ ?_)
    rw [← ofMul_toMul χ, dualTensorHom_rationalCocharacterRepresentation_apply, h σ⁻¹]

end TauCeti
