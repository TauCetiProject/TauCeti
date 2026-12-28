/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.Operations
public import TauCeti.Analysis.Normed.Module.TensorProduct.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.Determinant.Operations
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Tensor products of Artin representations

`TauCeti.ArtinRep.tprod` realizes multiplication of characters on the algebraic tensor
product. Use `open scoped TensorProduct.Norms.Projective` for its normed space structure.
This choice works for arbitrary finite-dimensional normed spaces over the complex numbers.

The Artin field lies in the compositum of the two Artin fields. At any common normal
level, descent commutes with the tensor product, so the diagonal action can be computed
before or after passing to that level.

The construction uses `TauCeti.ContinuousRep.tprod`. For the character formula see
J.-P. Serre, *Linear Representations of Finite Groups*, §§1.5 and 2.1.
-/

public section

noncomputable section

open scoped TensorProduct TensorProduct.Norms.Projective

namespace TauCeti.ArtinRep

attribute [local instance] isModuleTopologyOfFiniteDimensional

variable {F V W : Type*} [Field F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : ArtinRep F V) (τ : ArtinRep F W)

/-- The tensor product of Artin representations, with the diagonal Galois action. -/
def tprod : ArtinRep F (V ⊗[ℂ] W) :=
  ofContinuousRep (ρ.toContinuousRep.tprod τ.toContinuousRep)

/-- The jointly continuous action is the tensor product action. -/
@[simp]
theorem toContinuousRep_tprod :
    (ρ.tprod τ).toContinuousRep = ρ.toContinuousRep.tprod τ.toContinuousRep :=
  toContinuousRep_ofContinuousRep _

/-- Forgetting continuity gives Mathlib's algebraic tensor product representation. -/
@[simp]
theorem toRepresentation_tprod :
    (ρ.tprod τ).toRepresentation = ρ.toRepresentation.tprod τ.toRepresentation := by
  simp [tprod]

/-- The action on a pure tensor acts separately on its factors. -/
@[simp]
theorem tprod_apply_tmul (g : Field.absoluteGaloisGroup F) (v : V) (w : W) :
    ρ.tprod τ g (v ⊗ₜ[ℂ] w) = ρ g v ⊗ₜ[ℂ] τ g w := by
  simp [tprod]

/-- The character of a tensor product is the pointwise product of characters. -/
@[simp]
theorem character_tprod : (ρ.tprod τ).character = ρ.character * τ.character := by
  ext g
  simp only [ContRepresentation.coe_character, mul_apply]
  exact congrFun ((congrArg Representation.character (toRepresentation_tprod ρ τ)).trans
    (Representation.char_tensor _ _)) g

/-- Each determinant occurs with exponent the dimension of the other factor. -/
@[simp]
theorem det_tprod :
    (ρ.tprod τ).det = ρ.det ^ Module.finrank ℂ W * τ.det ^ Module.finrank ℂ V := by
  ext g
  rw [det_apply, toContinuousRep_tprod,
    ContinuousRep.det_tprod (m := Module.finrank ℂ V) (n := Module.finrank ℂ W)
      (fun p ↦ congrFun Module.rankAtStalk_eq_finrank_of_free p)
      (fun p ↦ congrFun Module.rankAtStalk_eq_finrank_of_free p)]
  simp only [mul_apply, pow_apply, det_apply]

/-- The Artin field of a tensor product lies in the compositum of the Artin fields.
Equality can fail because reciprocal scalars cancel. -/
theorem artinField_tprod_le :
    (ρ.tprod τ).artinField ≤ ρ.artinField ⊔ τ.artinField := by
  have h := Representation.ker_inf_ker_le_ker_tprod ρ.toRepresentation τ.toRepresentation
  rw [← toRepresentation_tprod, ker_toRepresentation, ker_toRepresentation,
    ker_toRepresentation] at h
  exact artinField_le_iff.mpr ((le_inf (artinField_le_iff.mp le_sup_left)
    (artinField_le_iff.mp le_sup_right)).trans h)

variable {L : IntermediateField F (AlgebraicClosure F)} [Normal F L]

/-- Descent to any common normal level commutes with tensor products. -/
theorem toFinite_tprod (hρ : ρ.artinField ≤ L) (hτ : τ.artinField ≤ L) :
    (ρ.tprod τ).toFinite L ((ρ.artinField_tprod_le τ).trans (sup_le hρ hτ)) =
      (ρ.toFinite L hρ).tprod (τ.toFinite L hτ) := by
  refine MonoidHom.ext fun x ↦ ?_
  -- State surjectivity on the absolute Galois group so the descent equations match.
  have hs : Function.Surjective fun g : Field.absoluteGaloisGroup F ↦
      AlgEquiv.restrictNormalHom L g :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := L) (AlgebraicClosure F)
  obtain ⟨g, rfl⟩ := hs x
  simp

/-- Inflation from a finite normal level commutes with tensor products. -/
@[simp]
theorem ofFinite_tprod (L : IntermediateField F (AlgebraicClosure F)) [Normal F L]
    [FiniteDimensional F L] (σ : Representation ℂ Gal(L/F) V) (σ' : Representation ℂ Gal(L/F) W) :
    ofFinite L (σ.tprod σ') = (ofFinite L σ).tprod (ofFinite L σ') := by
  apply toRepresentation_injective
  refine MonoidHom.ext fun g ↦ TensorProduct.ext' fun v w ↦ ?_
  simp only [toRepresentation_apply, ofFinite_apply, Representation.tprod_apply,
    TensorProduct.map_tmul, tprod_apply_tmul]

end TauCeti.ArtinRep
