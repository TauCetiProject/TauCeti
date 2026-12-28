/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TensorProduct.Square
public import TauCeti.NumberTheory.ArtinRepresentation.TensorProduct
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.ExteriorPower
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Square

/-!
# Symmetric and exterior squares of Artin representations

For a complex Artin representation with character `χ`, the two quotient maps from its
tensor square give an equivariant decomposition into representations with characters
`(χ(g)² + χ(g²))/2` and `(χ(g)² - χ(g²))/2`. Their difference is the character
value at the square, as used in the Frobenius–Schur indicator.

The actions are the second powers of `TauCeti.ContinuousRep`, on the usual symmetric
and exterior powers with the norms from `open scoped TensorProduct.Norms.Projective`.
Both commute with inflation, so a single finite Galois presentation computes the two
characters. The splitting and trace identities use
`Representation.tensorSquareEquivSymmetricExterior`, `Representation.char_symmetricSquare`
and `Representation.char_exteriorSquare`.

See J.-P. Serre, *Linear Representations of Finite Groups*, §§2.1 and 13.2.
-/

public section

noncomputable section

open scoped TensorProduct TensorProduct.Norms.Projective

namespace TauCeti.ArtinRep

attribute [local instance] isModuleTopologyOfFiniteDimensional

variable {F V : Type*} [Field F] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] (ρ : ArtinRep F V)

/-! ### The symmetric square -/

/-- The symmetric square of an Artin representation. -/
def symmetricSquare : ArtinRep F (Sym[ℂ]^2V) :=
  ofContinuousRep (ρ.toContinuousRep.symmetricPower 2)

/-- The jointly continuous action on the symmetric square. -/
@[simp]
theorem toContinuousRep_symmetricSquare :
    ρ.symmetricSquare.toContinuousRep = ρ.toContinuousRep.symmetricPower 2 :=
  toContinuousRep_ofContinuousRep _

/-- The underlying representation on the symmetric square. -/
@[simp]
theorem toRepresentation_symmetricSquare :
    ρ.symmetricSquare.toRepresentation = ρ.toRepresentation.symmetricPower 2 := by
  simp [symmetricSquare]

/-- The action of `g` on the symmetric square is induced by its action on `V`. -/
@[simp]
theorem symmetricSquare_apply (g : Field.absoluteGaloisGroup F) (x : Sym[ℂ]^2V) :
    ρ.symmetricSquare g x = SymmetricPower.map (ι := Fin 2) (ρ.toRepresentation g) x := by
  rw [← toRepresentation_apply, toRepresentation_symmetricSquare,
    Representation.symmetricPower_apply]

/-- The character of the symmetric square at `g`. -/
theorem character_symmetricSquare_apply (g : Field.absoluteGaloisGroup F) :
    ρ.symmetricSquare.character g = (ρ.character g ^ 2 + ρ.character (g ^ 2)) / 2 := by
  simp only [ContRepresentation.coe_character, pow_two g]
  exact (congrArg (fun σ ↦ Representation.character σ g) ρ.toRepresentation_symmetricSquare).trans
    (Representation.char_symmetricSquare ρ.toRepresentation g two_ne_zero)

/-- Inflation from a finite normal level commutes with the symmetric square. -/
@[simp]
theorem ofFinite_symmetricPower_two (L : IntermediateField F (AlgebraicClosure F)) [Normal F L]
    [FiniteDimensional F L] (σ : Representation ℂ Gal(L/F) V) :
    ofFinite L (σ.symmetricPower 2) = (ofFinite L σ).symmetricSquare := by
  apply toRepresentation_injective
  rw [toRepresentation_ofFinite, toRepresentation_symmetricSquare, toRepresentation_ofFinite]
  exact (σ.symmetricPower_comp (AlgEquiv.restrictNormalHom L) 2).symm

/-- The symmetric square factors through the original Artin field. -/
theorem artinField_symmetricSquare_le : ρ.symmetricSquare.artinField ≤ ρ.artinField := by
  apply exists_ofFinite_eq_iff.mp
  exact ⟨(ρ.toFinite ρ.artinField le_rfl).symmetricPower 2, by simp⟩

/-- Descent to a normal level commutes with the symmetric square. -/
theorem toFinite_symmetricSquare {L : IntermediateField F (AlgebraicClosure F)} [Normal F L]
    (h : ρ.artinField ≤ L) :
    ρ.symmetricSquare.toFinite L (ρ.artinField_symmetricSquare_le.trans h) =
      (ρ.toFinite L h).symmetricPower 2 := by
  have hs : Function.Surjective fun g : Field.absoluteGaloisGroup F ↦
      AlgEquiv.restrictNormalHom L g :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := L) (AlgebraicClosure F)
  exact MonoidHom.ext <| hs.forall.mpr fun g ↦ by simp

/-! ### The exterior square -/

/-- The exterior square of an Artin representation. -/
def exteriorSquare : ArtinRep F (⋀[ℂ]^2 V) :=
  ofContinuousRep (ρ.toContinuousRep.exteriorPower 2)

/-- The jointly continuous action on the exterior square. -/
@[simp]
theorem toContinuousRep_exteriorSquare :
    ρ.exteriorSquare.toContinuousRep = ρ.toContinuousRep.exteriorPower 2 :=
  toContinuousRep_ofContinuousRep _

/-- The underlying representation on the exterior square. -/
@[simp]
theorem toRepresentation_exteriorSquare :
    ρ.exteriorSquare.toRepresentation = ρ.toRepresentation.exteriorPower 2 := by
  simp [exteriorSquare]

/-- The action of `g` on the exterior square is induced by its action on `V`. -/
@[simp]
theorem exteriorSquare_apply (g : Field.absoluteGaloisGroup F) (x : ⋀[ℂ]^2 V) :
    ρ.exteriorSquare g x = exteriorPower.map 2 (ρ.toRepresentation g) x := by
  rw [← toRepresentation_apply, toRepresentation_exteriorSquare,
    Representation.exteriorPower_apply]

/-- The character of the exterior square at `g`. -/
theorem character_exteriorSquare_apply (g : Field.absoluteGaloisGroup F) :
    ρ.exteriorSquare.character g = (ρ.character g ^ 2 - ρ.character (g ^ 2)) / 2 := by
  simp only [ContRepresentation.coe_character, pow_two g]
  exact (congrArg (fun σ ↦ Representation.character σ g) ρ.toRepresentation_exteriorSquare).trans
    (Representation.char_exteriorSquare ρ.toRepresentation g two_ne_zero)

/-- Inflation from a finite normal level commutes with the exterior square. -/
@[simp]
theorem ofFinite_exteriorPower_two (L : IntermediateField F (AlgebraicClosure F)) [Normal F L]
    [FiniteDimensional F L] (σ : Representation ℂ Gal(L/F) V) :
    ofFinite L (σ.exteriorPower 2) = (ofFinite L σ).exteriorSquare := by
  refine ext fun g ↦ ContinuousLinearMap.ext fun x ↦ ?_
  rw [ofFinite_apply, Representation.exteriorPower_apply, exteriorSquare_apply,
    ← LinearMap.ext (ofFinite_apply σ g), toRepresentation_apply_eq_coe]

/-- The exterior square factors through the original Artin field. -/
theorem artinField_exteriorSquare_le : ρ.exteriorSquare.artinField ≤ ρ.artinField := by
  apply exists_ofFinite_eq_iff.mp
  exact ⟨(ρ.toFinite ρ.artinField le_rfl).exteriorPower 2, by simp⟩

/-- Descent to a normal level commutes with the exterior square. -/
theorem toFinite_exteriorSquare {L : IntermediateField F (AlgebraicClosure F)} [Normal F L]
    (h : ρ.artinField ≤ L) :
    ρ.exteriorSquare.toFinite L (ρ.artinField_exteriorSquare_le.trans h) =
      (ρ.toFinite L h).exteriorPower 2 := by
  have hs : Function.Surjective fun g : Field.absoluteGaloisGroup F ↦
      AlgEquiv.restrictNormalHom L g :=
    AlgEquiv.restrictNormalHom_surjective (K₁ := L) (AlgebraicClosure F)
  exact MonoidHom.ext <| hs.forall.mpr fun g ↦ by simp

/-! ### The tensor square -/

/-- The symmetric and alternating quotient maps together identify the tensor square
with the direct sum of the two squares as Galois representations. -/
def tprodSelfEquivSymmetricExterior :
    (ρ.tprod ρ).toRepresentation.Equiv
      (ρ.symmetricSquare.prod ρ.exteriorSquare).toRepresentation :=
  .mk (tensorProductEquivTensorSquare ℂ V ≪≫ₗ tensorSquareEquivSymmetricExterior ℂ V)
    fun g ↦ by
      -- First pass from binary tensors to the second tensor power, then use
      -- equivariance of the algebraic splitting on that power.
      simp only [toRepresentation_tprod, toRepresentation_prod, toRepresentation_symmetricSquare,
        toRepresentation_exteriorSquare, Representation.tprod_apply, LinearEquiv.coe_trans,
        LinearMap.comp_assoc, tensorProductEquivTensorSquare_comp_map]
      rw [← Representation.tensorPower_apply,
        ← ρ.toRepresentation.tensorSquareEquivSymmetricExterior_toLinearEquiv,
        Representation.Equiv.toLinearEquiv_toLinearMap]
      exact Representation.IntertwiningMap.isIntertwining_assoc _ _ g _

/-- The underlying linear map uses the binary tensor comparison followed by the
canonical splitting of the second tensor power. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_toLinearEquiv :
    ρ.tprodSelfEquivSymmetricExterior.toLinearEquiv =
      tensorProductEquivTensorSquare ℂ V ≪≫ₗ tensorSquareEquivSymmetricExterior ℂ V := by
  rw [tprodSelfEquivSymmetricExterior, Representation.Equiv.toLinearEquiv_mk']

/-- A pure tensor maps to its symmetric class and its wedge. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_tmul (x y : V) :
    ρ.tprodSelfEquivSymmetricExterior (x ⊗ₜ[ℂ] y) =
      (SymmetricPower.tprod ℂ ![x, y], exteriorPower.ιMulti ℂ 2 ![x, y]) := by
  simp [tprodSelfEquivSymmetricExterior]

/-- The inverse splitting adds the symmetric and antisymmetric representatives. -/
@[simp]
theorem tprodSelfEquivSymmetricExterior_symm_apply (z : (Sym[ℂ]^2V) × (⋀[ℂ]^2 V)) :
    ρ.tprodSelfEquivSymmetricExterior.symm z =
      (tensorProductEquivTensorSquare ℂ V).symm
        (SymmetricPower.toTensorSquare ℂ V z.1 + exteriorPower.toTensorSquare ℂ V z.2) := by
  simp [tprodSelfEquivSymmetricExterior]

end TauCeti.ArtinRep
