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
import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.LinearAlgebra.Contraction.FractionRing
import TauCeti.RepresentationTheory.Dual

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

* `TauCeti.MultiplicativeType.CharacterGroup`, `TauCeti.MultiplicativeType.CocharacterGroup`,
  `TauCeti.MultiplicativeType.RationalCocharacterGroup`: the groups `X`, `Hom(X, ℤ)` and
  `Hom(X, ℤ) ⊗ ℚ` of characters, cocharacters and rational cocharacters over `L`.
* `TauCeti.MultiplicativeType.characterMap`, `TauCeti.MultiplicativeType.cocharacterMap`: the maps
  on characters and cocharacters induced by a morphism of groups.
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

namespace MultiplicativeType

/-- The group of characters over `L` of the affine group `Spec H` over `k`: the group-like elements
of `L ⊗[k] H`. -/
abbrev CharacterGroup : Type _ :=
  GroupLike L (L ⊗[k] H)

/-- The group `Hom(X, ℤ)`, for the group `X` of characters over `L` of the affine group `Spec H`
over `k`. If `Spec H` is a torus which splits over `L`, this is its group of cocharacters
over `L`. -/
abbrev CocharacterGroup : Type _ :=
  Module.Dual ℤ (Additive (CharacterGroup k L H))

/-- The group `Hom(X, ℤ) ⊗ ℚ`, for the group `X` of characters over `L` of the affine group `Spec H`
over `k`. If `Spec H` is a torus which splits over `L`, this is its group of rational cocharacters
over `L`. -/
abbrev RationalCocharacterGroup : Type _ :=
  CocharacterGroup k L H ⊗[ℤ] ℚ

section Map

variable {k H} {H' H'' : Type*} [CommSemiring H'] [HopfAlgebra k H'] [CommSemiring H'']
  [HopfAlgebra k H'']

/-- The map on characters over `L` induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings, that
is, by a morphism of affine groups from `Spec H'` to `Spec H`. -/
noncomputable abbrev characterMap (φ : H →ₐc[k] H') :
    CharacterGroup k L H →* CharacterGroup k L H' :=
  (Bialgebra.TensorProduct.map (BialgHom.id L L) φ).mapGroupLike

/-- The map on cocharacters over `L` induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings,
that is, by a morphism of affine groups from `Spec H'` to `Spec H`: the dual of the map on
characters. -/
noncomputable def cocharacterMap (φ : H →ₐc[k] H') :
    CocharacterGroup k L H' →ₗ[ℤ] CocharacterGroup k L H :=
  (characterMap L φ).toAdditive.toIntLinearMap.dualMap

/-- The defining formula of `TauCeti.MultiplicativeType.cocharacterMap`. -/
theorem cocharacterMap_def (φ : H →ₐc[k] H') :
    cocharacterMap L φ = (characterMap L φ).toAdditive.toIntLinearMap.dualMap :=
  (rfl)

variable {L}

/-- The image of a cocharacter `λ` pairs with a character `χ` as `λ` does with the image of `χ`. -/
@[simp]
theorem cocharacterMap_apply_ofMul (φ : H →ₐc[k] H') (l : CocharacterGroup k L H')
    (χ : CharacterGroup k L H) :
    cocharacterMap L φ l (.ofMul χ) = l (.ofMul (characterMap L φ χ)) := by
  rw [cocharacterMap_def, LinearMap.dualMap_apply, AddMonoidHom.coe_toIntLinearMap,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul]

variable (k L H) in
/-- The identity of the coordinate ring induces the identity on cocharacters. -/
@[simp]
theorem cocharacterMap_id : cocharacterMap L (BialgHom.id k H) = LinearMap.id :=
  LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterMap_apply_ofMul, characterMap,
      Bialgebra.TensorProduct.map_id, BialgHom.mapGroupLike_id, MonoidHom.id_apply,
      LinearMap.id_apply]

/-- The map on cocharacters induced by a composite of morphisms of coordinate rings is the composite
of the induced maps, in the opposite order. -/
theorem cocharacterMap_comp (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') :
    cocharacterMap L (ψ.comp φ) = cocharacterMap L φ ∘ₗ cocharacterMap L ψ :=
  LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterMap_apply_ofMul, characterMap,
      Bialgebra.TensorProduct.map_id_comp, BialgHom.mapGroupLike_comp, MonoidHom.comp_apply,
      LinearMap.comp_apply, cocharacterMap_apply_ofMul, cocharacterMap_apply_ofMul]

end Map

end MultiplicativeType

open MultiplicativeType

/-- The Galois action on the rational cocharacters `X_*(T) ⊗ ℚ` of a group `T` of multiplicative
type with coordinate Hopf algebra `H`: contragredient to the action on the characters of `T` over
`L`, and trivial on `ℚ`. -/
noncomputable def rationalCocharacterRepresentation :
    Representation ℤ (L ≃ₐ[k] L) (RationalCocharacterGroup k L H) :=
  (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual.tprod
    (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ)

/-- The Galois action on rational cocharacters is the tensor product of the contragredient of the
action on characters with the trivial representation on `ℚ`. -/
theorem rationalCocharacterRepresentation_def : rationalCocharacterRepresentation k L H =
    (Representation.ofMulDistribMulAction (L ≃ₐ[k] L) (CharacterGroup k L H)).dual.tprod
      (Representation.trivial ℤ (L ≃ₐ[k] L) ℚ) :=
  (rfl)

variable {k L H}

/-- **The Galois action is adjoint to the action on characters**: pairing `σ x` with the character
`χ` is pairing `x` with `σ⁻¹ χ`. -/
@[simp]
theorem dualTensorHom_rationalCocharacterRepresentation_apply (σ : L ≃ₐ[k] L)
    (x : RationalCocharacterGroup k L H) (χ : CharacterGroup k L H) :
    dualTensorHom ℤ _ ℚ (rationalCocharacterRepresentation k L H σ x) (.ofMul χ) =
      dualTensorHom ℤ _ ℚ x (.ofMul (σ⁻¹ • χ)) := by
  rw [rationalCocharacterRepresentation_def, Representation.dualTensorHom_dual_tprod_apply,
    Representation.trivial_apply, Representation.ofMulDistribMulAction_apply_apply, toMul_ofMul]

/-- A rational cocharacter is Galois invariant exactly when pairing with it is a Galois-invariant
function on characters. -/
theorem mem_invariants_rationalCocharacterRepresentation_iff
    {x : RationalCocharacterGroup k L H} :
    x ∈ (rationalCocharacterRepresentation k L H).invariants ↔
      ∀ (σ : L ≃ₐ[k] L) (χ : CharacterGroup k L H),
        dualTensorHom ℤ _ ℚ x (.ofMul (σ • χ)) = dualTensorHom ℤ _ ℚ x (.ofMul χ) := by
  rw [rationalCocharacterRepresentation_def, Representation.mem_invariants_dual_tprod_iff
    (dualTensorHom_injective_of_isFractionRing _ _ _)]
  simp only [Representation.trivial_apply, Representation.ofMulDistribMulAction_apply_apply,
    Additive.forall, toMul_ofMul]

end TauCeti
