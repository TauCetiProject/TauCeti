/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
import TauCeti.Algebra.Bialgebra.Tensor.Product

/-!
# Characters and cocharacters over an extension

Let `L / k` be an extension and let `T = Spec H` be an affine group over `k`. The characters of `T`
over `L` are the group-like elements of `L ⊗[k] H`. This file names the group `X` that they form and
its duals `Hom(X, ℤ)` and `Hom(X, ℤ) ⊗ ℚ`, and defines the maps on `X` and on `Hom(X, ℤ)` that are
induced by a morphism of affine groups. If `T` is a torus which splits over `L`, then `Hom(X, ℤ)` is
its group of cocharacters over `L`.

## Main definitions

* `TauCeti.MultiplicativeType.CharacterGroup`, `TauCeti.MultiplicativeType.CocharacterGroup`,
  `TauCeti.MultiplicativeType.RationalCocharacterGroup`: the groups `X`, `Hom(X, ℤ)` and
  `Hom(X, ℤ) ⊗ ℚ`.
* `TauCeti.MultiplicativeType.characterMap`, `TauCeti.MultiplicativeType.cocharacterMap`: the maps
  on characters and cocharacters induced by a morphism of coordinate rings.

## Main results

* `TauCeti.MultiplicativeType.characterMap_smul`: the map on characters is equivariant for the
  automorphisms of `L` over `k`.
* `TauCeti.MultiplicativeType.cocharacterMap_apply_ofMul`: the map on cocharacters is adjoint to the
  map on characters.

* `TauCeti.MultiplicativeType.characterMap_unit_comp_counit`,
  `TauCeti.MultiplicativeType.cocharacterMap_unit_comp_counit`: the trivial homomorphism induces the
  trivial maps.

## See also

* `TauCeti.CommHopfAlgCat.geometricCharacterMap`: the map on characters over an algebraic closure,
  for bundled Hopf algebras.

## References

* J. S. Milne, *Algebraic Groups* (2017), Definitions 12.14 and 12.17.
-/

public section

open scoped TensorProduct

namespace TauCeti.MultiplicativeType

section Defs

variable (k L H : Type*) [CommSemiring k] [CommSemiring L] [Algebra k L] [CommSemiring H]
  [HopfAlgebra k H]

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

end Defs

section CharacterMap

variable {k : Type*} (L : Type*) {H H' H'' : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [Semiring H] [Bialgebra k H] [Semiring H'] [Bialgebra k H'] [Semiring H''] [Bialgebra k H'']

/-- The map on characters over `L` induced by a morphism `φ : H →ₐc[k] H'` of coordinate rings, that
is, by a morphism of affine groups from `Spec H'` to `Spec H`. The antipodes play no role, so it is
defined for bialgebras. -/
noncomputable def characterMap (φ : H →ₐc[k] H') :
    GroupLike L (L ⊗[k] H) →* GroupLike L (L ⊗[k] H') :=
  (Bialgebra.TensorProduct.map (BialgHom.id L L) φ).mapGroupLike

/-- The character map is the map on group-like elements after scalar extension.
This formula expands the map, so it is not a simplification rule. -/
theorem characterMap_def (φ : H →ₐc[k] H') :
    characterMap L φ = (Bialgebra.TensorProduct.map (BialgHom.id L L) φ).mapGroupLike :=
  (rfl)

/-- The image of a character `χ` under the map induced by `φ` is the image of the group-like element
`χ` under the scalar extension of `φ`. -/
@[simp]
theorem val_characterMap_apply (φ : H →ₐc[k] H') (χ : GroupLike L (L ⊗[k] H)) :
    (characterMap L φ χ).val = Bialgebra.TensorProduct.map (BialgHom.id L L) φ χ.val := by
  rw [characterMap_def, BialgHom.val_mapGroupLike]

variable (k H) in
/-- The identity of the coordinate ring induces the identity on characters. -/
@[simp]
theorem characterMap_id : characterMap L (BialgHom.id k H) = MonoidHom.id _ := by
  rw [characterMap, Bialgebra.TensorProduct.map_id, BialgHom.mapGroupLike_id]

/-- The map on characters induced by a composite of morphisms of coordinate rings is the composite
of the induced maps. -/
@[simp]
theorem characterMap_comp (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') :
    characterMap L (ψ.comp φ) = (characterMap L ψ).comp (characterMap L φ) := by
  rw [characterMap, Bialgebra.TensorProduct.map_id_comp, BialgHom.mapGroupLike_comp, characterMap,
    characterMap]

variable (k H H') in
/-- The trivial homomorphism of affine groups induces the trivial map on characters. -/
@[simp]
theorem characterMap_unit_comp_counit :
    characterMap L ((Bialgebra.unitBialgHom k H').comp (Bialgebra.counitBialgHom k H)) = 1 := by
  -- The map factors through the characters over `L` of the trivial group, and there is only one.
  have h (x : GroupLike L (L ⊗[k] k)) : x = 1 := GroupLike.val_injective <|
    (Bialgebra.TensorProduct.rid k L L).injective <| by
      simpa using (x.isGroupLikeElem_val.map (Bialgebra.TensorProduct.rid k L L)).counit_eq_one
  ext1 χ
  rw [characterMap_comp, MonoidHom.comp_apply, h (characterMap L _ χ), map_one, one_apply]

/-- The map on characters induced by a morphism of coordinate rings is equivariant for the
automorphisms of `L` over `k`. -/
@[simp]
theorem characterMap_smul (φ : H →ₐc[k] H') (σ : L ≃ₐ[k] L) (χ : GroupLike L (L ⊗[k] H)) :
    characterMap L φ (σ • χ) = σ • characterMap L φ χ := by
  rw [characterMap, BialgHom.mapGroupLike_baseChangeMap_smul]

end CharacterMap

section CocharacterMap

variable {k : Type*} (L : Type*) {H H' H'' : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [CommSemiring H] [HopfAlgebra k H] [CommSemiring H'] [HopfAlgebra k H'] [CommSemiring H'']
  [HopfAlgebra k H'']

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
    rw [← ofMul_toMul x, cocharacterMap_apply_ofMul, characterMap_id, MonoidHom.id_apply,
      LinearMap.id_apply]

/-- The map on cocharacters induced by a composite of morphisms of coordinate rings is the composite
of the induced maps, in the opposite order. -/
@[simp]
theorem cocharacterMap_comp (ψ : H' →ₐc[k] H'') (φ : H →ₐc[k] H') :
    cocharacterMap L (ψ.comp φ) = cocharacterMap L φ ∘ₗ cocharacterMap L ψ :=
  LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterMap_apply_ofMul, characterMap_comp, MonoidHom.comp_apply,
      LinearMap.comp_apply, cocharacterMap_apply_ofMul, cocharacterMap_apply_ofMul]

variable (k H H') in
/-- The trivial homomorphism of affine groups induces the zero map on cocharacters. -/
@[simp]
theorem cocharacterMap_unit_comp_counit :
    cocharacterMap L ((Bialgebra.unitBialgHom k H').comp (Bialgebra.counitBialgHom k H)) = 0 :=
  LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, cocharacterMap_apply_ofMul, characterMap_unit_comp_counit,
      one_apply, ofMul_one, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

end CocharacterMap

end TauCeti.MultiplicativeType
