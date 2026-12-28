/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Pullback

/-!
# External tensor products of representations of powers of an affine group

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, and let `I` and `J` be finite
types. The external tensor product of a representation `V` of `G^I` and a representation `W` of
`G^J` is the representation of `G^(I ⊕ J)` on `V ⊗ W` in which `G^I` acts on `V` and `G^J` acts on
`W`. This file defines it for representations on finite projective modules, as the tensor product of
the pullbacks along the inclusions of `I` and `J` in `I ⊕ J`.

## Main definitions

* `TauCeti.PowerRep.externalTensor`: the external tensor product of two representations.
* `TauCeti.PowerRep.externalTensorMap`: the external tensor product of two morphisms.

## Main results

* `TauCeti.PowerRep.externalTensorMap_def`: the description by the pullbacks of the two morphisms.
* `TauCeti.PowerRep.externalTensorMap_id` and `TauCeti.PowerRep.externalTensorMap_comp`: the
  external tensor product preserves identities and composition.
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat

universe u

namespace TauCeti

namespace PowerRep

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {I J : Type*} [Finite I] [Finite J]

/-- The external tensor product of a representation of `G^I` and a representation of `G^J`, as a
representation of `G^(I ⊕ J)`: the tensor product of the pullbacks along the two inclusions. -/
-- An abbreviation, so that the lemmas on tensor products apply without unfolding by hand.
noncomputable abbrev externalTensor (V : PowerRep R H I) (W : PowerRep R H J) :
    PowerRep R H (I ⊕ J) :=
  (repPullbackProjective R H Sum.inl).obj V ⊗ (repPullbackProjective R H Sum.inr).obj W

/-- The external tensor product of two morphisms of representations. -/
-- Not an abbreviation: `simp` would unfold it, and then `externalTensorMap_id` would not be in
-- simp-normal form.
noncomputable def externalTensorMap {V V' : PowerRep R H I} {W W' : PowerRep R H J}
    (a : V ⟶ V') (b : W ⟶ W') : externalTensor V W ⟶ externalTensor V' W' :=
  (repPullbackProjective R H Sum.inl).map a ⊗ₘ (repPullbackProjective R H Sum.inr).map b

/-- The external tensor product of two morphisms is the tensor product of their pullbacks along the
two inclusions. -/
theorem externalTensorMap_def {V V' : PowerRep R H I} {W W' : PowerRep R H J}
    (a : V ⟶ V') (b : W ⟶ W') :
    externalTensorMap a b =
      (repPullbackProjective R H Sum.inl).map a ⊗ₘ (repPullbackProjective R H Sum.inr).map b := by
  rw [externalTensorMap]

/-- The external tensor product of two identity morphisms is the identity. -/
@[simp]
theorem externalTensorMap_id (V : PowerRep R H I) (W : PowerRep R H J) :
    externalTensorMap (𝟙 V) (𝟙 W) = 𝟙 (externalTensor V W) := by
  simp only [externalTensorMap, CategoryTheory.Functor.map_id, id_tensorHom_id]

/-- The external tensor product of morphisms preserves composition. -/
@[reassoc]
theorem externalTensorMap_comp {V V' V'' : PowerRep R H I} {W W' W'' : PowerRep R H J}
    (a : V ⟶ V') (a' : V' ⟶ V'') (b : W ⟶ W') (b' : W' ⟶ W'') :
    externalTensorMap (a ≫ a') (b ≫ b') = externalTensorMap a b ≫ externalTensorMap a' b' := by
  simp only [externalTensorMap, Functor.map_comp, tensorHom_comp_tensorHom]

end PowerRep

end TauCeti
