/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal

/-!
# Monoidal coherence of corestriction

Corestriction of finitely generated comodules along a homomorphism of bialgebras is a monoidal
functor. For the coordinate rings of affine groups, it is the restriction of representations along a
homomorphism of groups. This file proves that the comparison isomorphisms for equal homomorphisms,
for the identity and for a composite are monoidal. So the restriction of representations is
functorial in the group, up to monoidal isomorphisms.

For finite sets `I` and the powers `G ^ I` of an affine group, this compares the restrictions of
representations along the homomorphisms `G ^ J ⟶ G ^ I` for the maps `I → J`. Fargues and Scholze
use these comparisons in the definition of the Hecke action.

## Main definitions

* `BialgHom.corestrictId`: corestriction along the identity is the identity functor.
* `BialgHom.corestrictCompIso`: corestriction along a composite is successive corestriction.

## Main results

* `TauCeti.FGComoduleCat.isMonoidal_corestrictCongr_hom`, `BialgHom.isMonoidal_corestrictId_hom`,
  `BialgHom.isMonoidal_corestrictCompIso_hom`: the comparison isomorphisms are monoidal.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti TauCeti.FGComoduleCat

universe u v w x

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} {E : Type x}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] [Semiring E] [Bialgebra R E]

namespace TauCeti.FGComoduleCat

/-- The comparison of the corestrictions along equal homomorphisms of bialgebras is monoidal. -/
instance isMonoidal_corestrictCongr_hom {f g : C →ₐc[R] D} (h : f = g) :
    NatTrans.IsMonoidal
      (corestrictCongr.{u, v, w, u} (congrArg BialgHom.toCoalgHom h)).hom := by
  subst h
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (corestrict.{u, v, w, u} f.toCoalgHom)))

end TauCeti.FGComoduleCat

namespace BialgHom

variable (R C) in
/-- Corestriction along the identity homomorphism of a bialgebra is the identity functor. -/
def corestrictId :
    corestrict.{u, v, v, u} (BialgHom.id R C).toCoalgHom ≅ 𝟭 (FGComoduleCat.{u, v, u} R C) :=
  FGComoduleCat.corestrictId R C

@[simp]
theorem corestrictId_hom_app_toLinearMap (V : FGComoduleCat.{u, v, u} R C) :
    ((corestrictId R C).hom.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem corestrictId_inv_app_toLinearMap (V : FGComoduleCat.{u, v, u} R C) :
    ((corestrictId R C).inv.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- Corestriction along a composite of homomorphisms of bialgebras is successive corestriction. -/
def corestrictCompIso (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    corestrict.{u, v, x, u} (g.comp f).toCoalgHom ≅
      corestrict f.toCoalgHom ⋙ corestrict g.toCoalgHom :=
  CoalgHom.corestrictCompIso f.toCoalgHom g.toCoalgHom

@[simp]
theorem corestrictCompIso_hom_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIso g).hom.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem corestrictCompIso_inv_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIso g).inv.app V).hom.toLinearMap = LinearMap.id :=
  (rfl)

/-- The comparison of corestriction along the identity with the identity functor is monoidal. -/
instance isMonoidal_corestrictId_hom : NatTrans.IsMonoidal (corestrictId R C).hom where
  unit := hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp]
    rfl
  tensor X Y := hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp]
    exact TensorProduct.ext' fun _ _ ↦ rfl

/-- The comparison of corestriction along a composite with successive corestriction is monoidal. -/
instance isMonoidal_corestrictCompIso_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    NatTrans.IsMonoidal (f.corestrictCompIso g).hom where
  unit := hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp]
    rfl
  tensor X Y := hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp]
    exact TensorProduct.ext' fun _ _ ↦ rfl

end BialgHom
