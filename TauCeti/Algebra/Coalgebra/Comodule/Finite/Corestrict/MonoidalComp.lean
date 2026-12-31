/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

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

* `TauCeti.FGComoduleCat.corestrictBialgHomId`: corestriction along the identity is the identity
  functor.
* `BialgHom.corestrictCompIso`: corestriction along a composite is successive corestriction.
* `BialgHom.corestrictCompIsoOfEq`: if `g.comp f = k`, then corestriction along `k` is successive
  corestriction along `f` and `g`.

## Main results

* `TauCeti.FGComoduleCat.isMonoidal_corestrictCongr_hom`,
  `TauCeti.FGComoduleCat.isMonoidal_corestrictBialgHomId_hom`,
  `BialgHom.isMonoidal_corestrictCompIso_hom`,
  `BialgHom.isMonoidal_corestrictCompIsoOfEq_hom`: the comparison isomorphisms are monoidal.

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
  exact .of_tensor _ fun X Y ↦ hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp, corestrict_μ_toLinearMap, corestrictCongr_hom_app_toLinearMap,
      tensorHom_toLinearMap]
    -- The carriers of the bundled objects agree only by unfolding, so `map_id` is given as a term.
    exact TensorProduct.map_id.symm

variable (R C) in
/-- Corestriction along the identity homomorphism of a bialgebra is the identity functor. -/
def corestrictBialgHomId :
    corestrict.{u, v, v, u} (BialgHom.id R C).toCoalgHom ≅ 𝟭 (FGComoduleCat.{u, v, u} R C) :=
  corestrictId R C

variable (R C) in
/-- The comparison for the identity homomorphism of a bialgebra is the comparison for the identity
homomorphism of the underlying coalgebra. -/
theorem corestrictBialgHomId_def :
    corestrictBialgHomId.{u, v} R C = corestrictId.{u, v, u} R C :=
  (rfl)

@[simp]
theorem corestrictBialgHomId_hom_app_toLinearMap (V : FGComoduleCat.{u, v, u} R C) :
    ((corestrictBialgHomId R C).hom.app V).hom.toLinearMap = LinearMap.id :=
  corestrictId_hom_app_toLinearMap V

@[simp]
theorem corestrictBialgHomId_inv_app_toLinearMap (V : FGComoduleCat.{u, v, u} R C) :
    ((corestrictBialgHomId R C).inv.app V).hom.toLinearMap = LinearMap.id :=
  corestrictId_inv_app_toLinearMap V

/-- The comparison of corestriction along the identity with the identity functor is monoidal. -/
instance isMonoidal_corestrictBialgHomId_hom :
    NatTrans.IsMonoidal (corestrictBialgHomId.{u, v} R C).hom :=
  .of_tensor _ fun X Y ↦ hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp, corestrict_μ_toLinearMap, corestrictBialgHomId_hom_app_toLinearMap,
      tensorHom_toLinearMap, id_μ, toLinearMap_id]
    -- The carriers of the bundled objects agree only by unfolding, so `map_id` is given as a term.
    exact TensorProduct.map_id.symm

end TauCeti.FGComoduleCat

namespace BialgHom

/-- Corestriction along a composite of homomorphisms of bialgebras is successive corestriction. -/
def corestrictCompIso (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    corestrict.{u, v, x, u} (g.comp f).toCoalgHom ≅
      corestrict f.toCoalgHom ⋙ corestrict g.toCoalgHom :=
  CoalgHom.corestrictCompIso f.toCoalgHom g.toCoalgHom

/-- The comparison for a composite of homomorphisms of bialgebras is the comparison for the
composite of the underlying homomorphisms of coalgebras. -/
theorem corestrictCompIso_def (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    f.corestrictCompIso g = f.toCoalgHom.corestrictCompIso g.toCoalgHom :=
  (rfl)

@[simp]
theorem corestrictCompIso_hom_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIso g).hom.app V).hom.toLinearMap = LinearMap.id :=
  f.toCoalgHom.corestrictCompIso_hom_app_toLinearMap g.toCoalgHom V

@[simp]
theorem corestrictCompIso_inv_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIso g).inv.app V).hom.toLinearMap = LinearMap.id :=
  f.toCoalgHom.corestrictCompIso_inv_app_toLinearMap g.toCoalgHom V

/-- The comparison of corestriction along a composite with successive corestriction is monoidal. -/
instance isMonoidal_corestrictCompIso_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    NatTrans.IsMonoidal (f.corestrictCompIso g).hom :=
  .of_tensor _ fun X Y ↦ hom_ext_toLinearMap <| by
    simp only [toLinearMap_comp, corestrict_μ_toLinearMap, corestrictCompIso_hom_app_toLinearMap,
      tensorHom_toLinearMap, comp_μ, corestrict_map_toLinearMap]
    -- The carriers of the bundled objects agree only by unfolding, so `map_id` is given as a term.
    exact TensorProduct.map_id.symm

/-- If `g.comp f = k`, then corestriction along `k` is successive corestriction along `f` and
`g`. -/
def corestrictCompIsoOfEq (f : C →ₐc[R] D) (g : D →ₐc[R] E) {k : C →ₐc[R] E} (h : g.comp f = k) :
    corestrict.{u, v, x, u} k.toCoalgHom ≅ corestrict f.toCoalgHom ⋙ corestrict g.toCoalgHom :=
  f.toCoalgHom.corestrictCompIsoOfEq g.toCoalgHom (congrArg BialgHom.toCoalgHom h)

/-- The comparison `corestrictCompIsoOfEq` for homomorphisms of bialgebras is the comparison for
the underlying homomorphisms of coalgebras. -/
theorem corestrictCompIsoOfEq_def (f : C →ₐc[R] D) (g : D →ₐc[R] E) {k : C →ₐc[R] E}
    (h : g.comp f = k) :
    f.corestrictCompIsoOfEq g h =
      f.toCoalgHom.corestrictCompIsoOfEq g.toCoalgHom (congrArg BialgHom.toCoalgHom h) :=
  (rfl)

/-- For the composite itself, `corestrictCompIsoOfEq` is `corestrictCompIso`. -/
@[simp]
theorem corestrictCompIsoOfEq_rfl (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    f.corestrictCompIsoOfEq g rfl = f.corestrictCompIso g :=
  (f.corestrictCompIsoOfEq_def g rfl).trans <|
    (f.toCoalgHom.corestrictCompIsoOfEq_rfl g.toCoalgHom).trans (f.corestrictCompIso_def g).symm

/-- The comparison `corestrictCompIsoOfEq` acts by the identity on the underlying modules. -/
@[simp]
theorem corestrictCompIsoOfEq_hom_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIsoOfEq g h).hom.app V).hom.toLinearMap = LinearMap.id :=
  f.toCoalgHom.corestrictCompIsoOfEq_hom_app_toLinearMap g.toCoalgHom _ V

/-- The inverse of `corestrictCompIsoOfEq` acts by the identity on the underlying modules. -/
@[simp]
theorem corestrictCompIsoOfEq_inv_app_toLinearMap (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) (V : FGComoduleCat.{u, v, u} R C) :
    ((f.corestrictCompIsoOfEq g h).inv.app V).hom.toLinearMap = LinearMap.id :=
  f.toCoalgHom.corestrictCompIsoOfEq_inv_app_toLinearMap g.toCoalgHom _ V

/-- The comparison `corestrictCompIsoOfEq` is monoidal. -/
instance isMonoidal_corestrictCompIsoOfEq_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) :
    NatTrans.IsMonoidal (f.corestrictCompIsoOfEq g h).hom := by
  subst h
  rw [corestrictCompIsoOfEq_rfl]
  infer_instance

end BialgHom
