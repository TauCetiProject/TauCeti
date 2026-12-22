/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.MonoidalComp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective

/-!
# Coherence of corestriction for finite projective comodules

Corestriction along a homomorphism of bialgebras is a monoidal functor between the categories of
finite projective comodules (`CoalgHom.corestrictProjective`). This file proves that it is
functorial in the homomorphism, up to monoidal isomorphisms that satisfy the associativity and unit
laws. The comparison isomorphisms are the restrictions of those for all finitely generated
comodules.

Let `G` be an affine group with coordinate ring `H`. A map `I → J` of finite sets gives the
homomorphism `G ^ J ⟶ G ^ I`, and so it gives a pullback of representations on finite projective
modules. The isomorphisms of this file compare the pullback along a composite `I → J → K` with the
two successive pullbacks. Fargues and Scholze use representations of `(Ĝ ⋊ Q)^I` on finite
projective modules in the definition of excursion data.

## Main definitions

* `TauCeti.FGComoduleCat.corestrictProjectiveCongr`: the corestrictions along equal homomorphisms
  are isomorphic.
* `TauCeti.FGComoduleCat.corestrictProjectiveId`: corestriction along the identity is the identity
  functor.
* `BialgHom.corestrictProjectiveCompIso`: corestriction along a composite is successive
  corestriction.

## Main results

* `TauCeti.FGComoduleCat.isMonoidal_corestrictProjectiveCongr_hom`,
  `TauCeti.FGComoduleCat.isMonoidal_corestrictProjectiveId_hom`,
  `BialgHom.isMonoidal_corestrictProjectiveCompIso_hom`: the comparison isomorphisms are monoidal.
* `BialgHom.corestrictProjectiveCompIso_associativity`,
  `BialgHom.corestrictProjectiveCompIso_id_left`,
  `BialgHom.corestrictProjectiveCompIso_id_right`: associativity and unit coherence.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat CoalgHom

universe u v w x y

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} {E : Type x} {F : Type y}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] [Semiring E] [Bialgebra R E]
  [Semiring F] [Bialgebra R F]

namespace TauCeti.FGComoduleCat

/-- The corestrictions of finite projective comodules along equal homomorphisms of bialgebras are
isomorphic. -/
def corestrictProjectiveCongr {f g : C →ₐc[R] D} (h : f = g) :
    corestrictProjective.{u, v, w, u} f.toCoalgHom ≅ corestrictProjective g.toCoalgHom :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ ((corestrictCongr (congrArg _ h)).app V.obj))
    fun a ↦ ObjectProperty.hom_ext _ ((corestrictCongr (congrArg _ h)).hom.naturality a.hom)

/-- On underlying comodules, `corestrictProjectiveCongr` is `corestrictCongr`. -/
@[simp]
theorem corestrictProjectiveCongr_hom_app_hom {f g : C →ₐc[R] D} (h : f = g)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveCongr h).hom.app V).hom =
      (corestrictCongr (congrArg BialgHom.toCoalgHom h)).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveCongr` is the inverse of
`corestrictCongr`. -/
@[simp]
theorem corestrictProjectiveCongr_inv_app_hom {f g : C →ₐc[R] D} (h : f = g)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveCongr h).inv.app V).hom =
      (corestrictCongr (congrArg BialgHom.toCoalgHom h)).inv.app V.obj :=
  (rfl)

variable (R C) in
/-- Corestriction of finite projective comodules along the identity homomorphism of a bialgebra is
the identity functor. -/
def corestrictProjectiveId :
    corestrictProjective.{u, v, v, u} (BialgHom.id R C).toCoalgHom ≅ 𝟭 _ :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ ((corestrictBialgHomId R C).app V.obj))
    fun a ↦ ObjectProperty.hom_ext _ ((corestrictBialgHomId R C).hom.naturality a.hom)

/-- On underlying comodules, `corestrictProjectiveId` is `corestrictBialgHomId`. -/
@[simp]
theorem corestrictProjectiveId_hom_app_hom
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveId R C).hom.app V).hom = (corestrictBialgHomId R C).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveId` is the inverse of
`corestrictBialgHomId`. -/
@[simp]
theorem corestrictProjectiveId_inv_app_hom
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveId R C).inv.app V).hom = (corestrictBialgHomId R C).inv.app V.obj :=
  (rfl)

end TauCeti.FGComoduleCat

namespace BialgHom

/-- Corestriction of finite projective comodules along a composite of homomorphisms of bialgebras
is successive corestriction. -/
def corestrictProjectiveCompIso (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    corestrictProjective.{u, v, x, u} (g.comp f).toCoalgHom ≅
      corestrictProjective f.toCoalgHom ⋙ corestrictProjective g.toCoalgHom :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _ ((f.corestrictCompIso g).app V.obj))
    fun a ↦ ObjectProperty.hom_ext _ ((f.corestrictCompIso g).hom.naturality a.hom)

/-- On underlying comodules, `corestrictProjectiveCompIso` is `corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_hom_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).hom.app V).hom = (f.corestrictCompIso g).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveCompIso` is the inverse of
`corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_inv_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).inv.app V).hom = (f.corestrictCompIso g).inv.app V.obj :=
  (rfl)

end BialgHom

namespace TauCeti.FGComoduleCat

/-- The comparison of the corestrictions along equal homomorphisms is monoidal. -/
instance isMonoidal_corestrictProjectiveCongr_hom {f g : C →ₐc[R] D} (h : f = g) :
    NatTrans.IsMonoidal (corestrictProjectiveCongr.{u, v, w} h).hom :=
  have := isMonoidal_corestrictCongr_hom.{u, v, w} h
  .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) (f.corestrictProjective_μ_hom X Y)).trans <|
      (NatTrans.IsMonoidal.tensor (τ := (corestrictCongr _).hom) X.obj Y.obj).trans <|
        congrArg (_ ≫ ·) (g.corestrictProjective_μ_hom X Y).symm

/-- The comparison of corestriction along the identity with the identity functor is monoidal. -/
instance isMonoidal_corestrictProjectiveId_hom :
    NatTrans.IsMonoidal (corestrictProjectiveId.{u, v} R C).hom :=
  .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) ((BialgHom.id R C).corestrictProjective_μ_hom X Y)).trans <|
      NatTrans.IsMonoidal.tensor (τ := (corestrictBialgHomId R C).hom) X.obj Y.obj

end TauCeti.FGComoduleCat

namespace BialgHom

/-- The comparison of corestriction along a composite with successive corestriction is monoidal. -/
instance isMonoidal_corestrictProjectiveCompIso_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    NatTrans.IsMonoidal (f.corestrictProjectiveCompIso g).hom :=
  .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) ((g.comp f).corestrictProjective_μ_hom X Y)).trans <|
      (NatTrans.IsMonoidal.tensor (τ := (f.corestrictCompIso g).hom) X.obj Y.obj).trans <|
        congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (g.corestrictProjective_μ_hom _ _)
          (congrArg (corestrict g.toCoalgHom).map (f.corestrictProjective_μ_hom X Y))).symm

/-- Associativity coherence: the two isomorphisms from three successive corestrictions to
corestriction along the triple composite agree. -/
theorem corestrictProjectiveCompIso_associativity (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (h : E →ₐc[R] F) :
    Functor.whiskerLeft (corestrictProjective f.toCoalgHom)
          (g.corestrictProjectiveCompIso h).inv ≫
        (f.corestrictProjectiveCompIso (h.comp g)).inv =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (f.corestrictProjectiveCompIso g).inv
          (corestrictProjective h.toCoalgHom) ≫
        ((g.comp f).corestrictProjectiveCompIso h).inv ≫
        (corestrictProjectiveCongr (BialgHom.comp_assoc h g f).symm).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, ObjectProperty.FullSubcategory.comp_hom,
    corestrictProjective_map_hom, corestrictProjectiveCompIso_inv_app_hom,
    corestrictProjectiveCongr_hom_app_hom, corestrictCompIso_def]
  exact congrArg (fun α ↦ α.app V.obj)
    (CoalgHom.corestrictCompIso_associativity f.toCoalgHom g.toCoalgHom h.toCoalgHom)

/-- Left unit coherence: corestriction along the identity followed by corestriction along `f`
agrees with `BialgHom.corestrictProjectiveCompIso`. -/
theorem corestrictProjectiveCompIso_id_left (f : C →ₐc[R] D) :
    Functor.whiskerRight (corestrictProjectiveId R C).hom (corestrictProjective f.toCoalgHom) ≫
        (Functor.leftUnitor _).hom =
      ((BialgHom.id R C).corestrictProjectiveCompIso f).inv ≫
        (corestrictProjectiveCongr (BialgHom.comp_id f)).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, corestrictProjective_map_hom,
    corestrictProjectiveCompIso_inv_app_hom, corestrictProjectiveCongr_hom_app_hom,
    corestrictProjectiveId_hom_app_hom, corestrictBialgHomId_def, corestrictCompIso_def]
  exact congrArg (fun α ↦ α.app V.obj)
    (CoalgHom.corestrictCompIso_id_left f.toCoalgHom)

/-- Right unit coherence: corestriction along `f` followed by corestriction along the identity
agrees with `BialgHom.corestrictProjectiveCompIso`. -/
theorem corestrictProjectiveCompIso_id_right (f : C →ₐc[R] D) :
    Functor.whiskerLeft (corestrictProjective f.toCoalgHom) (corestrictProjectiveId R D).hom ≫
        (Functor.rightUnitor _).hom =
      (f.corestrictProjectiveCompIso (BialgHom.id R D)).inv ≫
        (corestrictProjectiveCongr (BialgHom.id_comp f)).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, corestrictProjectiveCompIso_inv_app_hom,
    corestrictProjectiveCongr_hom_app_hom, corestrictProjectiveId_hom_app_hom,
    corestrictBialgHomId_def, corestrictCompIso_def]
  exact congrArg (fun α ↦ α.app V.obj)
    (CoalgHom.corestrictCompIso_id_right f.toCoalgHom)

end BialgHom
