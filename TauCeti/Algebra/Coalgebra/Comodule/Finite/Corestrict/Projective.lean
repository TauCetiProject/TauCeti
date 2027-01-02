/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.MonoidalComp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic

/-!
# Coherence of corestriction for finite projective comodules

Corestriction along a homomorphism of coalgebras is a functor between the categories of finite
projective comodules (`CoalgHom.corestrictProjective`). This file proves that it is functorial in
the homomorphism, up to isomorphisms that satisfy the associativity and unit laws. The comparison
isomorphisms are the restrictions of those for all finitely generated comodules. For homomorphisms
of bialgebras, corestriction is monoidal, and the comparison isomorphisms are monoidal too.

Let `G` be an affine group with coordinate ring `H`. A map `I → J` of finite sets gives the
homomorphism `G ^ J ⟶ G ^ I`, and so it gives a pullback of representations on finite projective
modules. The isomorphisms of this file compare the pullback along a composite `I → J → K` with the
two successive pullbacks. Fargues and Scholze use representations of `(G^∨ ⋊ Q)^I` on finite
projective modules in the definition of excursion data.

## Main definitions

* `TauCeti.FGComoduleCat.corestrictProjectiveCongr`: the corestrictions along equal homomorphisms
  are isomorphic.
* `TauCeti.FGComoduleCat.corestrictProjectiveId`: corestriction along the identity is the identity
  functor.
* `CoalgHom.corestrictProjectiveCompIso`: corestriction along a composite is successive
  corestriction.
* `CoalgHom.corestrictProjectiveCompIsoOfEq`: if `g.comp f = k`, then successive corestriction
  along `f` and `g` is corestriction along `k`.
* `TauCeti.FGComoduleCat.corestrictProjectiveBialgHomId`, `BialgHom.corestrictProjectiveCompIso`,
  `BialgHom.corestrictProjectiveCompIsoOfEq`: the same comparisons for homomorphisms of bialgebras.

## Main results

* `TauCeti.FGComoduleCat.isMonoidal_corestrictProjectiveCongr_hom`,
  `TauCeti.FGComoduleCat.isMonoidal_corestrictProjectiveBialgHomId_hom`,
  `BialgHom.isMonoidal_corestrictProjectiveCompIso_hom`,
  `BialgHom.isMonoidal_corestrictProjectiveCompIsoOfEq_hom`: the comparison isomorphisms are
  monoidal.
* `CoalgHom.corestrictProjectiveCompIso_associativity`,
  `CoalgHom.corestrictProjectiveCompIso_id_left`,
  `CoalgHom.corestrictProjectiveCompIso_id_right`: associativity and unit coherence.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory TauCeti TauCeti.FGComoduleCat CoalgHom

universe u v w x y z

section Coalgebra

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} {E : Type x} {F : Type y}
  [AddCommMonoid C] [Module R C] [Coalgebra R C] [AddCommMonoid D] [Module R D] [Coalgebra R D]
  [AddCommMonoid E] [Module R E] [Coalgebra R E] [AddCommMonoid F] [Module R F] [Coalgebra R F]

namespace TauCeti.FGComoduleCat

/-- The corestrictions of finite projective comodules along equal homomorphisms of coalgebras are
isomorphic. -/
def corestrictProjectiveCongr {f g : C →ₗc[R] D} (h : f = g) :
    corestrictProjective.{u, v, w, z} f ≅ corestrictProjective g :=
  ((isProjective R D).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (isProjective R C).ι (corestrictCongr h))

/-- On underlying comodules, `corestrictProjectiveCongr` is `corestrictCongr`. -/
@[simp]
theorem corestrictProjectiveCongr_hom_app_hom {f g : C →ₗc[R] D} (h : f = g)
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((corestrictProjectiveCongr h).hom.app V).hom = (corestrictCongr h).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveCongr` is the inverse of
`corestrictCongr`. -/
@[simp]
theorem corestrictProjectiveCongr_inv_app_hom {f g : C →ₗc[R] D} (h : f = g)
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((corestrictProjectiveCongr h).inv.app V).hom = (corestrictCongr h).inv.app V.obj :=
  (rfl)

variable (R C) in
/-- Corestriction of finite projective comodules along the identity homomorphism of a coalgebra is
the identity functor. -/
def corestrictProjectiveId : corestrictProjective.{u, v, v, z} (CoalgHom.id R C) ≅ 𝟭 _ :=
  ((isProjective R C).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (isProjective R C).ι (corestrictId R C))

/-- On underlying comodules, `corestrictProjectiveId` is `corestrictId`. -/
@[simp]
theorem corestrictProjectiveId_hom_app_hom
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((corestrictProjectiveId R C).hom.app V).hom = (corestrictId R C).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveId` is the inverse of
`corestrictId`. -/
@[simp]
theorem corestrictProjectiveId_inv_app_hom
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((corestrictProjectiveId R C).inv.app V).hom = (corestrictId R C).inv.app V.obj :=
  (rfl)

end TauCeti.FGComoduleCat

namespace CoalgHom

/-- Corestriction of finite projective comodules along a composite of homomorphisms of coalgebras
is successive corestriction. -/
def corestrictProjectiveCompIso (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    corestrictProjective.{u, v, x, z} (g.comp f) ≅
      corestrictProjective f ⋙ corestrictProjective g :=
  ((isProjective R E).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (isProjective R C).ι (f.corestrictCompIso g))

/-- On underlying comodules, `corestrictProjectiveCompIso` is `corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_hom_app_hom (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).hom.app V).hom = (f.corestrictCompIso g).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveCompIso` is the inverse of
`corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_inv_app_hom (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).inv.app V).hom = (f.corestrictCompIso g).inv.app V.obj :=
  (rfl)

/-- If `g.comp f = k`, then successive corestriction of finite projective comodules along `f` and
`g` is corestriction along `k`. -/
def corestrictProjectiveCompIsoOfEq (f : C →ₗc[R] D) (g : D →ₗc[R] E) {k : C →ₗc[R] E}
    (h : g.comp f = k) :
    corestrictProjective.{u, v, w, z} f ⋙ corestrictProjective g ≅ corestrictProjective k :=
  ((isProjective R E).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (isProjective R C).ι (f.corestrictCompIsoOfEq g h))

/-- On underlying comodules, `corestrictProjectiveCompIsoOfEq` is `corestrictCompIsoOfEq`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_hom_app_hom (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    {k : C →ₗc[R] E} (h : g.comp f = k) (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIsoOfEq g h).hom.app V).hom =
      (f.corestrictCompIsoOfEq g h).hom.app V.obj :=
  (rfl)

/-- On underlying comodules, the inverse of `corestrictProjectiveCompIsoOfEq` is the inverse of
`corestrictCompIsoOfEq`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_inv_app_hom (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    {k : C →ₗc[R] E} (h : g.comp f = k) (V : (isProjective.{u, v, z} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIsoOfEq g h).inv.app V).hom =
      (f.corestrictCompIsoOfEq g h).inv.app V.obj :=
  (rfl)

/-- For the composite itself, `corestrictProjectiveCompIsoOfEq` is the inverse of
`corestrictProjectiveCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_rfl (f : C →ₗc[R] D) (g : D →ₗc[R] E) :
    f.corestrictProjectiveCompIsoOfEq g rfl =
      (corestrictProjectiveCompIso.{u, v, w, x, z} f g).symm :=
  Iso.ext <| NatTrans.ext <| funext fun V ↦ ObjectProperty.hom_ext _ <| by
    rw [corestrictProjectiveCompIsoOfEq_hom_app_hom, corestrictCompIsoOfEq_rfl, Iso.symm_hom,
      Iso.symm_hom, corestrictProjectiveCompIso_inv_app_hom]

/-- Associativity coherence: the two isomorphisms from three successive corestrictions to
corestriction along the triple composite agree. -/
theorem corestrictProjectiveCompIso_associativity (f : C →ₗc[R] D) (g : D →ₗc[R] E)
    (h : E →ₗc[R] F) :
    Functor.whiskerLeft (corestrictProjective.{u, v, w, z} f)
          (g.corestrictProjectiveCompIso h).inv ≫
        (f.corestrictProjectiveCompIso (h.comp g)).inv =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (f.corestrictProjectiveCompIso g).inv (corestrictProjective h) ≫
        ((g.comp f).corestrictProjectiveCompIso h).inv ≫
        (corestrictProjectiveCongr (CoalgHom.comp_assoc h g f).symm).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, ObjectProperty.FullSubcategory.comp_hom,
    corestrictProjective_map_hom, corestrictProjectiveCompIso_inv_app_hom,
    corestrictProjectiveCongr_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (corestrictCompIso_associativity f g h)

/-- Left unit coherence: corestriction along the identity followed by corestriction along `f`
agrees with `CoalgHom.corestrictProjectiveCompIso`. -/
theorem corestrictProjectiveCompIso_id_left (f : C →ₗc[R] D) :
    Functor.whiskerRight (corestrictProjectiveId R C).hom (corestrictProjective.{u, v, w, z} f) ≫
        (Functor.leftUnitor _).hom =
      ((CoalgHom.id R C).corestrictProjectiveCompIso f).inv ≫
        (corestrictProjectiveCongr (CoalgHom.comp_id f)).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, corestrictProjective_map_hom,
    corestrictProjectiveCompIso_inv_app_hom, corestrictProjectiveCongr_hom_app_hom,
    corestrictProjectiveId_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (corestrictCompIso_id_left f)

/-- Right unit coherence: corestriction along `f` followed by corestriction along the identity
agrees with `CoalgHom.corestrictProjectiveCompIso`. -/
theorem corestrictProjectiveCompIso_id_right (f : C →ₗc[R] D) :
    Functor.whiskerLeft (corestrictProjective.{u, v, w, z} f) (corestrictProjectiveId R D).hom ≫
        (Functor.rightUnitor _).hom =
      (f.corestrictProjectiveCompIso (CoalgHom.id R D)).inv ≫
        (corestrictProjectiveCongr (CoalgHom.id_comp f)).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, corestrictProjectiveCompIso_inv_app_hom,
    corestrictProjectiveCongr_hom_app_hom, corestrictProjectiveId_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (corestrictCompIso_id_right f)

end CoalgHom

end Coalgebra

section Bialgebra

variable {R : Type u} [CommSemiring R] {C : Type v} {D : Type w} {E : Type x}
  [Semiring C] [Bialgebra R C] [Semiring D] [Bialgebra R D] [Semiring E] [Bialgebra R E]

namespace TauCeti.FGComoduleCat

/-- The comparison of the corestrictions along equal homomorphisms of bialgebras is monoidal. -/
instance isMonoidal_corestrictProjectiveCongr_hom {f g : C →ₐc[R] D} (h : f = g) :
    NatTrans.IsMonoidal
      (corestrictProjectiveCongr.{u, v, w, u} (congrArg BialgHom.toCoalgHom h)).hom :=
  have := isMonoidal_corestrictCongr_hom.{u, v, w} h
  .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) (f.corestrictProjective_μ_hom X Y)).trans <|
      (NatTrans.IsMonoidal.tensor (τ := (corestrictCongr _).hom) X.obj Y.obj).trans <|
        congrArg (_ ≫ ·) (g.corestrictProjective_μ_hom X Y).symm

variable (R C) in
/-- Corestriction of finite projective comodules along the identity homomorphism of a bialgebra is
the identity functor. -/
def corestrictProjectiveBialgHomId :
    corestrictProjective.{u, v, v, u} (BialgHom.id R C).toCoalgHom ≅ 𝟭 _ :=
  corestrictProjectiveId R C

variable (R C) in
/-- The comparison for the identity homomorphism of a bialgebra is the comparison for the identity
homomorphism of the underlying coalgebra. -/
theorem corestrictProjectiveBialgHomId_def :
    corestrictProjectiveBialgHomId.{u, v} R C = corestrictProjectiveId.{u, v, u} R C :=
  (rfl)

/-- On underlying comodules, `corestrictProjectiveBialgHomId` is `corestrictBialgHomId`. -/
@[simp]
theorem corestrictProjectiveBialgHomId_hom_app_hom
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveBialgHomId R C).hom.app V).hom =
      (corestrictBialgHomId R C).hom.app V.obj :=
  congrArg (fun e ↦ e.hom.app V.obj) (corestrictBialgHomId_def R C).symm

/-- On underlying comodules, the inverse of `corestrictProjectiveBialgHomId` is the inverse of
`corestrictBialgHomId`. -/
@[simp]
theorem corestrictProjectiveBialgHomId_inv_app_hom
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((corestrictProjectiveBialgHomId R C).inv.app V).hom =
      (corestrictBialgHomId R C).inv.app V.obj :=
  congrArg (fun e ↦ e.inv.app V.obj) (corestrictBialgHomId_def R C).symm

/-- The comparison of corestriction along the identity with the identity functor is monoidal. -/
instance isMonoidal_corestrictProjectiveBialgHomId_hom :
    NatTrans.IsMonoidal (corestrictProjectiveBialgHomId.{u, v} R C).hom := by
  have h : NatTrans.IsMonoidal (corestrictBialgHomId.{u, v} R C).hom := inferInstance
  rw [corestrictBialgHomId_def] at h
  exact .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) ((BialgHom.id R C).corestrictProjective_μ_hom X Y)).trans <|
      h.tensor X.obj Y.obj

end TauCeti.FGComoduleCat

namespace BialgHom

/-- Corestriction of finite projective comodules along a composite of homomorphisms of bialgebras
is successive corestriction. -/
def corestrictProjectiveCompIso (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    corestrictProjective.{u, v, x, u} (g.comp f).toCoalgHom ≅
      corestrictProjective f.toCoalgHom ⋙ corestrictProjective g.toCoalgHom :=
  f.toCoalgHom.corestrictProjectiveCompIso g.toCoalgHom

/-- The comparison for a composite of homomorphisms of bialgebras is the comparison for the
composite of the underlying homomorphisms of coalgebras. -/
theorem corestrictProjectiveCompIso_def (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    f.corestrictProjectiveCompIso g = f.toCoalgHom.corestrictProjectiveCompIso g.toCoalgHom :=
  (rfl)

/-- On underlying comodules, `corestrictProjectiveCompIso` is `corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_hom_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).hom.app V).hom = (f.corestrictCompIso g).hom.app V.obj :=
  congrArg (fun e ↦ e.hom.app V.obj) (corestrictCompIso_def f g).symm

/-- On underlying comodules, the inverse of `corestrictProjectiveCompIso` is the inverse of
`corestrictCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIso_inv_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIso g).inv.app V).hom = (f.corestrictCompIso g).inv.app V.obj :=
  congrArg (fun e ↦ e.inv.app V.obj) (corestrictCompIso_def f g).symm

/-- The comparison of corestriction along a composite with successive corestriction is monoidal. -/
instance isMonoidal_corestrictProjectiveCompIso_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    NatTrans.IsMonoidal (f.corestrictProjectiveCompIso g).hom := by
  have h : NatTrans.IsMonoidal (f.corestrictCompIso.{u, v, w, x} g).hom := inferInstance
  rw [corestrictCompIso_def] at h
  exact .of_tensor _ fun X Y ↦ ObjectProperty.hom_ext _ <|
    (congrArg (· ≫ _) ((g.comp f).corestrictProjective_μ_hom X Y)).trans <|
      (h.tensor X.obj Y.obj).trans <|
        congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (g.corestrictProjective_μ_hom _ _)
          (congrArg (corestrict g.toCoalgHom).map (f.corestrictProjective_μ_hom X Y))).symm

/-- If `g.comp f = k`, then successive corestriction of finite projective comodules along `f` and
`g` is corestriction along `k`. -/
def corestrictProjectiveCompIsoOfEq (f : C →ₐc[R] D) (g : D →ₐc[R] E) {k : C →ₐc[R] E}
    (h : g.comp f = k) :
    corestrictProjective.{u, v, w, u} f.toCoalgHom ⋙ corestrictProjective g.toCoalgHom ≅
      corestrictProjective k.toCoalgHom :=
  f.toCoalgHom.corestrictProjectiveCompIsoOfEq g.toCoalgHom (congrArg BialgHom.toCoalgHom h)

/-- The comparison `corestrictProjectiveCompIsoOfEq` for homomorphisms of bialgebras is the
comparison for the underlying homomorphisms of coalgebras. -/
theorem corestrictProjectiveCompIsoOfEq_def (f : C →ₐc[R] D) (g : D →ₐc[R] E) {k : C →ₐc[R] E}
    (h : g.comp f = k) :
    f.corestrictProjectiveCompIsoOfEq g h =
      f.toCoalgHom.corestrictProjectiveCompIsoOfEq g.toCoalgHom (congrArg BialgHom.toCoalgHom h) :=
  (rfl)

/-- For the composite itself, `corestrictProjectiveCompIsoOfEq` is the inverse of
`corestrictProjectiveCompIso`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_rfl (f : C →ₐc[R] D) (g : D →ₐc[R] E) :
    f.corestrictProjectiveCompIsoOfEq g rfl = (f.corestrictProjectiveCompIso g).symm := by
  rw [corestrictProjectiveCompIsoOfEq_def, corestrictProjectiveCompIso_def]
  exact f.toCoalgHom.corestrictProjectiveCompIsoOfEq_rfl g.toCoalgHom

/-- On underlying comodules, `corestrictProjectiveCompIsoOfEq` is `corestrictCompIsoOfEq`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_hom_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIsoOfEq g h).hom.app V).hom =
      (f.corestrictCompIsoOfEq g h).hom.app V.obj :=
  congrArg (fun e ↦ e.hom.app V.obj) (corestrictCompIsoOfEq_def f g h).symm

/-- On underlying comodules, the inverse of `corestrictProjectiveCompIsoOfEq` is the inverse of
`corestrictCompIsoOfEq`. -/
@[simp]
theorem corestrictProjectiveCompIsoOfEq_inv_app_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) (V : (isProjective.{u, v, u} R C).FullSubcategory) :
    ((f.corestrictProjectiveCompIsoOfEq g h).inv.app V).hom =
      (f.corestrictCompIsoOfEq g h).inv.app V.obj :=
  congrArg (fun e ↦ e.inv.app V.obj) (corestrictCompIsoOfEq_def f g h).symm

/-- The comparison `corestrictProjectiveCompIsoOfEq` is monoidal. -/
instance isMonoidal_corestrictProjectiveCompIsoOfEq_hom (f : C →ₐc[R] D) (g : D →ₐc[R] E)
    {k : C →ₐc[R] E} (h : g.comp f = k) :
    NatTrans.IsMonoidal (f.corestrictProjectiveCompIsoOfEq g h).hom := by
  subst h
  rw [corestrictProjectiveCompIsoOfEq_rfl]
  infer_instance

end BialgHom

end Bialgebra
