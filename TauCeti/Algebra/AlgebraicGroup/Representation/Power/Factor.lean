/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Pullback
import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Restriction
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact

/-!
# Representations of one factor of a power of an affine group

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, and let `I` be a finite type.
For `i : I`, the projection `G^I → G` to the factor `i` makes each representation of `G` a
representation of `G^I`, on which the other factors act trivially. This file defines this functor
for representations on finite projective modules. Its source is the category of comodules over `H`,
and not over the first tensor power of `H`, which is the category `PowerRep R H Unit`. The two are
equivalent, by the functor for `I = Unit`.

## Main definitions

* `CommHopfAlgCat.repFactorProjective R H i`: the representations of `G` as representations of the
  factor `i` of `G^I`. This functor is monoidal, additive and `R`-linear.
* `CommHopfAlgCat.repFactorProjectiveCompPullback`: the pullback along a map of finite types
  `f : I → J` carries the factor `i` to the factor `f i`.

## Main results

* `CommHopfAlgCat.isEquivalence_repFactorProjective_unit`: the representations of `G` are the
  representations of the first power of `G`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory TauCeti TauCeti.FGComoduleCat CoalgHom

universe u

namespace CommHopfAlgCat

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) {I J : Type*} [Finite I] [Finite J]

/-- The representations of `G` on finite projective modules, as representations of `G^I` through the
projection to the factor `i`. -/
-- Exposed: the statements on `repFactorProjective` use that it does not change the modules.
@[expose]
noncomputable def repFactorProjective (i : I) :
    (isProjective.{u, u, u} R H).FullSubcategory ⥤ PowerRep R H I :=
  corestrictProjective (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom

/-- The functor for a factor is monoidal. -/
noncomputable instance (i : I) : (repFactorProjective R H i).Monoidal :=
  inferInstanceAs (corestrictProjective.{u, u, u, u}
    (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom).Monoidal

/-- The functor for a factor is additive. -/
instance (i : I) : (repFactorProjective R H i).Additive :=
  inferInstanceAs (corestrictProjective.{u, u, u, u}
    (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom).Additive

/-- The functor for a factor is `R`-linear. -/
instance (i : I) : (repFactorProjective R H i).Linear R :=
  inferInstanceAs ((corestrictProjective.{u, u, u, u}
    (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom).Linear R)

/-- The functor for the factor `i` on objects is corestriction along the inclusion of this
factor. -/
@[simp]
theorem repFactorProjective_obj_obj (i : I) (V : (isProjective.{u, u, u} R H).FullSubcategory) :
    ((repFactorProjective R H i).obj V).obj =
      (corestrict (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom).obj V.obj :=
  (rfl)

/-- The functor for a factor does not change the linear map under a morphism. -/
@[simp]
theorem repFactorProjective_map_toLinearMap (i : I)
    {V W : (isProjective.{u, u, u} R H).FullSubcategory} (g : V ⟶ W) :
    ((repFactorProjective R H i).map g).hom.hom.toLinearMap = g.hom.hom.toLinearMap :=
  (rfl)

/-- The pullback along `f : I → J` of functions on the factor `i` are functions on the factor
`f i`. -/
private theorem hom_reindex_comp_includeFactor (f : I → J) (i : I) :
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.comp
        (includeFactor R (fun _ : I ↦ H) i).hom =
      (includeFactor R (fun _ : J ↦ H) (f i)).hom := by
  rw [← includeFactor_iteratedTensorProductReindex, hom_comp]

/-- The pullback of representations along `f : I → J` carries the representations of the factor `i`
of `G^I` to the representations of the factor `f i` of `G^J`. -/
noncomputable def repFactorProjectiveCompPullback (f : I → J) (i : I) :
    repFactorProjective R H i ⋙ repPullbackProjective R H f ≅ repFactorProjective R H (f i) :=
  (BialgHom.corestrictProjectiveCompIso (includeFactor R (fun _ : I ↦ H) i).hom
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom).symm ≪≫
    corestrictProjectiveCongr
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i))

/-- The comparison `repFactorProjectiveCompPullback` acts by the identity on the underlying
modules. -/
@[simp]
theorem repFactorProjectiveCompPullback_hom_app_toLinearMap (f : I → J) (i : I)
    (V : (isProjective.{u, u, u} R H).FullSubcategory) :
    ((repFactorProjectiveCompPullback R H f i).hom.app V).hom.hom.toLinearMap = LinearMap.id := by
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    ((congrArg (·.hom.toLinearMap) (corestrictProjectiveCongr_hom_app_hom
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i)) V)).trans
        (corestrictCongr_hom_app_toLinearMap _ V.obj))
    ((congrArg (·.hom.toLinearMap) (BialgHom.corestrictProjectiveCompIso_inv_app_hom
      (includeFactor R (fun _ : I ↦ H) i).hom
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom V)).trans
        (BialgHom.corestrictCompIso_inv_app_toLinearMap
          (includeFactor R (fun _ : I ↦ H) i).hom
          (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom V.obj))).trans
            (LinearMap.id_comp _)

/-- The inverse of `repFactorProjectiveCompPullback` acts by the identity on the underlying
modules. -/
@[simp]
theorem repFactorProjectiveCompPullback_inv_app_toLinearMap (f : I → J) (i : I)
    (V : (isProjective.{u, u, u} R H).FullSubcategory) :
    ((repFactorProjectiveCompPullback R H f i).inv.app V).hom.hom.toLinearMap = LinearMap.id := by
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    ((congrArg (·.hom.toLinearMap) (BialgHom.corestrictProjectiveCompIso_hom_app_hom
      (includeFactor R (fun _ : I ↦ H) i).hom
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom V)).trans
        (BialgHom.corestrictCompIso_hom_app_toLinearMap
          (includeFactor R (fun _ : I ↦ H) i).hom
          (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom V.obj))
    ((congrArg (·.hom.toLinearMap) (corestrictProjectiveCongr_inv_app_hom
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i)) V)).trans
        (corestrictCongr_inv_app_toLinearMap _ V.obj))).trans (LinearMap.id_comp _)

/-- **The representations of `G` are the representations of the first power of `G`.** A
quasi-inverse is the restriction along the identity of `G`. -/
instance isEquivalence_repFactorProjective_unit : (repFactorProjective R H ()).IsEquivalence :=
  have h₁ : (diagonalHom (𝟙 H) Unit).hom.comp (includeFactor R (fun _ : Unit ↦ H) ()).hom =
      BialgHom.id R H := by
    rw [← hom_comp, includeFactor_diagonalHom, TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id]
  have h₂ : (includeFactor R (fun _ : Unit ↦ H) ()).hom.comp (diagonalHom (𝟙 H) Unit).hom =
      BialgHom.id R (tensorPower R H Unit) := by
    rw [← hom_comp, diagonalHom_def, iteratedTensorProductDesc_id_comp_includeFactor,
      TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id]
  .mk' (repRestrictProjective (𝟙 H))
    ((corestrictProjectiveBialgHomId R H).symm ≪≫
      corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom h₁.symm) ≪≫
        BialgHom.corestrictProjectiveCompIso _ _)
    ((BialgHom.corestrictProjectiveCompIso _ _).symm ≪≫
      corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom h₂) ≪≫
        corestrictProjectiveBialgHomId R (tensorPower R H Unit))

end CommHopfAlgCat
