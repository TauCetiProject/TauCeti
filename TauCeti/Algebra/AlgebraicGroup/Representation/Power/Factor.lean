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
* `CommHopfAlgCat.repFactorProjectivePullbackIso`: the pullback along a map of finite types
  `f : I → J` carries the factor `i` to the factor `f i`. The comparison is monoidal.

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
-- Exposed: the statements of `repFactorProjective_map_toLinearMap`, of the lemmas on `ε`, `η`, `μ`,
-- `δ` and of those on `repFactorProjectivePullbackIso` typecheck only if the module of the image
-- unfolds to the original module.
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

/-- The unit map of the functor for a factor is that of corestriction. -/
@[simp]
theorem repFactorProjective_ε_hom (i : I) :
    (Functor.LaxMonoidal.ε (repFactorProjective R H i)).hom =
      Functor.LaxMonoidal.ε (corestrict (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom) :=
  BialgHom.corestrictProjective_ε_hom _

/-- The inverse unit map of the functor for a factor is that of corestriction. -/
@[simp]
theorem repFactorProjective_η_hom (i : I) :
    (Functor.OplaxMonoidal.η (repFactorProjective R H i)).hom =
      Functor.OplaxMonoidal.η (corestrict (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom) :=
  BialgHom.corestrictProjective_η_hom _

/-- The tensor map of the functor for a factor is that of corestriction. -/
@[simp]
theorem repFactorProjective_μ_hom (i : I)
    (V W : (isProjective.{u, u, u} R H).FullSubcategory) :
    (Functor.LaxMonoidal.μ (repFactorProjective R H i) V W).hom =
      Functor.LaxMonoidal.μ (corestrict (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom)
        V.obj W.obj :=
  BialgHom.corestrictProjective_μ_hom _ V W

/-- The inverse tensor map of the functor for a factor is that of corestriction. -/
@[simp]
theorem repFactorProjective_δ_hom (i : I)
    (V W : (isProjective.{u, u, u} R H).FullSubcategory) :
    (Functor.OplaxMonoidal.δ (repFactorProjective R H i) V W).hom =
      Functor.OplaxMonoidal.δ (corestrict (includeFactor R (fun _ : I ↦ H) i).hom.toCoalgHom)
        V.obj W.obj :=
  BialgHom.corestrictProjective_δ_hom _ V W

/-- The pullback along `f : I → J` of functions on the factor `i` are functions on the factor
`f i`. -/
private theorem hom_reindex_comp_includeFactor (f : I → J) (i : I) :
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.comp
        (includeFactor R (fun _ : I ↦ H) i).hom =
      (includeFactor R (fun _ : J ↦ H) (f i)).hom := by
  rw [← includeFactor_iteratedTensorProductReindex, hom_comp]

/-- The pullback of representations along `f : I → J` carries the representations of the factor `i`
of `G^I` to the representations of the factor `f i` of `G^J`. -/
noncomputable def repFactorProjectivePullbackIso (f : I → J) (i : I) :
    repFactorProjective R H i ⋙ repPullbackProjective R H f ≅ repFactorProjective R H (f i) :=
  (BialgHom.corestrictProjectiveCompIso (includeFactor R (fun _ : I ↦ H) i).hom
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom).symm ≪≫
    corestrictProjectiveCongr
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i))

/-- The comparison `repFactorProjectivePullbackIso` acts by the identity on the underlying
modules. -/
@[simp]
theorem repFactorProjectivePullbackIso_hom_app_toLinearMap (f : I → J) (i : I)
    (V : (isProjective.{u, u, u} R H).FullSubcategory) :
    ((repFactorProjectivePullbackIso R H f i).hom.app V).hom.hom.toLinearMap = LinearMap.id := by
  have h₁ := (congrArg (·.hom.toLinearMap) (BialgHom.corestrictProjectiveCompIso_inv_app_hom
    (includeFactor R (fun _ : I ↦ H) i).hom
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom V)).trans
      (BialgHom.corestrictCompIso_inv_app_toLinearMap _ _ V.obj)
  have h₂ := (congrArg (·.hom.toLinearMap) (corestrictProjectiveCongr_hom_app_hom
    (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i)) V)).trans
      (corestrictCongr_hom_app_toLinearMap _ V.obj)
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  exact (toLinearMap_comp _ _).trans
    ((congrArg₂ LinearMap.comp h₂ h₁).trans (LinearMap.id_comp _))

/-- The inverse of `repFactorProjectivePullbackIso` acts by the identity on the underlying
modules. -/
@[simp]
theorem repFactorProjectivePullbackIso_inv_app_toLinearMap (f : I → J) (i : I)
    (V : (isProjective.{u, u, u} R H).FullSubcategory) :
    ((repFactorProjectivePullbackIso R H f i).inv.app V).hom.hom.toLinearMap = LinearMap.id := by
  let e := (repFactorProjectivePullbackIso R H f i).app V
  have h : e.inv.hom.hom.toLinearMap ∘ₗ e.hom.hom.hom.toLinearMap = LinearMap.id :=
    (toLinearMap_comp e.hom.hom e.inv.hom).symm.trans <|
      congrArg (·.hom.hom.toLinearMap) e.hom_inv_id
  rw [Iso.app_hom, repFactorProjectivePullbackIso_hom_app_toLinearMap] at h
  exact (LinearMap.comp_id _).symm.trans h

/-- The comparison `repFactorProjectivePullbackIso` is monoidal. -/
instance isMonoidal_repFactorProjectivePullbackIso_hom (f : I → J) (i : I) :
    NatTrans.IsMonoidal (repFactorProjectivePullbackIso R H f i).hom :=
  have := isMonoidal_corestrictProjectiveCongr_hom (hom_reindex_comp_includeFactor R H f i)
  inferInstanceAs (NatTrans.IsMonoidal
    ((BialgHom.corestrictProjectiveCompIso (includeFactor R (fun _ : I ↦ H) i).hom
        (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom).inv ≫
      (corestrictProjectiveCongr
        (congrArg BialgHom.toCoalgHom (hom_reindex_comp_includeFactor R H f i))).hom))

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
