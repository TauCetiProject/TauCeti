/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Map
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Pullback

/-!
# Inflation of representations of the powers of an affine group

Let `G ⟶ Q` be a homomorphism of affine groups over `R`, given by the map `p : K ⟶ H` of coordinate
Hopf algebras. For a finite type `I` it gives the homomorphism `G^I ⟶ Q^I`. Corestriction of
comodules along its coordinate map is the inflation functor `Rep(Q^I) ⥤ Rep(G^I)` on the
representations on finite projective modules. This file defines the inflation functor and shows
that it commutes with the pullbacks along the maps of finite types.

## Main definitions

* `CommHopfAlgCat.repInflateProjective R p I`: the inflation functor. It is monoidal.
* `CommHopfAlgCat.repInflateProjectivePullbackIso`: inflation commutes with the pullback along a map
  of finite types. The comparison is monoidal.

## Main results

* `CommHopfAlgCat.repInflateProjective_map_toLinearMap`: inflation does not change the linear map
  under a morphism.
* `CommHopfAlgCat.repInflateProjective_ε_hom`, `CommHopfAlgCat.repInflateProjective_η_hom`,
  `CommHopfAlgCat.repInflateProjective_μ_hom` and `CommHopfAlgCat.repInflateProjective_δ_hom`: the
  structure maps of the inflation functor.
* `CommHopfAlgCat.repInflateProjectivePullbackIso_hom_app_toLinearMap`: the comparison acts by the
  identity on the underlying modules.
* `CommHopfAlgCat.isMonoidal_repInflateProjectivePullbackIso_hom`: the comparison is monoidal.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory TauCeti FGComoduleCat CoalgHom
open scoped TensorProduct

universe u

namespace CommHopfAlgCat

variable (R : Type u) [CommRing R] {K H : CommHopfAlgCat.{u} R} (p : K ⟶ H)
  {I J : Type*} [Finite I] [Finite J]

variable (I) in
/-- The inflation of the representations of `Q^I` on finite projective modules to `G^I`, for the
homomorphism `G ⟶ Q` with the map `p : K ⟶ H` of coordinate Hopf algebras. -/
-- Exposed: `Representation/Power/Linear.lean` needs the module of an inflated representation to
-- unfold to the original module.
@[expose] noncomputable def repInflateProjective : PowerRep R K I ⥤ PowerRep R H I :=
  corestrictProjective (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom

/-- The inflation functor is monoidal. -/
noncomputable instance : (repInflateProjective R p I).Monoidal :=
  inferInstanceAs (corestrictProjective.{u, u, u, u}
    (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom).Monoidal

/-- The representation under an inflated representation is the corestriction along the coordinate
map of `G^I ⟶ Q^I`. -/
@[simp]
theorem repInflateProjective_obj_obj (M : PowerRep R K I) :
    ((repInflateProjective R p I).obj M).obj =
      (corestrict (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom).obj M.obj :=
  (rfl)

/-- Inflation does not change the linear map under a morphism. -/
@[simp]
theorem repInflateProjective_map_toLinearMap {M N : PowerRep R K I} (a : M ⟶ N) :
    ((repInflateProjective R p I).map a).hom.hom.toLinearMap = a.hom.hom.toLinearMap :=
  (rfl)

/-- The unit map of the inflation functor is that of the corestriction. -/
@[simp]
theorem repInflateProjective_ε_hom :
    (Functor.LaxMonoidal.ε (repInflateProjective R p I)).hom = Functor.LaxMonoidal.ε
        (corestrict (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom) :=
  BialgHom.corestrictProjective_ε_hom (iteratedTensorProductMap R fun _ : I ↦ p).hom

/-- The inverse unit map of the inflation functor is that of the corestriction. -/
@[simp]
theorem repInflateProjective_η_hom :
    (Functor.OplaxMonoidal.η (repInflateProjective R p I)).hom = Functor.OplaxMonoidal.η
        (corestrict (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom) :=
  BialgHom.corestrictProjective_η_hom (iteratedTensorProductMap R fun _ : I ↦ p).hom

/-- The tensor map of the inflation functor is that of the corestriction. -/
@[simp]
theorem repInflateProjective_μ_hom (M N : PowerRep R K I) :
    (Functor.LaxMonoidal.μ (repInflateProjective R p I) M N).hom = Functor.LaxMonoidal.μ
        (corestrict (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom) M.obj N.obj :=
  BialgHom.corestrictProjective_μ_hom (iteratedTensorProductMap R fun _ : I ↦ p).hom M N

/-- The inverse tensor map of the inflation functor is that of the corestriction. -/
@[simp]
theorem repInflateProjective_δ_hom (M N : PowerRep R K I) :
    (Functor.OplaxMonoidal.δ (repInflateProjective R p I) M N).hom = Functor.OplaxMonoidal.δ
        (corestrict (iteratedTensorProductMap R fun _ : I ↦ p).hom.toCoalgHom) M.obj N.obj :=
  BialgHom.corestrictProjective_δ_hom (iteratedTensorProductMap R fun _ : I ↦ p).hom M N

/-- The unit map of the inflation functor is the identity on `R`. -/
-- Not `simp`, like the next three: `simp` first applies `repInflateProjective_ε_hom`.
theorem repInflateProjective_ε_apply (r : R) :
    (Functor.LaxMonoidal.ε (repInflateProjective R p I)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_ε_apply (iteratedTensorProductMap R fun _ : I ↦ p).hom r

/-- The inverse unit map of the inflation functor is the identity on `R`. -/
theorem repInflateProjective_η_apply (r : R) :
    (Functor.OplaxMonoidal.η (repInflateProjective R p I)).hom.hom.toLinearMap r = r :=
  BialgHom.corestrictProjective_η_apply (iteratedTensorProductMap R fun _ : I ↦ p).hom r

/-- The tensor map of the inflation functor is the identity on the tensor product. -/
theorem repInflateProjective_μ_apply (M N : PowerRep R K I) (x : M.obj ⊗[R] N.obj) :
    (Functor.LaxMonoidal.μ (repInflateProjective R p I) M N).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_μ_apply (iteratedTensorProductMap R fun _ : I ↦ p).hom M N x

/-- The inverse tensor map of the inflation functor is the identity on the tensor product. -/
theorem repInflateProjective_δ_apply (M N : PowerRep R K I) (x : M.obj ⊗[R] N.obj) :
    (Functor.OplaxMonoidal.δ (repInflateProjective R p I) M N).hom.hom.toLinearMap x = x :=
  BialgHom.corestrictProjective_δ_apply (iteratedTensorProductMap R fun _ : I ↦ p).hom M N x

/-- The coordinate maps of the two composites `G^J ⟶ Q^I` agree. -/
private theorem hom_reindex_map (f : I → J) :
    (iteratedTensorProductMap R fun _ : J ↦ p).hom.comp
        (iteratedTensorProductReindex R (fun _ : J ↦ K) f).hom =
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom.comp
        (iteratedTensorProductMap R fun _ : I ↦ p).hom := by
  rw [← hom_comp, iteratedTensorProductReindex_map R (fun _ : J ↦ p) f, hom_comp]

/-- The pullback along a map `f : I → J` of finite types, followed by inflation, is inflation,
followed by the pullback along `f`. -/
noncomputable def repInflateProjectivePullbackIso (f : I → J) :
    repPullbackProjective R K f ⋙ repInflateProjective R p J ≅
      repInflateProjective R p I ⋙ repPullbackProjective R H f :=
  (BialgHom.corestrictProjectiveCompIso (iteratedTensorProductReindex R (fun _ : J ↦ K) f).hom
      (iteratedTensorProductMap R fun _ : J ↦ p).hom).symm ≪≫
    corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom (hom_reindex_map R p f)) ≪≫
      BialgHom.corestrictProjectiveCompIso (iteratedTensorProductMap R fun _ : I ↦ p).hom
        (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom

/-- The comparison `repInflateProjectivePullbackIso` acts by the identity on the underlying
modules. -/
@[simp]
theorem repInflateProjectivePullbackIso_hom_app_toLinearMap (f : I → J) (M : PowerRep R K I) :
    ((repInflateProjectivePullbackIso R p f).hom.app M).hom.hom.toLinearMap = LinearMap.id := by
  have h1 := (congrArg (fun g ↦ g.hom.toLinearMap) (BialgHom.corestrictProjectiveCompIso_inv_app_hom
      (iteratedTensorProductReindex R (fun _ : J ↦ K) f).hom
      (iteratedTensorProductMap R fun _ : J ↦ p).hom M)).trans
        (BialgHom.corestrictCompIso_inv_app_toLinearMap _ _ M.obj)
  have h2 := (congrArg (fun g ↦ g.hom.toLinearMap) (corestrictProjectiveCongr_hom_app_hom
    (congrArg BialgHom.toCoalgHom (hom_reindex_map R p f)) M)).trans
      (corestrictCongr_hom_app_toLinearMap _ M.obj)
  have h3 := (congrArg (fun g ↦ g.hom.toLinearMap)
    (BialgHom.corestrictProjectiveCompIso_hom_app_hom (iteratedTensorProductMap R fun _ : I ↦ p).hom
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom M)).trans
        (BialgHom.corestrictCompIso_hom_app_toLinearMap _ _ M.obj)
  -- The component has the type of `repInflateProjective`, so `simp` cannot rewrite its composite.
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  exact (toLinearMap_comp _ _).trans ((congrArg₂ LinearMap.comp ((toLinearMap_comp _ _).trans
    ((congrArg₂ LinearMap.comp h3 h2).trans (LinearMap.id_comp _))) h1).trans (LinearMap.id_comp _))

/-- The inverse of the comparison `repInflateProjectivePullbackIso` acts by the identity on the
underlying modules. -/
@[simp]
theorem repInflateProjectivePullbackIso_inv_app_toLinearMap (f : I → J) (M : PowerRep R K I) :
    ((repInflateProjectivePullbackIso R p f).inv.app M).hom.hom.toLinearMap = LinearMap.id := by
  have h := congrArg (fun g ↦ g.hom.hom.toLinearMap)
    ((repInflateProjectivePullbackIso R p f).hom_inv_id_app M)
  refine Eq.trans ?_ h
  refine Eq.symm ((FGComoduleCat.toLinearMap_comp _ _).trans ?_)
  rw [repInflateProjectivePullbackIso_hom_app_toLinearMap]
  exact LinearMap.comp_id _

/-- The comparison `repInflateProjectivePullbackIso` is monoidal. -/
instance isMonoidal_repInflateProjectivePullbackIso_hom (f : I → J) :
    NatTrans.IsMonoidal (repInflateProjectivePullbackIso R p f).hom :=
  have := isMonoidal_corestrictProjectiveCongr_hom (hom_reindex_map R p f)
  inferInstanceAs (NatTrans.IsMonoidal ((BialgHom.corestrictProjectiveCompIso
        (iteratedTensorProductReindex R (fun _ : J ↦ K) f).hom
        (iteratedTensorProductMap R fun _ : J ↦ p).hom).inv ≫
      (corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom (hom_reindex_map R p f))).hom ≫
      (BialgHom.corestrictProjectiveCompIso (iteratedTensorProductMap R fun _ : I ↦ p).hom
        (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom).hom))

end CommHopfAlgCat
