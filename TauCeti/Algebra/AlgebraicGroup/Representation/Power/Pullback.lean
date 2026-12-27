/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Reindex
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Projective
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact

/-!
# Representations of the powers of an affine group along maps of finite sets

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`. For a finite type `ι` the
power `G^ι` has the coordinate Hopf algebra `H^{⊗ι}`, the finite coproduct of copies of `H`. A map
`f : ι → κ` of finite types gives the homomorphism `G^κ → G^ι`, `(g_k) ↦ (g_{f i})`, whose map of
coordinate algebras is `iteratedTensorProductReindex`. Corestriction of comodules along it is the
pullback of representations `Rep(G^ι) ⥤ Rep(G^κ)`.

This file defines these pullbacks for all maps of finite types, with their monoidal structure and
with monoidal identity and composition isomorphisms that satisfy the associativity and unit laws.
The pullback along the unique map `ι → Unit` is the restriction to the diagonal `G → G^ι`. So
`repPullbackComp` with `g : κ → Unit` says that the restriction to the diagonal after a pullback is
the restriction to the diagonal.

## Main definitions

* `CommHopfAlgCat.repPullback R H f`: the pullback of finite comodules along `f : ι → κ`.
  It is monoidal, additive and `R`-linear.
* `CommHopfAlgCat.repPullbackId`, `CommHopfAlgCat.repPullbackComp`: the pullback
  along the identity is the identity, and pullbacks compose. Both are monoidal.
* `CommHopfAlgCat.repPullbackProjective`, `CommHopfAlgCat.repPullbackProjectiveId`,
  `CommHopfAlgCat.repPullbackProjectiveComp`: the same for the representations on finite projective
  modules.
* `TauCeti.PowerRep R H I`: the category of the representations of `G^I` on finite projective
  modules, on which these functors are defined.

## Main results

* `CommHopfAlgCat.repPullback_obj_coact`: the coaction of a pulled-back representation is the
  coaction followed by the coordinate map of `f`.
* `CommHopfAlgCat.repPullbackComp_assoc`, `CommHopfAlgCat.repPullbackComp_id_left`,
  `CommHopfAlgCat.repPullbackComp_id_right`: the coherence of the comparison isomorphisms.
* `CommHopfAlgCat.repPullbackProjectiveComp_assoc`,
  `CommHopfAlgCat.repPullbackProjectiveComp_id_left`,
  `CommHopfAlgCat.repPullbackProjectiveComp_id_right`: the coherence for finite projective modules.

All comparison maps act by the identity on the underlying modules.

The pullbacks preserve the representations on finite projective modules, which Fargues and Scholze
use for excursion data. The last section gives the restricted functors, with the same comparison
isomorphisms and the same laws.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory TauCeti

universe u

namespace CommHopfAlgCat

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R)

variable {ι κ μ ν : Type*} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

/-- The pullback `Rep(G^ι) ⥤ Rep(G^κ)` of finite representations along the homomorphism
`G^κ → G^ι`, `(g_k) ↦ (g_{f i})`, for a map `f : ι → κ` of finite types. -/
-- Exposed: the statements about coactions, linear maps and monoidal maps below need the module of
-- a pulled-back representation to unfold to the original module.
@[expose] noncomputable def repPullback (f : ι → κ) :
    FGComoduleCat.{u, u, u} R (tensorPower R H ι) ⥤ FGComoduleCat.{u, u, u} R (tensorPower R H κ) :=
  FGComoduleCat.corestrict (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom

/-- The pullback along a map of finite types is monoidal. -/
noncomputable instance (f : ι → κ) : (repPullback R H f).Monoidal :=
  inferInstanceAs (FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Monoidal

/-- The pullback along a map of finite types is additive. -/
instance repPullback_additive (f : ι → κ) : (repPullback R H f).Additive :=
  inferInstanceAs (TauCeti.FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Additive

/-- The pullback along a map of finite types is `R`-linear. -/
instance repPullback_linear (f : ι → κ) : (repPullback R H f).Linear R :=
  inferInstanceAs ((TauCeti.FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Linear R)

/-- The pullback does not change the underlying module. -/
@[simp]
theorem repPullback_obj_coe (f : ι → κ) (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullback R H f).obj V : Type u) = V :=
  (rfl)

/-- The pullback does not change the underlying linear map of a morphism. -/
@[simp]
theorem repPullback_map_toLinearMap (f : ι → κ)
    {V W : FGComoduleCat.{u, u, u} R (tensorPower R H ι)} (g : V ⟶ W) :
    ((repPullback R H f).map g).hom.toLinearMap = g.hom.toLinearMap :=
  (rfl)

/-- The coaction of a pulled-back representation is the original coaction followed by the
coordinate map of `f`. -/
@[simp]
theorem repPullback_obj_coact (f : ι → κ) (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    Comodule.coact (R := R) (C := tensorPower R H κ) (M := (repPullback R H f).obj V) =
      Comodule.corestrictCoact (R := R) (C := tensorPower R H ι) (D := tensorPower R H κ) (M := V)
        (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom :=
  FGComoduleCat.corestrict_obj_coact _ V

/-- The coaction of a pulled-back representation on an element. -/
theorem repPullback_obj_coact_apply (f : ι → κ)
    (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) (v : V) :
    Comodule.coact (R := R) (C := tensorPower R H κ) (M := (repPullback R H f).obj V) v =
      TensorProduct.map LinearMap.id
        (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom.toLinearMap
        (Comodule.coact (R := R) (C := tensorPower R H ι) (M := V) v) :=
  FGComoduleCat.corestrict_obj_coact_apply _ V v

/-- The unit map of the pullback is the identity on the underlying module. -/
@[simp]
theorem repPullback_ε_toLinearMap (f : ι → κ) :
    (Functor.LaxMonoidal.ε (repPullback R H f)).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.corestrict_ε_toLinearMap (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom

/-- The inverse unit map of the pullback is the identity on the underlying module. -/
@[simp]
theorem repPullback_η_toLinearMap (f : ι → κ) :
    (Functor.OplaxMonoidal.η (repPullback R H f)).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.corestrict_η_toLinearMap (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom

/-- The tensor map of the pullback is the identity on the underlying module. -/
@[simp]
theorem repPullback_μ_toLinearMap (f : ι → κ)
    (V W : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    (Functor.LaxMonoidal.μ (repPullback R H f) V W).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.corestrict_μ_toLinearMap
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom V W

/-- The inverse tensor map of the pullback is the identity on the underlying module. -/
@[simp]
theorem repPullback_δ_toLinearMap (f : ι → κ)
    (V W : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    (Functor.OplaxMonoidal.δ (repPullback R H f) V W).hom.toLinearMap = LinearMap.id :=
  FGComoduleCat.corestrict_δ_toLinearMap
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom V W

variable (ι) in
/-- The coordinate map of the identity of `ι` is the identity homomorphism of bialgebras. -/
private theorem hom_reindex_id :
    (iteratedTensorProductReindex R (fun _ : ι ↦ H) id).hom =
      BialgHom.id R (tensorPower R H ι) := by
  rw [iteratedTensorProductReindex_id,
    TauCeti.CommHopfAlgCat.hom_id_eq_bialgHom_id]

/-- The coordinate maps of `f` and `g` compose to the coordinate map of `g ∘ f`. -/
private theorem hom_reindex_comp (f : ι → κ) (g : κ → μ) :
    (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom.comp
        (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom =
      (iteratedTensorProductReindex R (fun _ : μ ↦ H) (g ∘ f)).hom := by
  rw [← iteratedTensorProductReindex_comp, hom_comp]

variable (ι) in
/-- The pullback along the identity of `ι` is the identity functor. -/
noncomputable def repPullbackId : repPullback R H (id : ι → ι) ≅ 𝟭 _ :=
  FGComoduleCat.corestrictCongr (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) ≪≫
    FGComoduleCat.corestrictBialgHomId R (tensorPower R H ι)

/-- The pullback along `f` followed by the pullback along `g` is the pullback along `g ∘ f`. -/
noncomputable def repPullbackComp (f : ι → κ) (g : κ → μ) :
    repPullback R H f ⋙ repPullback R H g ≅ repPullback R H (g ∘ f) :=
  (BialgHom.corestrictCompIso (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
      (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom).symm ≪≫
    FGComoduleCat.corestrictCongr (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g))

/-- The isomorphism `repPullbackId` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackId_hom_app_toLinearMap (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackId R H ι).hom.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `simp` cannot rewrite its composite.
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    (FGComoduleCat.corestrictBialgHomId_hom_app_toLinearMap V)
    (FGComoduleCat.corestrictCongr_hom_app_toLinearMap
      (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) V)).trans (LinearMap.id_comp _)

/-- The inverse of `repPullbackId` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackId_inv_app_toLinearMap (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackId R H ι).inv.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `simp` cannot rewrite its composite.
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    (FGComoduleCat.corestrictCongr_inv_app_toLinearMap
      (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) V)
    (FGComoduleCat.corestrictBialgHomId_inv_app_toLinearMap V)).trans (LinearMap.id_comp _)

/-- The isomorphism `repPullbackComp` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackComp_hom_app_toLinearMap (f : ι → κ) (g : κ → μ)
    (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackComp R H f g).hom.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `simp` cannot rewrite its composite.
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    (FGComoduleCat.corestrictCongr_hom_app_toLinearMap
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g)) V)
    (BialgHom.corestrictCompIso_inv_app_toLinearMap
      (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
      (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom V)).trans (LinearMap.id_comp _)

/-- The inverse of `repPullbackComp` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackComp_inv_app_toLinearMap (f : ι → κ) (g : κ → μ)
    (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackComp R H f g).inv.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `simp` cannot rewrite its composite.
  -- `toLinearMap_comp` applies by unfolding `Iso.trans`.
  refine (FGComoduleCat.toLinearMap_comp _ _).trans ?_
  exact (congrArg₂ LinearMap.comp
    (BialgHom.corestrictCompIso_hom_app_toLinearMap
      (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
      (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom V)
    (FGComoduleCat.corestrictCongr_inv_app_toLinearMap
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g)) V)).trans (LinearMap.id_comp _)

variable (ι) in
/-- The comparison of the pullback along the identity with the identity functor is monoidal. -/
instance isMonoidal_repPullbackId_hom : NatTrans.IsMonoidal (repPullbackId R H ι).hom := by
  have := FGComoduleCat.isMonoidal_corestrictCongr_hom (hom_reindex_id R H ι)
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((FGComoduleCat.corestrictCongr
        (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι))).hom ≫
      (FGComoduleCat.corestrictBialgHomId R (tensorPower R H ι)).hom))

/-- The comparison of successive pullbacks with the pullback along the composite is monoidal. -/
instance isMonoidal_repPullbackComp_hom (f : ι → κ) (g : κ → μ) :
    NatTrans.IsMonoidal (repPullbackComp R H f g).hom := by
  have := FGComoduleCat.isMonoidal_corestrictCongr_hom (hom_reindex_comp R H f g)
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((BialgHom.corestrictCompIso (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
        (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom).inv ≫
      (FGComoduleCat.corestrictCongr
        (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g))).hom))

/-- The two ways to compose the pullbacks along three maps agree. -/
theorem repPullbackComp_assoc (f : ι → κ) (g : κ → μ) (h : μ → ν) :
    Functor.whiskerLeft (repPullback R H f) (repPullbackComp R H g h).hom ≫
        (repPullbackComp R H f (h ∘ g)).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (repPullbackComp R H f g).hom (repPullback R H h) ≫
          (repPullbackComp R H (g ∘ f) h).hom := by
  refine NatTrans.ext (funext fun V ↦ FGComoduleCat.hom_ext_toLinearMap ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, FGComoduleCat.toLinearMap_comp, FGComoduleCat.toLinearMap_id,
    repPullback_map_toLinearMap, repPullbackComp_hom_app_toLinearMap]
  -- Corestriction keeps the carrier, so each component is the identity map of the carrier of `V`,
  -- and both sides are `LinearMap.id`.
  rfl

/-- Composing with the pullback along the identity on the left is `repPullbackId`. -/
theorem repPullbackComp_id_left (f : ι → κ) :
    (repPullbackComp R H id f).hom =
      Functor.whiskerRight (repPullbackId R H ι).hom (repPullback R H f) ≫
        (Functor.leftUnitor _).hom := by
  refine NatTrans.ext (funext fun V ↦ FGComoduleCat.hom_ext_toLinearMap ?_)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    FGComoduleCat.toLinearMap_comp, FGComoduleCat.toLinearMap_id, repPullback_map_toLinearMap,
    repPullbackId_hom_app_toLinearMap, repPullbackComp_hom_app_toLinearMap]
  -- Corestriction keeps the carrier, so each component is the identity map of the carrier of `V`,
  -- and both sides are `LinearMap.id`.
  rfl

/-- Composing with the pullback along the identity on the right is `repPullbackId`. -/
theorem repPullbackComp_id_right (f : ι → κ) :
    (repPullbackComp R H f id).hom =
      Functor.whiskerLeft (repPullback R H f) (repPullbackId R H κ).hom ≫
        (Functor.rightUnitor _).hom := by
  refine NatTrans.ext (funext fun V ↦ FGComoduleCat.hom_ext_toLinearMap ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    FGComoduleCat.toLinearMap_comp, FGComoduleCat.toLinearMap_id,
    repPullbackId_hom_app_toLinearMap, repPullbackComp_hom_app_toLinearMap]
  -- Corestriction keeps the carrier, so each component is the identity map of the carrier of `V`,
  -- and both sides are `LinearMap.id`.
  rfl

section Projective

open FGComoduleCat CoalgHom

/-- The pullback of representations on finite projective modules along the homomorphism
`G^κ → G^ι`, `(g_k) ↦ (g_{f i})`, for a map `f : ι → κ` of finite types. -/
-- Exposed: the values are full subcategory objects over the values of `repPullback`.
@[expose] noncomputable def repPullbackProjective (f : ι → κ) :
    (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory ⥤
      (isProjective.{u, u, u} R (tensorPower R H κ)).FullSubcategory :=
  corestrictProjective (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom

/-- The pullback of representations on finite projective modules is monoidal. -/
noncomputable instance (f : ι → κ) : (repPullbackProjective R H f).Monoidal :=
  inferInstanceAs (corestrictProjective.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Monoidal

/-- The pullback of representations on finite projective modules is additive. -/
instance repPullbackProjective_additive (f : ι → κ) : (repPullbackProjective R H f).Additive :=
  inferInstanceAs (corestrictProjective.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Additive

/-- The pullback of representations on finite projective modules is `R`-linear. -/
instance repPullbackProjective_linear (f : ι → κ) : (repPullbackProjective R H f).Linear R :=
  inferInstanceAs ((corestrictProjective.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Linear R)

/-- The underlying representation of the pullback is the pullback `repPullback`. -/
@[simp]
theorem repPullbackProjective_obj_obj (f : ι → κ)
    (V : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    ((repPullbackProjective R H f).obj V).obj = (repPullback R H f).obj V.obj :=
  (rfl)

/-- The underlying morphism of the pullback is the pullback `repPullback`. -/
@[simp]
theorem repPullbackProjective_map_hom (f : ι → κ)
    {V W : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory} (g : V ⟶ W) :
    ((repPullbackProjective R H f).map g).hom = (repPullback R H f).map g.hom :=
  (rfl)

/-- The unit map of the pullback is the unit map of `repPullback`. -/
@[simp]
theorem repPullbackProjective_ε_hom (f : ι → κ) :
    (Functor.LaxMonoidal.ε (repPullbackProjective R H f)).hom =
      Functor.LaxMonoidal.ε (repPullback R H f) :=
  BialgHom.corestrictProjective_ε_hom (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom

/-- The inverse unit map of the pullback is the inverse unit map of `repPullback`. -/
@[simp]
theorem repPullbackProjective_η_hom (f : ι → κ) :
    (Functor.OplaxMonoidal.η (repPullbackProjective R H f)).hom =
      Functor.OplaxMonoidal.η (repPullback R H f) :=
  BialgHom.corestrictProjective_η_hom (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom

/-- The tensor map of the pullback is the tensor map of `repPullback`. -/
@[simp]
theorem repPullbackProjective_μ_hom (f : ι → κ)
    (V W : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    (Functor.LaxMonoidal.μ (repPullbackProjective R H f) V W).hom =
      Functor.LaxMonoidal.μ (repPullback R H f) V.obj W.obj :=
  BialgHom.corestrictProjective_μ_hom (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom V W

/-- The inverse tensor map of the pullback is the inverse tensor map of `repPullback`. -/
@[simp]
theorem repPullbackProjective_δ_hom (f : ι → κ)
    (V W : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    (Functor.OplaxMonoidal.δ (repPullbackProjective R H f) V W).hom =
      Functor.OplaxMonoidal.δ (repPullback R H f) V.obj W.obj :=
  BialgHom.corestrictProjective_δ_hom (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom V W

variable (ι) in
/-- The pullback of representations on finite projective modules along the identity of `ι` is the
identity functor. -/
noncomputable def repPullbackProjectiveId : repPullbackProjective R H (id : ι → ι) ≅ 𝟭 _ :=
  corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) ≪≫
    corestrictProjectiveBialgHomId R (tensorPower R H ι)

/-- The pullback of representations on finite projective modules along `f` followed by the pullback
along `g` is the pullback along `g ∘ f`. -/
noncomputable def repPullbackProjectiveComp (f : ι → κ) (g : κ → μ) :
    repPullbackProjective R H f ⋙ repPullbackProjective R H g ≅ repPullbackProjective R H (g ∘ f) :=
  (BialgHom.corestrictProjectiveCompIso (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
      (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom).symm ≪≫
    corestrictProjectiveCongr (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g))

/-- On underlying representations, `repPullbackProjectiveId` is `repPullbackId`. -/
@[simp]
theorem repPullbackProjectiveId_hom_app_hom
    (V : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    ((repPullbackProjectiveId R H ι).hom.app V).hom = (repPullbackId R H ι).hom.app V.obj :=
  congrArg₂ (· ≫ ·) (corestrictProjectiveCongr_hom_app_hom
    (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) V)
    (corestrictProjectiveBialgHomId_hom_app_hom V)

/-- On underlying representations, the inverse of `repPullbackProjectiveId` is the inverse of
`repPullbackId`. -/
@[simp]
theorem repPullbackProjectiveId_inv_app_hom
    (V : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    ((repPullbackProjectiveId R H ι).inv.app V).hom = (repPullbackId R H ι).inv.app V.obj :=
  congrArg₂ (· ≫ ·) (corestrictProjectiveBialgHomId_inv_app_hom V)
    (corestrictProjectiveCongr_inv_app_hom
    (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι)) V)

/-- On underlying representations, `repPullbackProjectiveComp` is `repPullbackComp`. -/
@[simp]
theorem repPullbackProjectiveComp_hom_app_hom (f : ι → κ) (g : κ → μ)
    (V : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    ((repPullbackProjectiveComp R H f g).hom.app V).hom =
      (repPullbackComp R H f g).hom.app V.obj :=
  congrArg₂ (· ≫ ·) (BialgHom.corestrictProjectiveCompIso_inv_app_hom _ _ V)
    (corestrictProjectiveCongr_hom_app_hom
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g)) _)

/-- On underlying representations, the inverse of `repPullbackProjectiveComp` is the inverse of
`repPullbackComp`. -/
@[simp]
theorem repPullbackProjectiveComp_inv_app_hom (f : ι → κ) (g : κ → μ)
    (V : (isProjective.{u, u, u} R (tensorPower R H ι)).FullSubcategory) :
    ((repPullbackProjectiveComp R H f g).inv.app V).hom =
      (repPullbackComp R H f g).inv.app V.obj :=
  congrArg₂ (· ≫ ·) (corestrictProjectiveCongr_inv_app_hom
      (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g)) _)
    (BialgHom.corestrictProjectiveCompIso_hom_app_hom _ _ V)

variable (ι) in
/-- The comparison `repPullbackProjectiveId` is monoidal. -/
instance isMonoidal_repPullbackProjectiveId_hom :
    NatTrans.IsMonoidal (repPullbackProjectiveId R H ι).hom :=
  have := isMonoidal_corestrictProjectiveCongr_hom (hom_reindex_id R H ι)
  inferInstanceAs (NatTrans.IsMonoidal ((corestrictProjectiveCongr
    (congrArg BialgHom.toCoalgHom (hom_reindex_id R H ι))).hom ≫
    (corestrictProjectiveBialgHomId R (tensorPower R H ι)).hom))

/-- The comparison `repPullbackProjectiveComp` is monoidal. -/
instance isMonoidal_repPullbackProjectiveComp_hom (f : ι → κ) (g : κ → μ) :
    NatTrans.IsMonoidal (repPullbackProjectiveComp R H f g).hom :=
  have := isMonoidal_corestrictProjectiveCongr_hom (hom_reindex_comp R H f g)
  inferInstanceAs (NatTrans.IsMonoidal
    ((BialgHom.corestrictProjectiveCompIso
        (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom
        (iteratedTensorProductReindex R (fun _ : μ ↦ H) g).hom).inv ≫
      (corestrictProjectiveCongr
        (congrArg BialgHom.toCoalgHom (hom_reindex_comp R H f g))).hom))

/-- The two ways to compose the pullbacks along three maps agree. -/
theorem repPullbackProjectiveComp_assoc (f : ι → κ) (g : κ → μ) (h : μ → ν) :
    Functor.whiskerLeft (repPullbackProjective R H f) (repPullbackProjectiveComp R H g h).hom ≫
        (repPullbackProjectiveComp R H f (h ∘ g)).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (repPullbackProjectiveComp R H f g).hom
          (repPullbackProjective R H h) ≫
          (repPullbackProjectiveComp R H (g ∘ f) h).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app,
    ObjectProperty.FullSubcategory.comp_hom, repPullbackProjective_map_hom,
    repPullbackProjectiveComp_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (repPullbackComp_assoc R H f g h)

/-- Composing with the pullback along the identity on the left is `repPullbackProjectiveId`. -/
theorem repPullbackProjectiveComp_id_left (f : ι → κ) :
    (repPullbackProjectiveComp R H id f).hom =
      Functor.whiskerRight (repPullbackProjectiveId R H ι).hom (repPullbackProjective R H f) ≫
        (Functor.leftUnitor _).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, repPullbackProjective_map_hom,
    repPullbackProjectiveId_hom_app_hom, repPullbackProjectiveComp_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (repPullbackComp_id_left R H f)

/-- Composing with the pullback along the identity on the right is `repPullbackProjectiveId`. -/
theorem repPullbackProjectiveComp_id_right (f : ι → κ) :
    (repPullbackProjectiveComp R H f id).hom =
      Functor.whiskerLeft (repPullbackProjective R H f) (repPullbackProjectiveId R H κ).hom ≫
        (Functor.rightUnitor _).hom := by
  refine NatTrans.ext (funext fun V ↦ ObjectProperty.hom_ext _ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    ObjectProperty.FullSubcategory.comp_hom, repPullbackProjectiveId_hom_app_hom,
    repPullbackProjectiveComp_hom_app_hom]
  exact congrArg (fun α ↦ α.app V.obj) (repPullbackComp_id_right R H f)

end Projective

end CommHopfAlgCat

open CommHopfAlgCat

namespace TauCeti

/-- The representations of the power `G^I` on finite projective modules, as comodules over the
coordinate Hopf algebra `H^{⊗I}`. -/
-- An abbreviation, so that the monoidal, additive and linear structures of `FullSubcategory` apply.
abbrev PowerRep (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) (I : Type*) [Finite I] :=
  (FGComoduleCat.isProjective.{u, u, u} R (tensorPower R H I)).FullSubcategory

end TauCeti
