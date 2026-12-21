/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Reindex
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.StrongMonoidal

/-!
# Representations of the powers of an affine group along maps of finite sets

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`. For a finite type `ι` the
power `G^ι` has the coordinate Hopf algebra `H^{⊗ι}`, the finite coproduct of copies of `H`. A map
`f : ι → κ` of finite types gives the homomorphism `G^κ → G^ι`, `(g_k) ↦ (g_{f i})`, whose map of
coordinate algebras is `iteratedTensorProductReindex`. Corestriction of comodules along it is the
pullback of representations `Rep(G^ι) ⥤ Rep(G^κ)`.

This file defines these pullbacks for all maps of finite types, with their identity and
composition isomorphisms and their monoidal structure. The pullback along the unique map
`ι → Unit` is the restriction to the diagonal `G → G^ι`. So `repPullbackComp` with `g : κ → Unit`
says that the restriction to the diagonal after a pullback is the restriction to the diagonal.

## Main definitions

* `CommHopfAlgCat.tensorPower R H ι`: the coordinate Hopf algebra `H^{⊗ι}` of `G^ι`.
* `CommHopfAlgCat.repPullback R H f`: the pullback of finite comodules along `f : ι → κ`.
  It is monoidal.
* `CommHopfAlgCat.repPullbackId`, `CommHopfAlgCat.repPullbackComp`: the pullback
  along the identity is the identity, and pullbacks compose.

All comparison isomorphisms act by the identity on the underlying modules.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.4.
-/

public section

open CategoryTheory TauCeti

universe u

namespace CommHopfAlgCat

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R)

/-- The coordinate Hopf algebra `H^{⊗ι}` of the power `G^ι` of the affine group with coordinate
Hopf algebra `H`, for a finite type `ι`. -/
noncomputable abbrev tensorPower (ι : Type*) [Finite ι] : CommHopfAlgCat.{u} R :=
  iteratedTensorProduct R fun _ : ι ↦ H

variable {ι κ μ : Type*} [Finite ι] [Finite κ] [Finite μ]

/-- The pullback `Rep(G^ι) ⥤ Rep(G^κ)` of finite representations along the homomorphism
`G^κ → G^ι`, `(g_k) ↦ (g_{f i})`, for a map `f : ι → κ` of finite types. -/
-- The module of a pulled-back representation must unfold to the original module.
@[expose] noncomputable def repPullback (f : ι → κ) :
    FGComoduleCat.{u, u, u} R (tensorPower R H ι) ⥤ FGComoduleCat.{u, u, u} R (tensorPower R H κ) :=
  FGComoduleCat.corestrict (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom

/-- The pullback along a map of finite types is monoidal. -/
noncomputable instance (f : ι → κ) : (repPullback R H f).Monoidal :=
  inferInstanceAs (FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Monoidal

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

/-- The pullback along the identity of `ι` is the identity functor. -/
noncomputable def repPullbackId : repPullback R H (id : ι → ι) ≅ 𝟭 _ :=
  -- `rfl`: the identity morphism of `CommHopfAlgCat` has the identity coalgebra map.
  FGComoduleCat.corestrictCongr (by rw [iteratedTensorProductReindex_id]; rfl) ≪≫
    FGComoduleCat.corestrictId R (tensorPower R H ι)

/-- The pullback along `f` followed by the pullback along `g` is the pullback along `g ∘ f`. -/
noncomputable def repPullbackComp (f : ι → κ) (g : κ → μ) :
    repPullback R H f ⋙ repPullback R H g ≅ repPullback R H (g ∘ f) :=
  -- `rfl`: a composite in `CommHopfAlgCat` has the composite coalgebra map.
  (CoalgHom.corestrictCompIso _ _).symm ≪≫
    FGComoduleCat.corestrictCongr (by rw [← iteratedTensorProductReindex_comp]; rfl)

/-- The isomorphism `repPullbackId` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackId_hom_app_toLinearMap (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackId R H).hom.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `rw` does not find `Iso.trans_hom`; `erw`
  -- unfolds the exposed definition `repPullback`.
  erw [Iso.trans_hom, NatTrans.comp_app, FGComoduleCat.toLinearMap_comp,
    FGComoduleCat.corestrictId_hom_app_toLinearMap,
    FGComoduleCat.corestrictCongr_hom_app_toLinearMap]
  exact LinearMap.id_comp _

/-- The isomorphism `repPullbackComp` acts by the identity on the underlying modules. -/
@[simp]
theorem repPullbackComp_hom_app_toLinearMap (f : ι → κ) (g : κ → μ)
    (V : FGComoduleCat.{u, u, u} R (tensorPower R H ι)) :
    ((repPullbackComp R H f g).hom.app V).hom.toLinearMap = LinearMap.id := by
  -- The isomorphism has the type of `repPullback`, so `rw` does not find `Iso.trans_hom`; `erw`
  -- unfolds the exposed definition `repPullback`.
  erw [Iso.trans_hom, NatTrans.comp_app, FGComoduleCat.toLinearMap_comp,
    FGComoduleCat.corestrictCongr_hom_app_toLinearMap, Iso.symm_hom,
    CoalgHom.corestrictCompIso_inv_app_toLinearMap]
  exact LinearMap.id_comp _

end CommHopfAlgCat
