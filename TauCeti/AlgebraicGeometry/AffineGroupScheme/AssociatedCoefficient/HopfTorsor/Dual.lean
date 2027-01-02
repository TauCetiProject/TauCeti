/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Dualizable
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.AssociatedCoefficient.HopfTorsor.Monoidal
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor.Closed

/-!
# Duals of associated bundles

Let `P` be an fpqc torsor over an `R`-scheme `S` under the affine group scheme of a commutative Hopf
algebra `H` over `R`, and let `V` be an `H`-comodule that is finite and projective over `R`. The
associated bundle functor `P.bundle` is monoidal, so it sends the dual of `V` to the dual of the
bundle of `V`. More generally, the sheaf of homomorphisms from the bundle of `V` to the bundle of
any comodule `W` is the bundle of `dual V ⊗ W`.

Both isomorphisms are characterized by their composite with the evaluation of the sheaf of
homomorphisms. For the dual this is the image under `P.bundle` of the evaluation `v ⊗ φ ↦ φ v`, and
for the sheaf of homomorphisms to the bundle of `W` the image of this evaluation tensored with `W`.
They are natural in `V`.

## Main definitions

* `TauCeti.GroupScheme.HopfTorsor.bundleDualIso`: for `V` finite projective, the bundle of the dual
  of `V` is the dual of the bundle of `V`.
* `TauCeti.GroupScheme.HopfTorsor.bundleIhomIso`: for `V` finite projective, the bundle of
  `dual V ⊗ W` is the sheaf of homomorphisms from the bundle of `V` to the bundle of `W`,
  naturally in the comodule `W`.

## Main results

* `whiskerLeft_bundleDualIso_hom_comp_ev` and `whiskerLeft_bundleIhomIso_hom_app_comp_ev`: the two
  isomorphisms carry the evaluation of sheaves to the evaluation of comodules.
* `bundle_map_dualCoevaluation_comp_bundleIhomIso_hom_app`: the coevaluation of comodules gives the
  identity of the bundle of `V`.
* `bundle_map_dualMap_comp_bundleDualIso_hom` and
  `bundle_map_dualMap_whiskerRight_comp_bundleIhomIso_hom_app`: naturality in `V`.

The two isomorphisms are abbreviations for `CategoryTheory.Functor.mapIsoIhomUnit` and
`CategoryTheory.Functor.mapTensorLeftIsoIhom`, so results about a general monoidal functor
apply to them directly. For example,
`CategoryTheory.Functor.mapIsoIhomUnit_hom_whiskerRight_comp_dualTensorIhom_app` says that they
identify the map `E^∨ ⊗ F ⟶ 𝓗om(E, F)` for the bundles `E` and `F` of `V` and `W` with the tensor
comparison of `P.bundle`.
-/

public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.GroupScheme.HopfTorsor

/-! Each theorem below is the corresponding one for the monoidal functor `P.bundle`, with the
pairing of comodules or the transpose of a morphism written out. -/

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]
  {S : Scheme.{u}} {s : S ⟶ Spec (.of R)} (P : HopfTorsor H s)
  (V : FGComoduleCat.{u, u, u} R H) [Module.Projective R V]

/-- For a finite projective comodule `V`, the bundle associated to the dual of `V` is the dual of
the bundle associated to `V`. -/
abbrev bundleDualIso :
    P.bundle.obj (FGComoduleCat.dual R H V).obj ≅
      (P.bundle.obj V.obj ⟶[S.Modules] 𝟙_ S.Modules) :=
  P.bundle.mapIsoIhomUnit _ _

/-- For a finite projective comodule `V`, the bundle associated to `dual V ⊗ W` is the sheaf of
homomorphisms from the bundle of `V` to the bundle of `W`, naturally in the comodule `W`. -/
abbrev bundleIhomIso :
    tensorLeft (FGComoduleCat.dual R H V).obj ⋙ P.bundle ≅
      P.bundle ⋙ ihom (P.bundle.obj V.obj) :=
  P.bundle.mapTensorLeftIsoIhom _ _

-- The next two lemmas have high priority because the general lemmas for `mapIsoIhomUnit` and
-- `mapTensorLeftIsoIhom` also apply, and give the evaluation of the pairing in `ComoduleCat R H`
-- instead of `dualEvaluation`.

/-- For a finite projective comodule `V`, `bundleDualIso` carries the evaluation of the dual sheaf
to the image of the evaluation `V ⊗ dual V ⟶ 𝟙_` of comodules. -/
@[reassoc (attr := simp high)]
theorem whiskerLeft_bundleDualIso_hom_comp_ev :
    P.bundle.obj V.obj ◁ (P.bundleDualIso V).hom ≫
        (ihom.ev (P.bundle.obj V.obj)).app (𝟙_ S.Modules) =
      μ P.bundle V.obj (FGComoduleCat.dual R H V).obj ≫
        P.bundle.map ((β_ V (FGComoduleCat.dual R H V)).hom ≫
          FGComoduleCat.dualEvaluation R H V).hom ≫ η P.bundle := by
  rw [← FGComoduleCat.evaluation_dual_obj]
  exact P.bundle.whiskerLeft_mapIsoIhomUnit_hom_comp_ev

/-- For a finite projective comodule `V`, `bundleIhomIso` carries the evaluation of the sheaf of
homomorphisms to the image of the map `V ⊗ (dual V ⊗ W) ⟶ W` of comodules that evaluates the
first two factors. -/
@[reassoc (attr := simp high)]
theorem whiskerLeft_bundleIhomIso_hom_app_comp_ev (W : ComoduleCat.{u, u, u} R H) :
    P.bundle.obj V.obj ◁ (P.bundleIhomIso V).hom.app W ≫
        (ihom.ev (P.bundle.obj V.obj)).app (P.bundle.obj W) =
      μ P.bundle V.obj ((FGComoduleCat.dual R H V).obj ⊗ W) ≫
        P.bundle.map ((α_ V.obj (FGComoduleCat.dual R H V).obj W).inv ≫
          ((β_ V (FGComoduleCat.dual R H V)).hom ≫ FGComoduleCat.dualEvaluation R H V).hom ▷ W ≫
            (λ_ W).hom) := by
  rw [← FGComoduleCat.evaluation_dual_obj]
  exact P.bundle.whiskerLeft_mapTensorLeftIsoIhom_hom_app_comp_ev W

-- Not `simp`: `bundle_ε` rewrites the left side.
/-- For a finite projective comodule `V`, the identity of the bundle of `V`, as a section of the
sheaf of endomorphisms, is the image of the coevaluation `𝟙_ ⟶ dual V ⊗ V` of comodules. -/
@[reassoc]
theorem bundle_map_dualCoevaluation_comp_bundleIhomIso_hom_app :
    ε P.bundle ≫ P.bundle.map (FGComoduleCat.dualCoevaluation R H V ≫
        (β_ (FGComoduleCat.dual R H V) V).inv).hom ≫ (P.bundleIhomIso V).hom.app V.obj =
      MonoidalClosed.id (P.bundle.obj V.obj) := by
  rw [← FGComoduleCat.coevaluation_dual_obj]
  exact P.bundle.map_coevaluation_comp_mapTensorLeftIsoIhom_hom_app

variable {V} {V' : FGComoduleCat.{u, u, u} R H} [Module.Projective R V']

/-- `bundleDualIso` is natural in the finite projective comodule: it takes the transpose of
`f : V ⟶ V'` to precomposition with the map of bundles of `f`. -/
@[reassoc]
theorem bundle_map_dualMap_comp_bundleDualIso_hom (f : V ⟶ V') :
    P.bundle.map (FGComoduleCat.dualMap f).hom ≫ (P.bundleDualIso V).hom =
      (P.bundleDualIso V').hom ≫ (pre (P.bundle.map f.hom)).app (𝟙_ S.Modules) := by
  rw [← FGComoduleCat.leftMate_dual_obj]
  exact P.bundle.map_leftMate_comp_mapIsoIhomUnit_hom f.hom

/-- `bundleIhomIso` is natural in the finite projective comodule: it takes the transpose of
`f : V ⟶ V'` to precomposition with the map of bundles of `f`. -/
@[reassoc]
theorem bundle_map_dualMap_whiskerRight_comp_bundleIhomIso_hom_app (f : V ⟶ V')
    (W : ComoduleCat.{u, u, u} R H) :
    P.bundle.map ((FGComoduleCat.dualMap f).hom ▷ W) ≫ (P.bundleIhomIso V).hom.app W =
      (P.bundleIhomIso V').hom.app W ≫ (pre (P.bundle.map f.hom)).app (P.bundle.obj W) := by
  rw [← FGComoduleCat.leftMate_dual_obj]
  exact P.bundle.map_leftMate_whiskerRight_comp_mapTensorLeftIsoIhom_hom_app f.hom W

end TauCeti.GroupScheme.HopfTorsor
