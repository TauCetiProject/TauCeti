/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

/-!
# Reflexive sheaves of modules on a scheme

Let `X` be a scheme. The *dual* of an `𝒪_X`-module `M` is the internal Hom `M^∨ = 𝓗om(M, 𝒪_X)`,
and the evaluation map `M ⟶ M^∨∨` into the double dual sends a section `m` to evaluation at `m`
(`TauCeti.doubleDualMap`, the transpose of the braided evaluation `M^∨ ⊗ M ⟶ 𝒪_X`). The module
`M` is *reflexive* when this map is an isomorphism (`Scheme.Modules.IsReflexive`; Stacks, Definition
31.13.1 (0AVU), stated there for an integral scheme and coherent `M`; the same evaluation-map
definition is made here for every `𝒪_X`-module).

Reflexivity is invariant under isomorphism (`Scheme.Modules.IsReflexive.of_iso`). Locally free
modules of finite type are reflexive (`Scheme.Modules.IsReflexive.locallyFree`): `M^∨` is a left
dual of `M`, and the double-dual map of a dualizable object is an isomorphism. In particular the
structure sheaf is reflexive. The dual of a reflexive module is reflexive
(`Scheme.Modules.IsReflexive.dual`): in a symmetric monoidal category the double-dual map of `M^∨`
is a section of the dual of the double-dual map of `M`.

## Main declarations

* `Scheme.Modules.IsReflexive M`: the evaluation map `M ⟶ M^∨∨` is an isomorphism, with the
  isomorphism `Scheme.Modules.IsReflexive.doubleDualIso`;
* `Scheme.Modules.IsReflexive.of_iso`: reflexivity transports along isomorphisms;
* `Scheme.Modules.IsReflexive.locallyFree`: locally free modules of finite type are reflexive;
* `Scheme.Modules.IsReflexive.dual`: the dual of a reflexive module is reflexive;
* `Scheme.Modules.reflexiveHull`: the double dual, which is reflexive when the first dual is;
* `Scheme.Modules.reflexiveHullLift`: a lift into a reflexive module along evaluation,
  unique when the first dual is reflexive (Stacks, Remark 31.13.9 (0EBH)).

## References

* [Stacks Project, Definition 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Remark 31.13.9](https://stacks.math.columbia.edu/tag/0EBH)
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}}

/-- An `𝒪_X`-module `M` is **reflexive** when the evaluation map `M ⟶ M^∨∨` into its double dual
`𝓗om(𝓗om(M, 𝒪_X), 𝒪_X)` is an isomorphism (Stacks, Definition 0AVU). -/
@[stacks 0AVU]
class _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive (M : X.Modules) : Prop where
  isIso_doubleDualMap : IsIso (doubleDualMap M)

attribute [instance] _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.isIso_doubleDualMap

/-- The isomorphism `M ≅ M^∨∨` of a reflexive module with its double dual, given by evaluation. -/
def _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso (M : X.Modules)
    [M.IsReflexive] :
    M ≅ ((ihom ((ihom M).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)) :=
  asIso (doubleDualMap M)

/-- The forward map of `Scheme.Modules.IsReflexive.doubleDualIso` is the evaluation map. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso_hom (M : X.Modules)
    [M.IsReflexive] : (Scheme.Modules.IsReflexive.doubleDualIso M).hom = doubleDualMap M :=
  (rfl)

/-- The inverse of `Scheme.Modules.IsReflexive.doubleDualIso` is the inverse of evaluation. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.doubleDualIso_inv (M : X.Modules)
    [M.IsReflexive] : (Scheme.Modules.IsReflexive.doubleDualIso M).inv = inv (doubleDualMap M) :=
  (rfl)

/-- Reflexivity is invariant under isomorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.of_iso {M N : X.Modules} (e : M ≅ N)
    [M.IsReflexive] : N.IsReflexive :=
  ⟨isIso_doubleDualMap_of_iso e⟩

/-- A locally free `𝒪_X`-module of finite type is reflexive: its dual `𝓗om(M, 𝒪_X)` is a left
dual of `M`, and the double-dual map of a dualizable object is an isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.locallyFree (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] : M.IsReflexive :=
  letI : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M := exactPairingOfIsIsoDualTensorIhom
  ⟨isIso_doubleDualMap_of_exactPairing ((ihom M).obj (𝟙_ X.Modules))⟩

/-- The structure sheaf is reflexive. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.unit :
    (𝟙_ X.Modules).IsReflexive :=
  ⟨inferInstance⟩

/-- The dual `𝓗om(M, 𝒪_X)` of a reflexive module is reflexive: its double-dual map is a section of
the dual of the double-dual map of `M`, which is an isomorphism. -/
instance _root_.AlgebraicGeometry.Scheme.Modules.IsReflexive.dual (M : X.Modules)
    [M.IsReflexive] : ((ihom M).obj (𝟙_ X.Modules)).IsReflexive :=
  ⟨inferInstance⟩

end

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti

noncomputable section

variable {X : Scheme.{u}}

/-- The double dual `F^∨∨` of an `𝒪_X`-module `F`. When `F^∨` is reflexive,
`IsReflexive.dual` makes `F^∨∨` reflexive, and `doubleDualMap F` is the unit of the
reflexive hull. -/
abbrev reflexiveHull (F : X.Modules) : X.Modules :=
  (ihom ((ihom F).obj (𝟙_ X.Modules))).obj (𝟙_ X.Modules)

/-- Lift `F^∨∨ ⟶ G` of `f : F ⟶ G` into a reflexive module `G`, unique when `F^∨` is reflexive
(Stacks, Remark 31.13.9 (0EBH)). -/
@[stacks 0EBH]
def reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) : reflexiveHull F ⟶ G :=
  (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) ≫ (IsReflexive.doubleDualIso G).inv

/-- Composing the lift of `f` with evaluation on the reflexive target gives the double dual of
`f`. -/
@[reassoc]
theorem reflexiveHullLift_comp_doubleDualMap {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) :
    reflexiveHullLift f ≫ doubleDualMap G =
      (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) := by
  rw [reflexiveHullLift, ← IsReflexive.doubleDualIso_hom G, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Precomposing the lift `reflexiveHullLift f : F^∨∨ ⟶ G` with the unit `F ⟶ F^∨∨` recovers
`f`. -/
@[reassoc (attr := simp)]
theorem doubleDualMap_comp_reflexiveHullLift {F G : X.Modules} [G.IsReflexive] (f : F ⟶ G) :
    doubleDualMap F ≫ reflexiveHullLift f = f := by
  rw [reflexiveHullLift, ← Category.assoc, ← doubleDualMap_naturality, Category.assoc,
    ← IsReflexive.doubleDualIso_hom G, Iso.hom_inv_id, Category.comp_id]

/-- Uniqueness of the lift `reflexiveHullLift f` out of the reflexive hull when `F^∨` is
reflexive. -/
theorem reflexiveHullLift_unique {F G : X.Modules} [((ihom F).obj (𝟙_ X.Modules)).IsReflexive]
    [G.IsReflexive] (f : F ⟶ G) (g : reflexiveHull F ⟶ G) (hg : doubleDualMap F ≫ g = f) :
    g = reflexiveHullLift f := by
  have hiso : IsIso ((pre (doubleDualMap F)).app (𝟙_ X.Modules)) :=
    isIso_of_hom_comp_eq_id _ (doubleDualMap_comp_pre_doubleDualMap F)
  have hpre : (pre (doubleDualMap F ≫ g)).app (𝟙_ X.Modules) =
      (pre (doubleDualMap F ≫ reflexiveHullLift f)).app (𝟙_ X.Modules) := by
    rw [hg, doubleDualMap_comp_reflexiveHullLift]
  simp only [pre_map, NatTrans.comp_app] at hpre
  have hdd := congrArg (fun k ↦ (pre k).app (𝟙_ X.Modules))
    ((cancel_mono ((pre (doubleDualMap F)).app (𝟙_ X.Modules))).mp hpre)
  have hnat := doubleDualMap_naturality g
  rw [hdd, ← doubleDualMap_naturality (reflexiveHullLift f)] at hnat
  exact (cancel_mono (doubleDualMap G)).mp hnat

/-- Lifting the unit `F ⟶ F^∨∨` gives the identity of `F^∨∨`. -/
@[simp]
theorem reflexiveHullLift_doubleDualMap (F : X.Modules)
    [((ihom F).obj (𝟙_ X.Modules)).IsReflexive] :
    reflexiveHullLift (doubleDualMap F) = 𝟙 (reflexiveHull F) :=
  (reflexiveHullLift_unique _ _ (Category.comp_id _)).symm

/-- The lift `reflexiveHullLift` is compatible with postcomposition by a morphism of reflexive
modules. -/
theorem reflexiveHullLift_comp {F G H : X.Modules} [G.IsReflexive] [H.IsReflexive]
    (f : F ⟶ G) (g : G ⟶ H) :
    reflexiveHullLift f ≫ g = reflexiveHullLift (f ≫ g) := by
  rw [← cancel_mono (doubleDualMap H), Category.assoc, doubleDualMap_naturality g]
  simp only [reflexiveHullLift_comp_doubleDualMap_assoc, reflexiveHullLift_comp_doubleDualMap,
    pre_map, NatTrans.comp_app]

/-- Reflexivity lifts an isomorphism compatible with two dual maps to the original maps. -/
theorem eq_of_dual_quotient_comp_iso {T : Scheme.{u}} {F A B : T.Modules}
    [IsReflexive A] [IsReflexive B] (r : F ⟶ A) (s : F ⟶ B)
    (j : (ihom A).obj (𝟙_ T.Modules) ≅ (ihom B).obj (𝟙_ T.Modules))
    (hj : j.hom ≫ (pre s).app (𝟙_ T.Modules) = (pre r).app (𝟙_ T.Modules)) :
    ∃ t : A ≅ B, r ≫ t.hom = s := by
  let t := IsReflexive.doubleDualIso A ≪≫ j.ihomCongrLeft.app (𝟙_ T.Modules) ≪≫
    (IsReflexive.doubleDualIso B).symm
  refine ⟨t, (cancel_mono (IsReflexive.doubleDualIso B).hom).mp ?_⟩
  have hj'' : (pre ((pre r).app (𝟙_ T.Modules))).app (𝟙_ T.Modules) ≫
      (pre j.inv).app (𝟙_ T.Modules) = (pre ((pre s).app (𝟙_ T.Modules))).app (𝟙_ T.Modules) := by
    have h : j.inv ≫ (pre r).app (𝟙_ T.Modules) = (pre s).app (𝟙_ T.Modules) := by
      rw [← hj, j.inv_hom_id_assoc]
    rw [← NatTrans.comp_app, ← pre_map, h]
  have hc : t.hom ≫ (IsReflexive.doubleDualIso B).hom =
      doubleDualMap A ≫ (pre j.inv).app (𝟙_ T.Modules) := by
    simp only [t, Iso.trans_hom, Iso.app_hom, Iso.ihomCongrLeft_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [IsReflexive.doubleDualIso_hom]
  rw [Category.assoc, hc, ← Category.assoc, doubleDualMap_naturality r,
    IsReflexive.doubleDualIso_hom, doubleDualMap_naturality s, Category.assoc, hj'']

end

end AlgebraicGeometry.Scheme.Modules
