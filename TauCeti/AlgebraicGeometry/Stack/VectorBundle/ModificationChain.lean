/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Free
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ModificationChain.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.IsoChain
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.Pi
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# The stack of chains of modifications of vector bundles

Let `Y` be a scheme over `S` and let `U₀, …, U_{k-1}` be open subschemes of `Y`. This file defines
the stack `modificationChainStack n U` over `S` which classifies chains `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of
vector bundles of rank `n` on `Y`, where `E_j ⤳ E_{j + 1}` is an isomorphism over `U_j`. Its fibre
over a scheme `T` over `S` is the groupoid of chains of modifications on `T ×_S Y` along the
preimages of the `U_j` (`modificationChainStack.objEquiv`). It is a stack for the fpqc and fppf
topologies, and nothing is assumed about `Y` or the `U_j`.

If `Y` is the product of `S` with a curve and `U_j` is the complement of the graphs of some
`S`-points of the curve, this is the stack of Hecke modifications at these points, see
`TauCeti/AlgebraicGeometry/Stack/VectorBundle/GlobalHecke.lean`.

## Main declarations

* `TauCeti.AlgebraicGeometry.modificationChainStack`: the stack of chains of modifications;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.modificationChainStack.isStack_fppfTopology`: it is a stack;
* `TauCeti.AlgebraicGeometry.modificationChainStack.bundle`: the projection to the `j`-th bundle;
* `TauCeti.AlgebraicGeometry.modificationChainStack.objEquiv`: the fibre over `T` is the groupoid of
  chains of modifications on `T ×_S Y`;
* `TauCeti.AlgebraicGeometry.modificationChainStack.mapObjEquivIso`: base change of points along
  `T' ⟶ T` is pullback of chains along `T' ×_S Y ⟶ T ×_S Y`;
* `TauCeti.AlgebraicGeometry.modificationChainStack.ofChain`: the point over `T` given by a chain;
* `TauCeti.AlgebraicGeometry.modificationChainStack.restrict`: restriction of chains along a
  morphism `Y' ⟶ Y`, which on points is `TauCeti.AlgebraicGeometry.ModificationChain.pullback`
  (`TauCeti.AlgebraicGeometry.modificationChainStack.restrictObjEquivIso`);
* `TauCeti.AlgebraicGeometry.modificationChainStack.trivial`: the trivial chain `𝒪^n = ⋯ = 𝒪^n`;
* `TauCeti.AlgebraicGeometry.modificationChainStack.isEquivalence_bundle_app`: a chain of length
  zero is a vector bundle.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 1.2.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

noncomputable section

variable (n : ℕ) {S : Scheme.{u}} {Y : Over S} {k : ℕ}

open vectorBundleStack

/-- The **stack of chains of modifications** `E₀ ⤳ E₁ ⤳ ⋯ ⤳ E_k` of vector bundles of rank `n` on a
scheme `Y` over `S`, in which `E_j ⤳ E_{j + 1}` is an isomorphism over the open subscheme `U_j`. It
abbreviates the pseudofunctor of chains of objects of `vectorBundleStack n Y` with isomorphisms
between their restrictions to the `U_j`, so the API of `Stack.isoChain` applies. -/
abbrev modificationChainStack (U : Fin k → Y.left.Opens) :
    LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Stack.isoChain.{u + 1, u} fun j ↦ restrictOpens n (U j)

namespace modificationChainStack

variable (U : Fin k → Y.left.Opens)

/-- The fibres of the stack of chains of modifications are groupoids. This is not an instance,
because instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over S)ᵒᵖ) :
    IsGroupoid ((modificationChainStack n U).obj T) :=
  inferInstance

/-- **Chains of modifications form an fpqc stack.** This is not an instance, because instance search
already finds it. -/
theorem isStack_fpqcTopology :
    (modificationChainStack n U).IsStack (Scheme.fpqcTopology.over S) :=
  inferInstance

/-- **Chains of modifications form an fppf stack.** This is not an instance, because instance search
already finds it. -/
theorem isStack_fppfTopology :
    (modificationChainStack n U).IsStack (Scheme.fppfTopology.over S) :=
  inferInstance

/-- The projection of the stack of chains of modifications which sends a chain to its `j`-th
bundle. -/
abbrev bundle (j : Fin (k + 1)) : modificationChainStack n U ⟶ vectorBundleStack n Y :=
  Stack.isoChain.proj.{u + 1, u} _ j

section Restrict

variable {Y' : Over S} (g : Y' ⟶ Y) {U} {U' : Fin k → Y'.left.Opens}

-- The body is exposed because the statement of `stepIso_restrict_app_obj_hom` compares morphisms
-- whose sources and targets involve the bundles of the image of a point.
/-- **Restriction of chains of modifications.** For a morphism `g : Y' ⟶ Y` over `S` and opens
`U'_j ⊆ g⁻¹ U_j`, the morphism of stacks that pulls back the bundles of a chain on `Y` along `g` and
restricts the modifications to the `U'_j`. -/
@[expose]
def restrict (h : ∀ j, U' j ≤ g.left ⁻¹ᵁ U j) :
    modificationChainStack n U ⟶ modificationChainStack n U' :=
  Stack.isoChain.map.{u + 1, u} (Pseudofunctor.mappingRestrict _ g)
    (fun j ↦ Pseudofunctor.mappingRestrict _ (Scheme.overOpensMap g (h j))) fun j ↦
      Pseudofunctor.mappingRestrictIsoOfCommSq _ ⟨Scheme.overOpensMap_comp_overOpensι g (h j)⟩

variable (h : ∀ j, U' j ≤ g.left ⁻¹ᵁ U j) {T : LocallyDiscrete (Over S)ᵒᵖ}

/-- The bundles of the restriction of a chain are the restrictions of its bundles. -/
@[simp]
lemma bundle_app_obj_restrict_app_obj (j : Fin (k + 1)) (z : (modificationChainStack n U).obj T) :
    ((bundle n U' j).app T).toFunctor.obj (((restrict n g h).app T).toFunctor.obj z) =
      ((Pseudofunctor.mappingRestrict _ g).app T).toFunctor.obj
        (((bundle n U j).app T).toFunctor.obj z) := (rfl)

/-- The morphisms of bundles of the restriction of a morphism of chains are the restrictions of its
morphisms of bundles. -/
@[simp]
lemma bundle_app_map_restrict_app_map (j : Fin (k + 1)) {z z' : (modificationChainStack n U).obj T}
    (a : z ⟶ z') :
    ((bundle n U' j).app T).toFunctor.map (((restrict n g h).app T).toFunctor.map a) =
      ((Pseudofunctor.mappingRestrict _ g).app T).toFunctor.map
        (((bundle n U j).app T).toFunctor.map a) := (rfl)

/-- The modifications of the restriction of a chain are the restrictions of its modifications, up to
the comparison of the two restrictions along the square of `Y' ⟶ Y` and the opens. -/
@[simp]
lemma stepIso_restrict_app_obj_hom (z : (modificationChainStack n U).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((restrict n g h).app T).toFunctor.obj z) j).hom =
      ((Pseudofunctor.mappingRestrictIsoOfCommSq (Descent.vectorBundlePseudofunctor n).core
          ⟨Scheme.overOpensMap_comp_overOpensι g (h j)⟩).inv.as.app T).toNatTrans.app
            (((bundle n U j.castSucc).app T).toFunctor.obj z) ≫
        ((Pseudofunctor.mappingRestrict _ (Scheme.overOpensMap g (h j))).app T).toFunctor.map
          (Stack.isoChain.stepIso.{u + 1, u} z j).hom ≫
        ((Pseudofunctor.mappingRestrictIsoOfCommSq (Descent.vectorBundlePseudofunctor n).core
          ⟨Scheme.overOpensMap_comp_overOpensι g (h j)⟩).hom.as.app T).toNatTrans.app
            (((bundle n U j.succ).app T).toFunctor.obj z) :=
  -- `restrict` is by definition the morphism `isoChain.map` in the lemma.
  Stack.isoChain.stepIso_map_app_obj_hom.{u + 1, u} _ _ _ z j

/-- The inverses of the modifications of the restriction of a chain, as in
`stepIso_restrict_app_obj_hom`. -/
@[simp]
lemma stepIso_restrict_app_obj_inv (z : (modificationChainStack n U).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((restrict n g h).app T).toFunctor.obj z) j).inv =
      ((Pseudofunctor.mappingRestrictIsoOfCommSq (Descent.vectorBundlePseudofunctor n).core
          ⟨Scheme.overOpensMap_comp_overOpensι g (h j)⟩).inv.as.app T).toNatTrans.app
            (((bundle n U j.succ).app T).toFunctor.obj z) ≫
        ((Pseudofunctor.mappingRestrict _ (Scheme.overOpensMap g (h j))).app T).toFunctor.map
          (Stack.isoChain.stepIso.{u + 1, u} z j).inv ≫
        ((Pseudofunctor.mappingRestrictIsoOfCommSq (Descent.vectorBundlePseudofunctor n).core
          ⟨Scheme.overOpensMap_comp_overOpensι g (h j)⟩).hom.as.app T).toNatTrans.app
            (((bundle n U j.castSucc).app T).toFunctor.obj z) :=
  -- As for `stepIso_restrict_app_obj_hom`.
  Stack.isoChain.stepIso_map_app_obj_inv.{u + 1, u} _ _ _ z j

end Restrict

section Trivial

-- The body is exposed because the statement of `stepIso_trivial_app_obj_hom` compares morphisms
-- whose sources and targets involve the bundles of the image of a point.
/-- The **trivial chain** `𝒪^n = 𝒪^n = ⋯ = 𝒪^n`, as a point of the stack of chains. -/
@[expose]
def trivial : Stack.terminal ⟶ modificationChainStack n U :=
  Stack.isoChain.lift.{u + 1, u} _ (fun _ ↦ Descent.freeVectorBundlePoint n _) fun _ ↦ Iso.refl _

/-- The bundles of the trivial chain are the free sheaves of rank `n`, as an isomorphism of points
of the stack of vector bundles. -/
def trivialCompBundle (j : Fin (k + 1)) :
    trivial n U ≫ bundle n U j ≅ Descent.freeVectorBundlePoint n _ :=
  Stack.isoChain.liftCompProj.{u + 1, u} _ (fun _ ↦ Descent.freeVectorBundlePoint n _)
    (fun _ ↦ Iso.refl _) j

/-- The isomorphism `trivialCompBundle n U j` is the comparison `Stack.isoChain.liftCompProj` for
the chain of identities that defines `trivial n U`. -/
lemma trivialCompBundle_def (j : Fin (k + 1)) :
    trivialCompBundle n U j =
      Stack.isoChain.liftCompProj.{u + 1, u} _ (fun _ ↦ Descent.freeVectorBundlePoint n _)
        (fun _ ↦ Iso.refl _) j := (rfl)

/-- The components of `trivialCompBundle` are identities. -/
@[simp]
lemma trivialCompBundle_hom_as_app (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (trivialCompBundle n U j).hom.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_hom_as_app.{u + 1, u} _ _ _ j T

/-- The components of the inverse of `trivialCompBundle` are identities. -/
@[simp]
lemma trivialCompBundle_inv_as_app (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (trivialCompBundle n U j).inv.as.app T = 𝟙 _ :=
  Stack.isoChain.liftCompProj_inv_as_app.{u + 1, u} _ _ _ j T

/-- The bundles of the trivial chain are the free sheaves of rank `n`. -/
@[simp]
lemma bundle_app_obj_trivial_app_obj (j : Fin (k + 1)) (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) :
    ((bundle n U j).app T).toFunctor.obj (((trivial n U).app T).toFunctor.obj z) =
      Descent.freeVectorBundle n (((Over.fiberProduct S).obj Y).obj T.as.unop) := (rfl)

/-- The modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivial_app_obj_hom (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivial n U).app T).toFunctor.obj z) j).hom = 𝟙 _ :=
  -- `trivial` is by definition the morphism `isoChain.lift` given by identities.
  Stack.isoChain.stepIso_lift_app_obj_hom.{u + 1, u} _ _ _ T z j

/-- The inverses of the modifications of the trivial chain are identities. -/
@[simp]
lemma stepIso_trivial_app_obj_inv (T : LocallyDiscrete (Over S)ᵒᵖ)
    (z : (Stack.terminal.{u + 1, u} (C := Over S)).obj T) (j : Fin k) :
    (Stack.isoChain.stepIso.{u + 1, u} (((trivial n U).app T).toFunctor.obj z) j).inv = 𝟙 _ :=
  -- As for `stepIso_trivial_app_obj_hom`.
  Stack.isoChain.stepIso_lift_app_obj_inv.{u + 1, u} _ _ _ T z j

end Trivial

section Fibre

variable {n U} {T : Over S}

/-- The `j`-th bundle on `T ×_S Y` of a point of the stack of chains over `T`. -/
abbrev pointBundle (x : (modificationChainStack n U).obj (.mk (op T))) (j : Fin (k + 1)) :
    Core (FixedRank (pullback T.hom Y.hom) n) :=
  (objEquiv n Y T).functor.obj (((bundle n U j).app (.mk (op T))).toFunctor.obj x)

/-- The `j`-th modification of a point of the stack of chains over `T`, as a morphism in the
groupoid of vector bundles on the preimage of `U_j` in `T ×_S Y`. It corresponds to the isomorphism
`Stack.isoChain.stepIso x j` between restrictions of points. -/
def pointModification (x : (modificationChainStack n U).obj (.mk (op T))) (j : Fin k) :
    (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj (pointBundle x j.castSucc) ⟶
      (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj (pointBundle x j.succ) :=
  restrictOpensHomEquiv (U j) _ _ (Stack.isoChain.stepIso x j).hom

/-- The modification `pointModification x j` corresponds to the `j`-th isomorphism of the chain
`x`. -/
lemma pointModification_def (x : (modificationChainStack n U).obj (.mk (op T))) (j : Fin k) :
    pointModification x j =
      restrictOpensHomEquiv (U j) _ _ (Stack.isoChain.stepIso x j).hom := (rfl)

/-- Morphisms between the bundles of two points of the stack of chains commute with the
modifications if and only if they commute with the isomorphisms of the chains. -/
lemma pointModification_comp_eq_iff {x y : (modificationChainStack n U).obj (.mk (op T))}
    (j : Fin k)
    (a : ((bundle n U j.castSucc).app (.mk (op T))).toFunctor.obj x ⟶
      ((bundle n U j.castSucc).app (.mk (op T))).toFunctor.obj y)
    (b : ((bundle n U j.succ).app (.mk (op T))).toFunctor.obj x ⟶
      ((bundle n U j.succ).app (.mk (op T))).toFunctor.obj y) :
    pointModification x j ≫ (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.map
          ((objEquiv n Y T).functor.map b) =
        (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.map
          ((objEquiv n Y T).functor.map a) ≫ pointModification y j ↔
      ((restrictOpens n (U j)).app (.mk (op T))).toFunctor.map a ≫
          (Stack.isoChain.stepIso y j).hom =
        (Stack.isoChain.stepIso x j).hom ≫
          ((restrictOpens n (U j)).app (.mk (op T))).toFunctor.map b := by
  rw [pointModification_def, pointModification_def, ← restrictOpensHomEquiv_naturality_left,
    ← restrictOpensHomEquiv_naturality_right, (restrictOpensHomEquiv _ _ _).injective.eq_iff,
    eq_comm]

/-- The modifications of the point `Stack.isoChain.mk x φ` correspond to the isomorphisms `φ j`. -/
@[simp]
lemma pointModification_mk (x : Fin (k + 1) → (vectorBundleStack n Y).obj (.mk (op T)))
    (φ : ∀ j : Fin k, ((restrictOpens n (U j)).app (.mk (op T))).toFunctor.obj (x j.castSucc) ≅
      ((restrictOpens n (U j)).app (.mk (op T))).toFunctor.obj (x j.succ)) (j : Fin k) :
    pointModification (U := U) (Stack.isoChain.mk x φ) j =
      restrictOpensHomEquiv (U j) (x j.castSucc) (x j.succ) (φ j).hom := by
  rw [pointModification_def]
  -- The bundles of `Stack.isoChain.mk x φ` are the `x j` by definition.
  exact congrArg (fun q ↦ restrictOpensHomEquiv (U j) (x j.castSucc) (x j.succ) (Iso.hom q))
    (Stack.isoChain.stepIso_mk.{u + 1, u} x φ j)

variable (n U T)

/-- The functor sending a point of the stack of chains over `T` to its chain of modifications on
`T ×_S Y`. -/
private def toChain : (modificationChainStack n U).obj (.mk (op T)) ⥤
    Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) where
  obj x := .mk
    { bundle j := (pointBundle x j).of
      modification j := (FixedRank.toFiniteLocallyFree _ n).mapIso (pointModification x j).iso }
  map f := .mk <| ModificationChain.isoMk
    (fun j ↦ (FixedRank.toFiniteLocallyFree _ n).mapIso
      ((objEquiv n Y T).functor.map (((bundle n U j).app _).toFunctor.map f)).iso)
    fun j ↦ (FixedRank.comp_pullback_core_map_eq_iff _ _ _ _ _).mp <|
      (pointModification_comp_eq_iff j _ _).mpr (Stack.isoChain.stepIso_hom_naturality f j)
  -- In the compatibility condition for `map f`, the bundles and modifications of `obj x` are the
  -- sheaves underlying `pointBundle x j` and `pointModification x j` by definition.
  -- The `j`-th component of the image of `f` is the morphism of sheaves underlying the image of `f`
  -- under `bundle n U j` and `objEquiv n Y T`, by definition.
  map_id x := Core.hom_ext <| ModificationChain.hom_ext fun j ↦
    congrArg (fun q ↦ q.iso.hom.hom)
      ((((bundle n U j).app _).toFunctor ⋙ (objEquiv n Y T).functor).map_id x)
  map_comp f g := Core.hom_ext <| ModificationChain.hom_ext fun j ↦
    congrArg (fun q ↦ q.iso.hom.hom)
      ((((bundle n U j).app _).toFunctor ⋙ (objEquiv n Y T).functor).map_comp f g)

private instance : (toChain n U T).Faithful where
  -- As in `toChain`, the components of the image of a morphism are its images by definition.
  map_injective h := Stack.isoChain.obj_hom_ext fun j ↦
    (objEquiv n Y T).functor.map_injective <| Core.hom_ext <|
      ObjectProperty.hom_ext _ (congrArg (fun q ↦ q.iso.hom.app j) h)

private instance : (toChain n U T).Full where
  map_surjective {x y} g := by
    let e (j : Fin (k + 1)) : pointBundle x j ⟶ pointBundle y j :=
      .mk ((ModificationChain.bundleFunctor n _ j).mapIso g.iso)
    obtain ⟨f, hf⟩ := (Stack.isoChain.exists_map_proj_eq_iff fun j ↦
      (objEquiv n Y T).functor.preimage (e j)).mpr fun j ↦ by
        rw [← pointModification_comp_eq_iff, Functor.map_preimage, Functor.map_preimage]
        -- The modifications of `toChain` at a point are the morphisms of sheaves underlying its
        -- `pointModification`s, by definition.
        exact (FixedRank.comp_pullback_core_map_eq_iff _ _ _ _ _).mpr (g.iso.hom.comm j)
    -- As in `toChain`, the components of the image of `f` are its images by definition.
    exact ⟨f, Core.hom_ext <| ModificationChain.hom_ext fun j ↦
      congrArg (fun q ↦ q.iso.hom.hom)
        ((congrArg _ (hf j)).trans (Functor.map_preimage _ (e j)))⟩

variable {n U T}

/-- The `j`-th modification of a chain on `T ×_S Y`, as a morphism in the groupoid of vector bundles
on the preimage of `U_j`. -/
private def coreModification (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin k) :
    (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj
        (.mk (C.bundle j.castSucc)) ⟶
      (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj (.mk (C.bundle j.succ)) :=
  .mk (ObjectProperty.isoMk _ (C.modification j))

/-- The `j`-th bundle of a chain on `T ×_S Y` is the bundle of the corresponding point of
`vectorBundleStack n Y`. -/
private def bundleIso (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin (k + 1)) :
    (objEquiv n Y T).functor.obj ((objEquiv n Y T).inverse.obj (.mk (C.bundle j))) ≅
      .mk (C.bundle j) :=
  (objEquiv n Y T).counitIso.app _

/-- The `j`-th modification of a chain on `T ×_S Y`, transported along `bundleIso` to the bundles of
points of `vectorBundleStack n Y`. -/
private def ofChainHom (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin k) :
    (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj
        ((objEquiv n Y T).functor.obj ((objEquiv n Y T).inverse.obj (.mk (C.bundle j.castSucc)))) ⟶
      (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj
        ((objEquiv n Y T).functor.obj ((objEquiv n Y T).inverse.obj (.mk (C.bundle j.succ)))) :=
  (FixedRank.pullback _).core.map (bundleIso C j.castSucc).hom ≫ coreModification C j ≫
    (FixedRank.pullback _).core.map (bundleIso C j.succ).inv

private lemma ofChainHom_comp (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin k) :
    ofChainHom C j ≫ (FixedRank.pullback _).core.map (bundleIso C j.succ).hom =
      (FixedRank.pullback _).core.map (bundleIso C j.castSucc).hom ≫ coreModification C j := by
  simp [ofChainHom, ← Functor.map_comp]

/-- The point of the stack of chains given by a chain of modifications on `T ×_S Y`. Its bundles are
the points of `vectorBundleStack n Y` corresponding to those of the chain
(`bundle_app_obj_ofChain`), and its modifications are those of the chain
(`pointModification_ofChain_comp`). It is the image of the chain under the inverse of
`modificationChainStack.objEquiv n U T` (`objEquiv_inverse_obj`). -/
def ofChain (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) :
    (modificationChainStack n U).obj (.mk (op T)) :=
  Stack.isoChain.mk (fun j ↦ (objEquiv n Y T).inverse.obj (.mk (C.bundle j)))
    fun j ↦ asIso ((restrictOpensHomEquiv (U j) _ _).symm (ofChainHom C j))

/-- The bundles of `ofChain C` correspond to those of `C`. -/
@[simp]
lemma bundle_app_obj_ofChain (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin (k + 1)) :
    ((bundle n U j).app (.mk (op T))).toFunctor.obj (ofChain C) =
      (objEquiv n Y T).inverse.obj (.mk (C.bundle j)) := (rfl)

/-- The bundles on `T ×_S Y` of the point `ofChain C` are isomorphic to those of `C`, by the counit
of `objEquiv n Y T`. These isomorphisms commute with the modifications
(`pointModification_ofChain_comp`). -/
def pointBundleOfChainIso (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
    (j : Fin (k + 1)) : pointBundle (ofChain C) j ≅ .mk (C.bundle j) :=
  -- By `bundle_app_obj_ofChain`, which holds by definition.
  bundleIso C j

/-- The isomorphism `pointBundleOfChainIso C j` is the component of the counit of `objEquiv n Y T`
at the `j`-th bundle of `C`. -/
lemma pointBundleOfChainIso_hom
    (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (pointBundleOfChainIso C j).hom =
      eqToHom (congrArg (objEquiv n Y T).functor.obj (bundle_app_obj_ofChain C j)) ≫
        (objEquiv n Y T).counitIso.hom.app (.mk (C.bundle j)) :=
  -- By `bundle_app_obj_ofChain`, which holds by definition, the `eqToHom` is an identity.
  (Category.id_comp _).symm

/-- The inverse of `pointBundleOfChainIso C j` is the component of the inverse of the counit of
`objEquiv n Y T` at the `j`-th bundle of `C`. -/
lemma pointBundleOfChainIso_inv
    (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) (j : Fin (k + 1)) :
    (pointBundleOfChainIso C j).inv =
      (objEquiv n Y T).counitIso.inv.app (.mk (C.bundle j)) ≫
        eqToHom (congrArg (objEquiv n Y T).functor.obj (bundle_app_obj_ofChain C j)).symm :=
  -- As for `pointBundleOfChainIso_hom`.
  (Category.comp_id _).symm

/-- Under the isomorphisms `pointBundleOfChainIso C j`, the modifications of the point `ofChain C`
are those of `C`. -/
lemma pointModification_ofChain_comp
    (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) (j : Fin k) :
    (pointModification (ofChain C) j).iso.hom.hom ≫
        (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).map
          (pointBundleOfChainIso C j.succ).hom.iso.hom.hom =
      (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).map
          (pointBundleOfChainIso C j.castSucc).hom.iso.hom.hom ≫ (C.modification j).hom := by
  have h : pointModification (ofChain C) j = ofChainHom C j :=
    (pointModification_mk _ _ j).trans ((restrictOpensHomEquiv (U j) _ _).apply_symm_apply _)
  -- `pointBundleOfChainIso` is `bundleIso`, and `coreModification C j` has the morphism
  -- `(C.modification j).hom` of sheaves underlying it, by definition.
  exact (FixedRank.comp_pullback_core_map_eq_iff _ _ _ _ _).mp
    ((congrArg (· ≫ (FixedRank.pullback _).core.map (bundleIso C j.succ).hom) h).trans
      (ofChainHom_comp C j))

/-- The chain of the point `ofChain C` is isomorphic to `C`, by `pointBundleOfChainIso` on every
bundle. -/
private def toChainObjOfChainIso
    (C : ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) :
    (toChain n U T).obj (ofChain C) ≅ .mk C :=
  Core.isoMk <| ModificationChain.isoMk
    (fun j ↦ (FixedRank.toFiniteLocallyFree _ n).mapIso (pointBundleOfChainIso C j).hom.iso)
    -- The modifications of `toChain` at a point are the morphisms of sheaves underlying its
    -- `pointModification`s, by definition.
    (pointModification_ofChain_comp C)

variable (n U T)

/-- The functor sending a chain of modifications on `T ×_S Y` to the point `ofChain C`. -/
private def ofChainFunctor : Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) ⥤
    (modificationChainStack n U).obj (.mk (op T)) where
  obj C := ofChain C.of
  map {C D} f := (toChain n U T).preimage
    ((toChainObjOfChainIso C.of).hom ≫ f ≫ (toChainObjOfChainIso D.of).inv)
  map_id C := (toChain n U T).map_injective (by simp)
  map_comp f g := (toChain n U T).map_injective (by simp)

/-- **The points of the stack of chains.** The fibre of `modificationChainStack n U` over `T` is the
groupoid of chains of modifications of rank `n` on `T ×_S Y`, along the preimages of the `U_j`. -/
protected def objEquiv : (modificationChainStack n U).obj (.mk (op T)) ≌
    Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) where
  functor := toChain n U T
  inverse := ofChainFunctor n U T
  unitIso := NatIso.ofComponents
    (fun x ↦ (toChain n U T).preimageIso (toChainObjOfChainIso ((toChain n U T).obj x).of).symm)
    fun f ↦ (toChain n U T).map_injective (by simp [ofChainFunctor])
  counitIso := NatIso.ofComponents (fun C ↦ toChainObjOfChainIso C.of)
    fun f ↦ by simp [ofChainFunctor]
  functor_unitIso_comp x :=
    (congrArg (· ≫ _) ((toChain n U T).map_preimage _)).trans (Iso.inv_hom_id _)

variable {n U T}

/-- The bundles of the chain corresponding to a point of the stack. -/
@[simp]
lemma objEquiv_functor_obj_bundle (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).functor.obj x).of.bundle j = (pointBundle x j).of :=
  (rfl)

/-- The modifications of the chain corresponding to a point of the stack. -/
lemma objEquiv_functor_obj_modification_hom
    (x : (modificationChainStack n U).obj (.mk (op T))) (j : Fin k) :
    (((modificationChainStack.objEquiv n U T).functor.obj x).of.modification j).hom =
      eqToHom (by rw [objEquiv_functor_obj_bundle]; rfl) ≫
        (pointModification x j).iso.hom.hom ≫
          eqToHom (by rw [objEquiv_functor_obj_bundle]; rfl) :=
  -- By `objEquiv_functor_obj_bundle`, which holds by definition, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The point of the stack corresponding to a chain `C` is `ofChain C`. -/
@[simp]
lemma objEquiv_inverse_obj
    (C : Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)) :
    (modificationChainStack.objEquiv n U T).inverse.obj C = ofChain C.of := (rfl)

/-- The components of the counit of `modificationChainStack.objEquiv` are the morphisms of vector
bundles `pointBundleOfChainIso C.of j`. -/
lemma objEquiv_counitIso_hom_app_iso_hom_app
    (C : Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)) (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).counitIso.hom.app C).iso.hom.app j =
      eqToHom (by rw [Functor.comp_obj, objEquiv_functor_obj_bundle, objEquiv_inverse_obj]) ≫
        (pointBundleOfChainIso C.of j).hom.iso.hom.hom :=
  -- By `objEquiv_functor_obj_bundle`, which holds by definition, the `eqToHom` is an identity.
  (Category.id_comp _).symm

/-- The components of the inverse of the counit of `modificationChainStack.objEquiv` are the
inverses of those in `objEquiv_counitIso_hom_app_iso_hom_app`. -/
lemma objEquiv_counitIso_inv_app_iso_hom_app
    (C : Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)) (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).counitIso.inv.app C).iso.hom.app j =
      (pointBundleOfChainIso C.of j).inv.iso.hom.hom ≫
        eqToHom (by rw [Functor.comp_obj, objEquiv_functor_obj_bundle, objEquiv_inverse_obj]) :=
  -- As for `objEquiv_counitIso_hom_app_iso_hom_app`.
  (Category.comp_id _).symm

variable (n U T) in
/-- The `j`-th bundle of the chain corresponding to a point of the stack is the vector bundle
corresponding to its image under `bundle n U j`. -/
def objEquivCompBundleIso (j : Fin (k + 1)) :
    (modificationChainStack.objEquiv n U T).functor ⋙ (ModificationChain.bundleFunctor n _ j).core ≅
      ((bundle n U j).app (.mk (op T))).toFunctor ⋙ (objEquiv n Y T).functor :=
  -- Both functors send `x` to `pointBundle x j`, and agree on morphisms, by definition.
  Iso.refl _

@[simp]
lemma objEquivCompBundleIso_hom_app (j : Fin (k + 1))
    (x : (modificationChainStack n U).obj (.mk (op T))) :
    (objEquivCompBundleIso n U T j).hom.app x =
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_bundle x j)) := (rfl)

@[simp]
lemma objEquivCompBundleIso_inv_app (j : Fin (k + 1))
    (x : (modificationChainStack n U).obj (.mk (op T))) :
    (objEquivCompBundleIso n U T j).inv.app x =
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_bundle x j).symm) := (rfl)

/-- The components of the morphism of chains corresponding to a morphism `f` of points of the stack
are the morphisms of vector bundles corresponding to the images of `f` under `bundle n U j`. -/
lemma objEquiv_functor_map_iso_hom_app {x y : (modificationChainStack n U).obj (.mk (op T))}
    (f : x ⟶ y) (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).functor.map f).iso.hom.app j =
      eqToHom (by rw [objEquiv_functor_obj_bundle]) ≫
        ((objEquiv n Y T).functor.map
          (((bundle n U j).app (.mk (op T))).toFunctor.map f)).iso.hom.hom ≫
          eqToHom (by rw [objEquiv_functor_obj_bundle]) :=
  -- As in `objEquiv_functor_obj_modification_hom`, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end Fibre

section RestrictFibre

variable {Y' : Over S} (g : Y' ⟶ Y) {U} {U' : Fin k → Y'.left.Opens}
  (h : ∀ j, U' j ≤ g.left ⁻¹ᵁ U j) (T : Over S)

/-- The comparison of the bundles of the restriction of a chain along `g` with the pullbacks of its
bundles along `T ×_S Y' ⟶ T ×_S Y` commutes with the modifications. -/
private lemma pointModification_restrict_comp (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin k) :
    (pointModification (((restrict n g h).app (.mk (op T))).toFunctor.obj x) j).iso.hom.hom ≫
        (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom Y'.hom ⁻¹ᵁ U' j).ι).map
          ((mappingRestrictObjEquivIso n g T).hom.app
            (((bundle n U j.succ).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom =
      (FiniteLocallyFreeSheaf.pullback (pullback.snd T.hom Y'.hom ⁻¹ᵁ U' j).ι).map
          ((mappingRestrictObjEquivIso n g T).hom.app
            (((bundle n U j.castSucc).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        Scheme.Hom.pullbackOpenHom (((Over.fiberProduct S).map g).app T)
          (preimage_snd_le_preimage_fiberProduct_map_app T g (h j))
          (pointModification x j).iso.hom.hom := by
  rw [pointModification_def, pointModification_def]
  -- The bundles of the restriction are the restrictions of the bundles by definition
  -- (`bundle_app_obj_restrict_app_obj`), so `rw` does not find the terms of the two lemmas.
  exact (congrArg (fun q ↦ (restrictOpensHomEquiv (U' j) _ _ q).iso.hom.hom ≫ _)
    (stepIso_restrict_app_obj_hom n g h x j)).trans
      (restrictOpensHomEquiv_mappingRestrict_iso_hom_hom g (h j) (Stack.isoChain.stepIso x j).hom)

/-- **Restriction of chains is pullback of chains.** On points over `T`, the morphism of stacks
`modificationChainStack.restrict n g h` is the pullback of chains of modifications along
`T ×_S Y' ⟶ T ×_S Y`. -/
def restrictObjEquivIso :
    ((restrict n g h).app (.mk (op T))).toFunctor ⋙
        (modificationChainStack.objEquiv n U' T).functor ≅
      (modificationChainStack.objEquiv n U T).functor ⋙
        (ModificationChain.pullback (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
          (W := fun j ↦ pullback.snd T.hom Y'.hom ⁻¹ᵁ U' j)
          (((Over.fiberProduct S).map g).app T)
          fun j ↦ preimage_snd_le_preimage_fiberProduct_map_app T g (h j)).core :=
  NatIso.ofComponents
    (fun x ↦ Core.isoMk <| ModificationChain.isoMk
      (fun j ↦ (Core.inclusion _ ⋙ FixedRank.toFiniteLocallyFree _ n).mapIso
        ((mappingRestrictObjEquivIso n g T).app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)))
      -- By definition, the modifications of `objEquiv` at a point are the morphisms of sheaves
      -- underlying `pointModification`, and those of a pullback of chains are `pullbackOpenHom`.
      (pointModification_restrict_comp n g h T x))
    -- The `j`-th component of the naturality square is that of `mappingRestrictObjEquivIso` at the
    -- `j`-th component of `f`, by definition.
    fun f ↦ Core.hom_ext <| ModificationChain.hom_ext fun j ↦
      congrArg (fun q ↦ q.iso.hom.hom) ((mappingRestrictObjEquivIso n g T).hom.naturality
        (((bundle n U j).app (.mk (op T))).toFunctor.map f))

/-- On the `j`-th bundle, `restrictObjEquivIso` is the comparison
`vectorBundleStack.mappingRestrictObjEquivIso` for vector bundles. -/
lemma restrictObjEquivIso_hom_app_iso_hom_app (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((restrictObjEquivIso n g h T).hom.app x).iso.hom.app j =
      eqToHom (by rw [Functor.comp_obj, objEquiv_functor_obj_bundle]; rfl) ≫
        ((mappingRestrictObjEquivIso n g T).hom.app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        eqToHom (by
          exact (congrArg (fun E ↦ ((FixedRank.pullback _).obj E).obj)
            (objEquiv_functor_obj_bundle x j)).symm) :=
  -- By `objEquiv_functor_obj_bundle`, which holds by definition, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the `j`-th bundle, the inverse of `restrictObjEquivIso` is the inverse comparison
`vectorBundleStack.mappingRestrictObjEquivIso` for vector bundles. -/
lemma restrictObjEquivIso_inv_app_iso_hom_app (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((restrictObjEquivIso n g h T).inv.app x).iso.hom.app j =
      eqToHom (by
          exact congrArg (fun E ↦ ((FixedRank.pullback _).obj E).obj)
            (objEquiv_functor_obj_bundle x j)) ≫
        ((mappingRestrictObjEquivIso n g T).inv.app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        eqToHom (by symm; rw [Functor.comp_obj, objEquiv_functor_obj_bundle]; rfl) :=
  -- As for `restrictObjEquivIso_hom_app_iso_hom_app`.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end RestrictFibre

section MapFibre

variable {T T' : Over S} (g : T' ⟶ T)

/-- The comparison of the bundles of the base change of a point along `g` with the pullbacks of its
bundles along `T' ×_S Y ⟶ T ×_S Y` commutes with the modifications. -/
private lemma pointModification_map_comp (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin k) :
    (pointModification (((modificationChainStack n U).map g.op.toLoc).toFunctor.obj x)
          j).iso.hom.hom ≫
        (FiniteLocallyFreeSheaf.pullback (pullback.snd T'.hom Y.hom ⁻¹ᵁ U j).ι).map
          ((mapObjEquivIso n Y g).hom.app
            (((bundle n U j.succ).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom =
      (FiniteLocallyFreeSheaf.pullback (pullback.snd T'.hom Y.hom ⁻¹ᵁ U j).ι).map
          ((mapObjEquivIso n Y g).hom.app
            (((bundle n U j.castSucc).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        Scheme.Hom.pullbackOpenHom (((Over.fiberProduct S).obj Y).map g)
          (preimage_snd_eq_preimage_fiberProduct_obj_map Y g (U j)).le
          (pointModification x j).iso.hom.hom := by
  rw [pointModification_def, pointModification_def]
  -- The bundles of the base change are the base changes of the bundles by definition
  -- (`Stack.isoChain.proj_app_obj_map_obj`), so `rw` does not find the terms of the two lemmas.
  exact (congrArg (fun q ↦ (restrictOpensHomEquiv (U j) _ _ q).iso.hom.hom ≫ _)
    (Stack.isoChain.stepIso_map_obj_hom.{u + 1, u} g.op.toLoc x j)).trans
      (restrictOpensHomEquiv_map_iso_hom_hom (U j) g (Stack.isoChain.stepIso x j).hom)

/-- **Base change of points is pullback of chains.** Base change of the points of the stack of
chains along `g : T' ⟶ T` is the pullback of chains of modifications along
`T' ×_S Y ⟶ T ×_S Y`. -/
def mapObjEquivIso :
    ((modificationChainStack n U).map g.op.toLoc).toFunctor ⋙
        (modificationChainStack.objEquiv n U T').functor ≅
      (modificationChainStack.objEquiv n U T).functor ⋙
        (ModificationChain.pullback (U := fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j)
          (W := fun j ↦ pullback.snd T'.hom Y.hom ⁻¹ᵁ U j)
          (((Over.fiberProduct S).obj Y).map g)
          fun j ↦ (preimage_snd_eq_preimage_fiberProduct_obj_map Y g (U j)).le).core :=
  NatIso.ofComponents
    (fun x ↦ Core.isoMk <| ModificationChain.isoMk
      (fun j ↦ (Core.inclusion _ ⋙ FixedRank.toFiniteLocallyFree _ n).mapIso
        ((vectorBundleStack.mapObjEquivIso n Y g).app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)))
      -- As in `restrictObjEquivIso`, by the definitions of `objEquiv` and of pullback of chains.
      (pointModification_map_comp n U g x))
    -- The `j`-th component of the naturality square is that of `vectorBundleStack.mapObjEquivIso`
    -- at the `j`-th component of `f`, by definition.
    fun f ↦ Core.hom_ext <| ModificationChain.hom_ext fun j ↦
      congrArg (fun q ↦ q.iso.hom.hom) ((vectorBundleStack.mapObjEquivIso n Y g).hom.naturality
        (((bundle n U j).app (.mk (op T))).toFunctor.map f))

variable {U}

/-- On the `j`-th bundle, `modificationChainStack.mapObjEquivIso` is the comparison
`vectorBundleStack.mapObjEquivIso` for vector bundles. -/
lemma mapObjEquivIso_hom_app_iso_hom_app (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((mapObjEquivIso n U g).hom.app x).iso.hom.app j =
      eqToHom (by rw [Functor.comp_obj, objEquiv_functor_obj_bundle]; rfl) ≫
        ((vectorBundleStack.mapObjEquivIso n Y g).hom.app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        eqToHom (by
          exact (congrArg (fun E ↦ ((FixedRank.pullback _).obj E).obj)
            (objEquiv_functor_obj_bundle x j)).symm) :=
  -- By `objEquiv_functor_obj_bundle`, which holds by definition, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On the `j`-th bundle, the inverse of `modificationChainStack.mapObjEquivIso` is the inverse
comparison `vectorBundleStack.mapObjEquivIso` for vector bundles. -/
lemma mapObjEquivIso_inv_app_iso_hom_app (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((mapObjEquivIso n U g).inv.app x).iso.hom.app j =
      eqToHom (by
          exact congrArg (fun E ↦ ((FixedRank.pullback _).obj E).obj)
            (objEquiv_functor_obj_bundle x j)) ≫
        ((vectorBundleStack.mapObjEquivIso n Y g).inv.app
          (((bundle n U j).app (.mk (op T))).toFunctor.obj x)).iso.hom.hom ≫
        eqToHom (by symm; rw [Functor.comp_obj, objEquiv_functor_obj_bundle]; rfl) :=
  -- As for `mapObjEquivIso_hom_app_iso_hom_app`.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end MapFibre

/-- **A chain of length zero is a vector bundle.** -/
theorem isEquivalence_bundle_app (U : Fin 0 → Y.left.Opens) (j : Fin 1)
    (T : LocallyDiscrete (Over S)ᵒᵖ) : ((bundle n U j).app T).toFunctor.IsEquivalence :=
  Stack.isoChain.isEquivalence_proj_app _ j

end modificationChainStack

end

end TauCeti.AlgebraicGeometry
