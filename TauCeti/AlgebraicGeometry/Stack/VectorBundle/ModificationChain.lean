/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
private lemma pointModification_comp_eq_iff {x y : (modificationChainStack n U).obj (.mk (op T))}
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

/-- Points `x_j` of the stack of vector bundles, with isomorphisms `t_j` between the restrictions of
the corresponding vector bundles to the preimages of the `U_j`, come from a point of the stack of
chains. -/
private lemma exists_pointModification_mk_eq
    (x : Fin (k + 1) → (vectorBundleStack n Y).obj (.mk (op T)))
    (t : ∀ j : Fin k, (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj
        ((objEquiv n Y T).functor.obj (x j.castSucc)) ⟶
      (FixedRank.pullback (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core.obj
        ((objEquiv n Y T).functor.obj (x j.succ))) :
    ∃ φ, ∀ j, pointModification (U := U) (Stack.isoChain.mk x φ) j = t j := by
  let φ (j : Fin k) := asIso ((restrictOpensHomEquiv (U j) (x j.castSucc) (x j.succ)).symm (t j))
  have hφ (j : Fin k) : restrictOpensHomEquiv (U j) (x j.castSucc) (x j.succ) (φ j).hom = t j :=
    Equiv.apply_symm_apply _ _
  refine ⟨φ, fun j ↦ Eq.trans ?_ (hφ j)⟩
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
      (pointModification_comp_eq_iff j _ _).mpr
        ((Stack.isoChain.exists_map_proj_eq_iff _).mp ⟨f, fun _ ↦ rfl⟩ j)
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

private instance : (toChain n U T).EssSurj where
  mem_essImage C := by
    let E := objEquiv n Y T
    let P (j : Fin k) := (FixedRank.pullback (r := n) (pullback.snd T.hom Y.hom ⁻¹ᵁ U j).ι).core
    let c (j : Fin (k + 1)) : E.functor.obj (E.inverse.obj (.mk (C.of.bundle j))) ≅
      .mk (C.of.bundle j) := E.counitIso.app _
    let m (j : Fin k) : (P j).obj (.mk (C.of.bundle j.castSucc)) ⟶
        (P j).obj (.mk (C.of.bundle j.succ)) :=
      .mk (ObjectProperty.isoMk _ (C.of.modification j))
    -- The point of the stack whose bundles are the images of those of `C` under the inverse of `E`,
    -- with the modifications of `C` transported along the counit.
    obtain ⟨φ, hφ⟩ := exists_pointModification_mk_eq
      (fun j ↦ E.inverse.obj (.mk (C.of.bundle j)))
      fun j ↦ (P j).map (c j.castSucc).hom ≫ m j ≫ (P j).map (c j.succ).inv
    have h (j : Fin k) : ((P j).map (c j.castSucc).hom ≫ m j ≫ (P j).map (c j.succ).inv) ≫
        (P j).map (c j.succ).hom = (P j).map (c j.castSucc).hom ≫ m j := by
      simp [← Functor.map_comp]
    -- The bundles of `toChain` at `Stack.isoChain.mk _ φ` are the images of the chosen points under
    -- `E.functor`, and its modifications are the morphisms of sheaves underlying
    -- `pointModification`, by definition. So the compatibility condition is the equation of
    -- sheaves in `h'`.
    refine ⟨Stack.isoChain.mk _ φ, ⟨Core.isoMk (ModificationChain.isoMk
      (fun j ↦ (FixedRank.toFiniteLocallyFree _ n).mapIso (c j).hom.iso) fun j ↦ ?_)⟩⟩
    have h' := (congrArg (· ≫ (P j).map (c j.succ).hom) (hφ j)).trans (h j)
    exact (FixedRank.comp_pullback_core_map_eq_iff _ _ _ _ _).mp h'

private instance : (toChain n U T).IsEquivalence where

/-- **The points of the stack of chains.** The fibre of `modificationChainStack n U` over `T` is the
groupoid of chains of modifications of rank `n` on `T ×_S Y`, along the preimages of the `U_j`. -/
protected def objEquiv : (modificationChainStack n U).obj (.mk (op T)) ≌
    Core (ModificationChain n fun j ↦ pullback.snd T.hom Y.hom ⁻¹ᵁ U j) :=
  (toChain n U T).asEquivalence

variable {n U T}

/-- The bundles of the chain corresponding to a point of the stack. -/
@[simp]
lemma objEquiv_functor_obj_of_bundle (x : (modificationChainStack n U).obj (.mk (op T)))
    (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).functor.obj x).of.bundle j = (pointBundle x j).of :=
  (rfl)

/-- The modifications of the chain corresponding to a point of the stack. -/
lemma objEquiv_functor_obj_of_modification_hom
    (x : (modificationChainStack n U).obj (.mk (op T))) (j : Fin k) :
    (((modificationChainStack.objEquiv n U T).functor.obj x).of.modification j).hom =
      eqToHom (by rw [objEquiv_functor_obj_of_bundle]; rfl) ≫
        (pointModification x j).iso.hom.hom ≫
          eqToHom (by rw [objEquiv_functor_obj_of_bundle]; rfl) :=
  -- By `objEquiv_functor_obj_of_bundle`, which holds by definition, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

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
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_of_bundle x j)) := (rfl)

@[simp]
lemma objEquivCompBundleIso_inv_app (j : Fin (k + 1))
    (x : (modificationChainStack n U).obj (.mk (op T))) :
    (objEquivCompBundleIso n U T j).inv.app x =
      eqToHom (congrArg Core.mk (objEquiv_functor_obj_of_bundle x j).symm) := (rfl)

/-- The components of the morphism of chains corresponding to a morphism `f` of points of the stack
are the morphisms of vector bundles corresponding to the images of `f` under `bundle n U j`. -/
lemma objEquiv_functor_map_iso_hom_app {x y : (modificationChainStack n U).obj (.mk (op T))}
    (f : x ⟶ y) (j : Fin (k + 1)) :
    ((modificationChainStack.objEquiv n U T).functor.map f).iso.hom.app j =
      eqToHom (by rw [objEquiv_functor_obj_of_bundle]) ≫
        ((objEquiv n Y T).functor.map
          (((bundle n U j).app (.mk (op T))).toFunctor.map f)).iso.hom.hom ≫
          eqToHom (by rw [objEquiv_functor_obj_of_bundle]) :=
  -- As in `objEquiv_functor_obj_of_modification_hom`, both `eqToHom` are identities.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

end Fibre

/-- **A chain of length zero is a vector bundle.** -/
theorem isEquivalence_bundle_app (U : Fin 0 → Y.left.Opens) (j : Fin 1)
    (T : LocallyDiscrete (Over S)ᵒᵖ) : ((bundle n U j).app T).toFunctor.IsEquivalence :=
  Stack.isoChain.isEquivalence_proj_app _ j

end modificationChainStack

end

end TauCeti.AlgebraicGeometry
