/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Free
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.WithLevel
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
public import TauCeti.CategoryTheory.Sites.Descent.Mapping.Framed
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
import TauCeti.CategoryTheory.Sites.Descent.Core

/-!
# Vector bundles with full level structure

Let `i : N ⟶ X` be a morphism of schemes over `B`, for instance the inclusion of a finite closed
subscheme of a curve `X` over a field `B`. The pseudofunctor
`TauCeti.AlgebraicGeometry.vectorBundleLevelStack n i` sends a scheme `T` over `B` to the groupoid
of vector bundles `E` of rank `n` on `T ×_B X` with a full level structure along `N`: a
trivialization `E|_{T ×_B N} ≅ 𝒪^n`. It is usually denoted `Bun_{n,N}`, and it is a stack in
groupoids for the fpqc and fppf topologies. Nothing is assumed about `i` for this.

The group `GL_n(Γ(T ×_B N, 𝒪))` of points over `T` of the Weil restriction of `GL_n` from `N` to `B`
acts by changing the trivialization, compatibly with base change in `T`. The action is simply
transitive on the trivializations of a fixed bundle. If `N` is finite over `B`, then every vector
bundle on `T ×_B X` has a level structure along `N` Zariski locally on `T`. Together these say that
forgetting the level structure is a torsor under the Weil restriction. The representability of the
Weil restriction, and of the morphism forgetting the level structure, is not treated here.

## Main declarations

* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack n i`: the stack of vector bundles of rank `n` on
  `X` with full level structure along `i : N ⟶ X`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isStack_fpqcTopology`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isStack_fppfTopology`: it is a stack;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.mk`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.trivialization`: a point over `T` is a vector
  bundle on `T ×_B X` with a trivialization of its restriction to `T ×_B N`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isoMk`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.exists_map_eq_iff`: morphisms of bundles with
  level structure are morphisms of bundles compatible with the trivializations;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.forget`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.restrict`: forget the level structure, or
  restrict it along `N' ⟶ N`, functorially up to the isomorphisms
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.restrictId` and
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.restrictComp`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.trivialization_map_obj_hom`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.trivialization_restrict_app_obj_hom`: the
  trivializations of a base change along `T' ⟶ T`, and of a restriction along `N' ⟶ N`, are
  pullbacks;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.levelGroupMulEquiv`: the group acting on level
  structures over `T` is `GL_n(Γ(T ×_B N, 𝒪))`, compatibly with base change
  (`TauCeti.AlgebraicGeometry.vectorBundleLevelStack.mappingConstAutMap_levelGroupMulEquiv`), and
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.trivialization_smul` computes the action;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.map_obj_smul`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.restrict_app_obj_smul`: base change along
  `T' ⟶ T` and restriction along `N' ⟶ N` are equivariant for the pullback of matrices;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.existsUnique_smul_iso`: the action is simply
  transitive on the level structures of a fixed bundle;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isLocallyEssSurj_forget`: for `N` finite over
  `B`, level structures exist Zariski locally on `T`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isEquivalence_forget_app`: if `T ×_B N` is
  empty, for instance for `N = ∅`, there is nothing to choose, and forgetting the level structure is
  an equivalence over `T`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.objEquiv`: the fibre over `T` is the groupoid of
  vector bundles with level structure on `T ×_B X`, and
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.objEquivOfIsIso`: the points over `B` are the
  vector bundles with level structure on `X`.

## References

* Vincent Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §1, (1.1), p. 41 and §2, Definition 2.1, p. 52 (page numbers of
  [arXiv:1209.5352v10](https://arxiv.org/abs/1209.5352v10)), for bundles with a trivialization along
  a finite subscheme of a curve, and the action of the Weil restriction on the trivializations.
-/

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf

universe u

variable (n : ℕ) {B : Scheme.{u}} {N X : Over B} (i : N ⟶ X)

/-- The stack `Bun_{n,N}` of vector bundles of rank `n` on `X` with full level structure along
`i : N ⟶ X`. Its fibre over a scheme `T` over `B` is the groupoid of vector bundles of rank `n` on
`T ×_B X` with a trivialization of their restriction to `T ×_B N`. It abbreviates a stack of framed
objects, so the API of `CategoryTheory.Pseudofunctor.framedMapping` applies. -/
noncomputable abbrev vectorBundleLevelStack : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  Pseudofunctor.framedMapping.{u, u, u + 1, u + 1} (Descent.vectorBundlePseudofunctor n).core i
    (Descent.freeVectorBundle n N.left)

namespace vectorBundleLevelStack

/-- The fibres of the stack of vector bundles with level structure are groupoids. This is not an
instance, because instance search already finds it. -/
theorem isGroupoid_obj (T : LocallyDiscrete (Over B)ᵒᵖ) :
    IsGroupoid ((vectorBundleLevelStack n i).obj T) :=
  inferInstance

/-- **Vector bundles with full level structure form an fpqc stack over `B`.** This is not an
instance, because instance search already finds it. -/
theorem isStack_fpqcTopology :
    (vectorBundleLevelStack n i).IsStack (Scheme.fpqcTopology.over B) :=
  inferInstance

/-- **Vector bundles with full level structure form an fppf stack over `B`.** This is not an
instance, because instance search already finds it. -/
theorem isStack_fppfTopology :
    (vectorBundleLevelStack n i).IsStack (Scheme.fppfTopology.over B) :=
  inferInstance

/-- Forget the level structure. -/
noncomputable abbrev forget : vectorBundleLevelStack n i ⟶ vectorBundleStack n X :=
  Pseudofunctor.framedMappingForget.{u, u, u + 1, u + 1}
    (Descent.vectorBundlePseudofunctor n).core i (Descent.freeVectorBundle n N.left)

/-- Restrict a level structure along `i : N ⟶ X` to a level structure along `k = j ≫ i : N' ⟶ X`,
for instance for closed subschemes `N' ⊆ N` of `X`. The underlying bundle does not change
(`CategoryTheory.Pseudofunctor.framedMappingForget_app_obj_framedMappingRestrict`). -/
noncomputable abbrev restrict {N' : Over B} (j : N' ⟶ N) (k : N' ⟶ X) (h : j ≫ i = k) :
    vectorBundleLevelStack n i ⟶ vectorBundleLevelStack n k :=
  Pseudofunctor.framedMappingRestrict.{u, u, u + 1, u + 1}
    (Descent.vectorBundlePseudofunctor n).core i j k h (Descent.mapFreeVectorBundleIso n j.left)

/-- **Restriction of level structures along the identity** is isomorphic to the identity. It is the
identity on underlying bundles
(`CategoryTheory.Pseudofunctor.framedMappingForget_app_map_framedMappingRestrictId_hom`). -/
noncomputable abbrev restrictId :
    restrict n i (𝟙 N) i (Category.id_comp i) ≅ 𝟙 (vectorBundleLevelStack n i) :=
  Pseudofunctor.framedMappingRestrictId.{u, u, u + 1, u + 1}
    (Descent.vectorBundlePseudofunctor n).core i _
      (Descent.mapFreeVectorBundleIso_id_hom n (𝟙 N : N ⟶ N).left rfl)

/-- **Restriction of level structures along a composite** `j' ≫ j = l` is isomorphic to restriction
along `j` followed by restriction along `j'`, for instance for closed subschemes
`N'' ⊆ N' ⊆ N` of `X`. It is the identity on underlying bundles
(`CategoryTheory.Pseudofunctor.framedMappingForget_app_map_framedMappingRestrictComp_hom`). -/
noncomputable abbrev restrictComp {N' N'' : Over B} (j : N' ⟶ N) (k : N' ⟶ X) (h : j ≫ i = k)
    (j' : N'' ⟶ N') (l : N'' ⟶ N) (hl : j' ≫ j = l) (k' : N'' ⟶ X) (h' : j' ≫ k = k') :
    restrict n i l k' (by rw [← hl, Category.assoc, h, h']) ≅
      restrict n i j k h ≫ restrict n k j' k' h' :=
  Pseudofunctor.framedMappingRestrictComp.{u, u, u + 1, u + 1}
    (Descent.vectorBundlePseudofunctor n).core i j k h _ j' l hl k' h' _ _
      (Descent.mapFreeVectorBundleIso_comp n j'.left j.left l.left (by rw [← hl]; rfl)).symm

section Trivialization

variable (N) in
/-- The trivial bundle of rank `n` on `T ×_B N`, as the pullback of the trivial bundle on `N`. -/
noncomputable abbrev trivialBundle (T : Over B) : (vectorBundleStack n N).obj (.mk (op T)) :=
  Pseudofunctor.mappingConst (Descent.vectorBundlePseudofunctor n).core N
    (Descent.freeVectorBundle n N.left) (.mk (op T))

variable (N) in
/-- The sheaf corresponding to `trivialBundle n N T` is the free sheaf of rank `n` on `T ×_B N`. -/
noncomputable def objEquivTrivialBundleIso (T : Over B) :
    (vectorBundleStack.objEquiv n N T).functor.obj (trivialBundle n N T) ≅
      ⟨FixedRank.free (pullback T.hom N.hom) n⟩ :=
  (vectorBundleStack.objEquiv n N T).functor.mapIso
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T))

variable (N) in
/-- The identification `objEquivTrivialBundleIso` is the image under the fibre equivalence of the
identification `Descent.mapFreeVectorBundleIso` of the pullback of the trivial bundle along
`T ×_B N ⟶ N`. -/
lemma objEquivTrivialBundleIso_hom (T : Over B) :
    (objEquivTrivialBundleIso n N T).hom = (vectorBundleStack.objEquiv n N T).functor.map
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom :=
  (rfl)

variable (N) in
/-- The inverse of `objEquivTrivialBundleIso` is the image under the fibre equivalence of the
inverse of `Descent.mapFreeVectorBundleIso`. -/
lemma objEquivTrivialBundleIso_inv (T : Over B) :
    (objEquivTrivialBundleIso n N T).inv = (vectorBundleStack.objEquiv n N T).functor.map
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).inv :=
  (rfl)

variable (N) in
/-- On underlying modules, `objEquivTrivialBundleIso` is Mathlib's identification of the pullback of
a free sheaf along `T ×_B N ⟶ N`. -/
@[simp]
lemma objEquivTrivialBundleIso_hom_iso_hom_hom_hom (T : Over B) :
    (objEquivTrivialBundleIso n N T).hom.iso.hom.hom.hom = (SheafOfModules.pullbackObjFreeIso
      (Over.fiberProductSnd N T).toRingCatSheafHom (ULift.{u} (Fin n))).hom :=
  (vectorBundleStack.objEquiv_functor_map_iso_hom_hom_hom n N T _).trans
    (Descent.mapFreeVectorBundleIso_hom_iso_hom_hom_hom n _)

variable (N) in
/-- On underlying modules, the inverse of `objEquivTrivialBundleIso` is the inverse of Mathlib's
identification of the pullback of a free sheaf along `T ×_B N ⟶ N`. -/
@[simp]
lemma objEquivTrivialBundleIso_inv_iso_hom_hom_hom (T : Over B) :
    (objEquivTrivialBundleIso n N T).inv.iso.hom.hom.hom = (SheafOfModules.pullbackObjFreeIso
      (Over.fiberProductSnd N T).toRingCatSheafHom (ULift.{u} (Fin n))).inv :=
  (vectorBundleStack.objEquiv_functor_map_iso_hom_hom_hom n N T _).trans
    (Descent.mapFreeVectorBundleIso_inv_iso_hom_hom_hom n _)

variable (N) in
/-- The identifications of the pullbacks of the trivial bundle along `T ×_B N ⟶ N` are compatible
with base change along `g : T' ⟶ T`. -/
@[reassoc]
lemma mappingConstIso_hom_comp_mapFreeVectorBundleIso {T T' : Over B} (g : T' ⟶ T) :
    (Pseudofunctor.mappingConstIso (Descent.vectorBundlePseudofunctor n).core N
        (Descent.freeVectorBundle n N.left) g.op.toLoc).hom ≫
      ((vectorBundleStack n N).map g.op.toLoc).toFunctor.map
        (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom ≫
          (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).obj N).map g)).hom =
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T')).hom := by
  rw [Pseudofunctor.mappingConstIso_hom]
  -- The pullback functors of `vectorBundleStack n N` are those of the core of the pseudofunctor of
  -- vector bundles only by definition, so `rw` does not find the left side of the lemma.
  exact Descent.mapFreeVectorBundleIso_comp n _ _ _
    (Over.fiberProduct_obj_map_comp_fiberProductSnd N g)

/-- The identifications of the pullbacks of the trivial bundle along `T ×_B N ⟶ N` are compatible
with restriction along `j : N' ⟶ N`. -/
@[reassoc]
lemma mappingConstRestrictIso_hom_comp_mapFreeVectorBundleIso {N' : Over B} (j : N' ⟶ N)
    (T : Over B) :
    (Pseudofunctor.mappingConstRestrictIso (Descent.vectorBundlePseudofunctor n).core j
        (Descent.mapFreeVectorBundleIso n j.left) (.mk (op T))).hom ≫
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N' T)).hom =
    ((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core j).app
        (.mk (op T))).toFunctor.map
          (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom ≫
      (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).map j).app T)).hom := by
  rw [Pseudofunctor.mappingConstRestrictIso_hom]
  -- The functor of `mappingRestrict` over `T` is a pullback functor of the core of the
  -- pseudofunctor of vector bundles only by definition, so `rw` does not find the left side.
  exact (Category.assoc _ _ _).trans
    (Descent.isoMapOfCommSq_hom_comp_mapFreeVectorBundleIso n _ _ _ _
      (Over.fiberProduct_map_app_comp_fiberProductSnd j T))

/-- A bundle on `T ×_B N` is isomorphic to `trivialBundle n N T` exactly when the corresponding
sheaf is free of rank `n`. -/
theorem nonempty_iso_trivialBundle_iff {T : Over B}
    (F : (vectorBundleStack n N).obj (.mk (op T))) :
    Nonempty (F ≅ trivialBundle n N T) ↔
      Nonempty (((vectorBundleStack.objEquiv n N T).functor.obj F).of ≅
        FixedRank.free (pullback T.hom N.hom) n) :=
  ⟨fun ⟨φ⟩ ↦ ⟨((vectorBundleStack.objEquiv n N T).functor.mapIso φ ≪≫
      objEquivTrivialBundleIso n N T).hom.iso⟩,
    fun ⟨φ⟩ ↦ ⟨(vectorBundleStack.objEquiv n N T).functor.preimageIso
      (Core.isoMk φ ≪≫ (objEquivTrivialBundleIso n N T).symm)⟩⟩

variable {n i} {T : Over B}

variable (i) in
/-- Framings of a point `E` of `vectorBundleStack n X` over `T` are trivializations of the pullback
of the corresponding sheaf along `T ×_B N ⟶ T ×_B X`. -/
noncomputable def framingEquiv (E : (vectorBundleStack n X).obj (.mk (op T))) :
    (((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
        (.mk (op T))).toFunctor.obj E ≅ trivialBundle n N T) ≃
      ((FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
        ((vectorBundleStack.objEquiv n X T).functor.obj E).of ≅
          FixedRank.free (pullback T.hom N.hom) n) :=
  (vectorBundleStack.objEquiv n N T).fullyFaithfulFunctor.isoEquiv.trans <|
    (((vectorBundleStack.mappingRestrictObjEquivIso n i T).app E).isoCongr
      (objEquivTrivialBundleIso n N T)).trans
      { toFun φ := φ.hom.iso
        invFun φ := Core.isoMk φ
        left_inv _ := Iso.ext rfl
        right_inv _ := rfl }

/-- The trivialization corresponding to a framing `φ` is `φ`, read on sheaves through the
identifications of the restriction of `E` and of the trivial bundle. This is not a `simp` lemma,
because it would hide `framingEquiv` from `Equiv.symm_apply_apply`. -/
lemma framingEquiv_apply (E : (vectorBundleStack n X).obj (.mk (op T)))
    (φ : ((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
      (.mk (op T))).toFunctor.obj E ≅ trivialBundle n N T) :
    framingEquiv i E φ = (((vectorBundleStack.mappingRestrictObjEquivIso n i T).app E).symm ≪≫
      (vectorBundleStack.objEquiv n N T).functor.mapIso φ ≪≫
        objEquivTrivialBundleIso n N T).hom.iso :=
  (rfl)

/-- The framing corresponding to a trivialization `φ` of the restriction of `E`. This is not a
`simp` lemma, because it would hide the inverse from `Equiv.apply_symm_apply`. -/
lemma framingEquiv_symm_apply (E : (vectorBundleStack n X).obj (.mk (op T)))
    (φ : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
      ((vectorBundleStack.objEquiv n X T).functor.obj E).of ≅
        FixedRank.free (pullback T.hom N.hom) n) :
    (framingEquiv i E).symm φ = (vectorBundleStack.objEquiv n N T).fullyFaithfulFunctor.preimageIso
      ((vectorBundleStack.mappingRestrictObjEquivIso n i T).app E ≪≫ Core.isoMk φ ≪≫
        (objEquivTrivialBundleIso n N T).symm) :=
  (rfl)

-- Exposed so that the bundle underlying `mk E φ` is `E` by definition, which the statement of
-- `trivialization_mk` uses.
/-- The vector bundle `E` on `T ×_B X` with the level structure given by a trivialization `φ` of its
restriction to `T ×_B N`. -/
@[expose]
noncomputable def mk (E : (vectorBundleStack n X).obj (.mk (op T)))
    (φ : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
      ((vectorBundleStack.objEquiv n X T).functor.obj E).of ≅
        FixedRank.free (pullback T.hom N.hom) n) :
    (vectorBundleLevelStack n i).obj (.mk (op T)) :=
  Pseudofunctor.framedMapping.mk E ((framingEquiv i E).symm φ)

/-- The trivialization along `T ×_B N` of a vector bundle with level structure. -/
noncomputable def trivialization (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
      ((vectorBundleStack.objEquiv n X T).functor.obj
        (((forget n i).app (.mk (op T))).toFunctor.obj x)).of ≅
          FixedRank.free (pullback T.hom N.hom) n :=
  framingEquiv i _ (Pseudofunctor.framedMapping.framing x)

/-- The trivialization of a point is the one corresponding to its framing. -/
lemma trivialization_eq (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    trivialization x = framingEquiv i _ (Pseudofunctor.framedMapping.framing x) :=
  (rfl)

/-- The bundle underlying `mk E φ` is `E`. -/
@[simp]
lemma forget_app_obj_mk (E : (vectorBundleStack n X).obj (.mk (op T)))
    (φ : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
      ((vectorBundleStack.objEquiv n X T).functor.obj E).of ≅
        FixedRank.free (pullback T.hom N.hom) n) :
    ((forget n i).app (.mk (op T))).toFunctor.obj (mk E φ) = E :=
  (rfl)

/-- The trivialization of `mk E φ` is `φ`. -/
@[simp]
lemma trivialization_mk (E : (vectorBundleStack n X).obj (.mk (op T)))
    (φ : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).obj
      ((vectorBundleStack.objEquiv n X T).functor.obj E).of ≅
        FixedRank.free (pullback T.hom N.hom) n) :
    trivialization (mk E φ) = φ :=
  (congrArg (framingEquiv i E)
    (Pseudofunctor.framedMapping.framing_mk E ((framingEquiv i E).symm φ))).trans
      ((framingEquiv i E).apply_symm_apply φ)

/-- A vector bundle with level structure is given by its bundle and its trivialization. -/
@[simp]
lemma mk_trivialization (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    mk (((forget n i).app (.mk (op T))).toFunctor.obj x) (trivialization x) = x :=
  (congrArg (Pseudofunctor.framedMapping.mk _) ((framingEquiv i _).symm_apply_apply _)).trans
    (Pseudofunctor.framedMapping.mk_framing x)

/-- A morphism `a` between the underlying bundles is a morphism of bundles with level structure if
and only if its restriction to `T ×_B N` is compatible with the trivializations. -/
lemma exists_map_eq_iff {x y : (vectorBundleLevelStack n i).obj (.mk (op T))}
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ⟶
      ((forget n i).app (.mk (op T))).toFunctor.obj y) :
    (∃ f : x ⟶ y, ((forget n i).app (.mk (op T))).toFunctor.map f = a) ↔
      (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map
        ((vectorBundleStack.objEquiv n X T).functor.map a).iso.hom ≫ (trivialization y).hom =
          (trivialization x).hom := by
  let F := (vectorBundleStack.objEquiv n N T).functor
  let r := vectorBundleStack.mappingRestrictObjEquivIso n i T
  let θ := objEquivTrivialBundleIso n N T
  rw [Pseudofunctor.framedMapping.exists_map_eq_iff, ← F.map_injective.eq_iff, F.map_comp,
    ← cancel_mono θ.hom, ← cancel_epi (r.inv.app _), trivialization_eq, trivialization_eq,
    framingEquiv_apply, framingEquiv_apply]
  have hr : r.inv.app (((forget n i).app (.mk (op T))).toFunctor.obj x) ≫
      F.map (((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
        (.mk (op T))).toFunctor.map a) =
      (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).core.map
        ((vectorBundleStack.objEquiv n X T).functor.map a) ≫ r.inv.app _ :=
    (r.inv.naturality a).symm
  rw [Category.assoc, reassoc_of% hr]
  -- What remains is that morphisms of the core agree when their underlying morphisms of `FixedRank`
  -- do. By definition, composition in the core, `Functor.core.map` and `≪≫` are given by those of
  -- the underlying morphisms. `rw` with the projection lemmas (`coreCategory_comp_iso`) fails: the
  -- objects between the factors are written once as values of `r` and once as values of `F`.
  exact Core.hom_ext_iff

/-- An isomorphism of bundles with level structure, from an isomorphism of the underlying bundles
whose restriction to `T ×_B N` is compatible with the trivializations. -/
noncomputable def isoMk {x y : (vectorBundleLevelStack n i).obj (.mk (op T))}
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ≅
      ((forget n i).app (.mk (op T))).toFunctor.obj y)
    (h : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map
      ((vectorBundleStack.objEquiv n X T).functor.map a.hom).iso.hom ≫ (trivialization y).hom =
        (trivialization x).hom) :
    x ≅ y :=
  Pseudofunctor.framedMapping.isoMk a
    ((Pseudofunctor.framedMapping.exists_map_eq_iff a.hom).1 ((exists_map_eq_iff a.hom).2 h))

/-- The isomorphism of bundles underlying `isoMk a h` is `a`. -/
@[simp]
lemma forget_app_mapIso_isoMk {x y : (vectorBundleLevelStack n i).obj (.mk (op T))}
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ≅
      ((forget n i).app (.mk (op T))).toFunctor.obj y)
    (h : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map
      ((vectorBundleStack.objEquiv n X T).functor.map a.hom).iso.hom ≫ (trivialization y).hom =
        (trivialization x).hom) :
    ((forget n i).app (.mk (op T))).toFunctor.mapIso (isoMk a h) = a :=
  Pseudofunctor.framedMapping.framedMappingForget_app_mapIso_isoMk _ _

/-- The morphism of bundles underlying `isoMk a h` is `a`. -/
@[simp]
lemma forget_app_map_isoMk_hom {x y : (vectorBundleLevelStack n i).obj (.mk (op T))}
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ≅
      ((forget n i).app (.mk (op T))).toFunctor.obj y)
    (h : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map
      ((vectorBundleStack.objEquiv n X T).functor.map a.hom).iso.hom ≫ (trivialization y).hom =
        (trivialization x).hom) :
    ((forget n i).app (.mk (op T))).toFunctor.map (isoMk a h).hom = a.hom :=
  congrArg Iso.hom (forget_app_mapIso_isoMk a h)

/-- The morphism of bundles underlying the inverse of `isoMk a h` is the inverse of `a`. -/
@[simp]
lemma forget_app_map_isoMk_inv {x y : (vectorBundleLevelStack n i).obj (.mk (op T))}
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ≅
      ((forget n i).app (.mk (op T))).toFunctor.obj y)
    (h : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map
      ((vectorBundleStack.objEquiv n X T).functor.map a.hom).iso.hom ≫ (trivialization y).hom =
        (trivialization x).hom) :
    ((forget n i).app (.mk (op T))).toFunctor.map (isoMk a h).inv = a.inv :=
  congrArg Iso.inv (forget_app_mapIso_isoMk a h)

/-- The trivialization of a point is its framing followed by the identification
`Descent.mapFreeVectorBundleIso` of the pullback of the trivial bundle along `T ×_B N ⟶ N`, read on
sheaves through the fibre equivalences of the pseudofunctor of vector bundles. -/
lemma trivialization_hom (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (trivialization x).hom =
      ((Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
          (((Over.fiberProduct B).map i).app T)).inv.app
            (((forget n i).app (.mk (op T))).toFunctor.obj x) ≫
        (Descent.vectorBundlePseudofunctorEquiv n _).functor.core.map
          ((Pseudofunctor.framedMapping.framing x).hom ≫
            (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom)).iso.hom := by
  -- Both comparisons of the restriction of the bundle are the same equality of objects.
  have h : (vectorBundleStack.mappingRestrictObjEquivIso n i T).inv.app
      (((forget n i).app (.mk (op T))).toFunctor.obj x) =
        (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
          (((Over.fiberProduct B).map i).app T)).inv.app _ :=
    (vectorBundleStack.mappingRestrictObjEquivIso_inv_app n i T _).trans
      (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_inv_app n _ _).symm
  rw [trivialization_eq, framingEquiv_apply]
  -- The equivalence `vectorBundleStack.objEquiv n N T` is by definition the core of the fibre
  -- equivalence `Descent.vectorBundlePseudofunctorEquiv` over `T ×_B N`.
  exact (congrArg (fun f ↦ ((vectorBundleStack.mappingRestrictObjEquivIso n i T).inv.app _ ≫
    f).iso.hom) (Functor.map_comp (vectorBundleStack.objEquiv n N T).functor _ _).symm).trans
      (congrArg (fun f ↦ (CoreHom.iso f).hom) (congrArg (· ≫ _) h))

/-- **Base change of level structures.** The trivialization of the base change of a point `x` along
`g : T' ⟶ T` is the pullback of the trivialization of `x` along `T' ×_B N ⟶ T ×_B N`, through the
identifications of the pullbacks of the underlying bundle and of the free sheaf. -/
@[simp]
theorem trivialization_map_obj_hom {T' : Over B} (g : T' ⟶ T)
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (trivialization (((vectorBundleLevelStack n i).map g.op.toLoc).toFunctor.obj x)).hom =
      (FixedRank.pullback (((Over.fiberProduct B).map i).app T')).map
          ((vectorBundleStack.mapObjEquivIso n X g).hom.app
            (((forget n i).app (.mk (op T))).toFunctor.obj x)).iso.hom ≫
        (FixedRank.pullbackComp (((Over.fiberProduct B).map i).app T')
          (((Over.fiberProduct B).obj X).map g)).hom.app _ ≫
        eqToHom (congrArg (fun p ↦ (FixedRank.pullback p).obj ((vectorBundleStack.objEquiv n X
          T).functor.obj (((forget n i).app (.mk (op T))).toFunctor.obj x)).of)
            (((Over.fiberProduct B).map i).naturality g).symm) ≫
        (FixedRank.pullbackComp (((Over.fiberProduct B).obj N).map g)
          (((Over.fiberProduct B).map i).app T)).inv.app _ ≫
        (FixedRank.pullback (((Over.fiberProduct B).obj N).map g)).map (trivialization x).hom ≫
        (FixedRank.pullbackFreeIso n (((Over.fiberProduct B).obj N).map g)).hom := by
  have h := Pseudofunctor.framedMapping.framing_map_obj_hom_comp g.op.toLoc x
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom
    (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).obj N).map g)).hom
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T')).hom
    (mappingConstIso_hom_comp_mapFreeVectorBundleIso n N g)
  rw [Pseudofunctor.mappingRestrict_naturality] at h
  have h' := Descent.vectorBundlePseudofunctorEquiv_map_isoMapOfCommSq_comp_iso_hom n
    (((Over.fiberProduct B).map i).app T') (((Over.fiberProduct B).obj X).map g)
    (((Over.fiberProduct B).obj N).map g) (((Over.fiberProduct B).map i).app T)
    (((Over.fiberProduct B).map i).naturality g).symm _ _
    (trivialization_hom x)
  rw [Descent.vectorBundlePseudofunctorCoreEquivPullbackIso_hom_app] at h'
  rw [vectorBundleStack.mapObjEquivIso_hom_app]
  -- `h'` is about `Descent.vectorBundlePseudofunctorEquiv`, whose core is
  -- `vectorBundleStack.objEquiv` by definition, and about the fibres and pullback functors of the
  -- stack over `T' ×_B X`, which are those of the mapping pseudofunctor by definition. `rw` does
  -- not see through either.
  refine (trivialization_hom (((vectorBundleLevelStack n i).map g.op.toLoc).toFunctor.obj x)).trans
    (Eq.trans ?_ h')
  exact congrArg (fun f ↦ ((Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
    (((Over.fiberProduct B).map i).app T')).inv.app _ ≫
      (Descent.vectorBundlePseudofunctorEquiv n _).functor.core.map f).iso.hom) h

/-- **Restriction of level structures.** The trivialization of the restriction of `x` along
`j : N' ⟶ N` is the pullback of the trivialization of `x` along `T ×_B N' ⟶ T ×_B N`, through the
identifications of the pullbacks of the underlying bundle and of the free sheaf. -/
@[simp]
theorem trivialization_restrict_app_obj_hom {N' : Over B} (j : N' ⟶ N) (k : N' ⟶ X) (h : j ≫ i = k)
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (trivialization (((restrict n i j k h).app (.mk (op T))).toFunctor.obj x)).hom =
      eqToHom (congrArg (fun p ↦ (FixedRank.pullback p).obj ((vectorBundleStack.objEquiv n X
          T).functor.obj (((forget n i).app (.mk (op T))).toFunctor.obj x)).of)
            (by rw [← h, Functor.map_comp, NatTrans.comp_app])) ≫
        (FixedRank.pullbackComp (((Over.fiberProduct B).map j).app T)
          (((Over.fiberProduct B).map i).app T)).inv.app _ ≫
        (FixedRank.pullback (((Over.fiberProduct B).map j).app T)).map (trivialization x).hom ≫
        (FixedRank.pullbackFreeIso n (((Over.fiberProduct B).map j).app T)).hom := by
  have h' := Pseudofunctor.framing_framedMappingRestrict_hom_comp _ i j k h
    (Descent.mapFreeVectorBundleIso n j.left) x
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom
    (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).map j).app T)).hom
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N' T)).hom
    (mappingConstRestrictIso_hom_comp_mapFreeVectorBundleIso n j T)
  rw [Pseudofunctor.mappingRestrictComp_hom_as_app] at h'
  -- As in `trivialization_map_obj_hom`, `vectorBundleStack.objEquiv` and the mapping pseudofunctor
  -- are unfolded here, by definition.
  refine (trivialization_hom (((restrict n i j k h).app (.mk (op T))).toFunctor.obj x)).trans
    (Eq.trans ?_ (Descent.vectorBundlePseudofunctorEquiv_map_mapComp'_comp_iso_hom n
      (((Over.fiberProduct B).map j).app T) (((Over.fiberProduct B).map i).app T)
      (((Over.fiberProduct B).map k).app T) (by rw [← h, Functor.map_comp, NatTrans.comp_app]) _ _
      (trivialization_hom x)))
  exact congrArg (fun f ↦ ((Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
    (((Over.fiberProduct B).map k).app T)).inv.app _ ≫
      (Descent.vectorBundlePseudofunctorEquiv n _).functor.core.map f).iso.hom) h'

end Trivialization

section LevelGroup

variable (N) in
/-- **The level group.** The automorphism group of the trivial bundle on `T ×_B N`, which acts on
the level structures over `T`, is `GL_n(Γ(T ×_B N, 𝒪))`: the group of points over `T` of the Weil
restriction of `GL_n` from `N` to `B`. -/
noncomputable def levelGroupMulEquiv (T : Over B) :
    Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤) ≃* Aut (trivialBundle n N T) :=
  (Descent.autFreeVectorBundleMulEquiv n _).trans
    (Aut.autMulEquivOfIso (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).symm)

variable {T : Over B}

/-- The automorphism of the pullback of the trivial bundle given by a matrix `A` is the conjugate of
the automorphism of `𝒪^n` given by `A`. -/
lemma levelGroupMulEquiv_apply (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    levelGroupMulEquiv n N T A =
      Aut.autMulEquivOfIso (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).symm
        (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A) :=
  (rfl)

/-- The automorphism of the pullback of the trivial bundle given by a matrix `A` is the
automorphism of `𝒪^n` given by `A`, up to the identification of the pullback of `𝒪^n`. -/
@[simp]
lemma levelGroupMulEquiv_apply_asIso
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    (levelGroupMulEquiv n N T A).asIso =
      Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T) ≪≫
        (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso ≪≫
          (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).symm :=
  (rfl)

/-- The matrix of an automorphism of the pullback of the trivial bundle is the matrix of the
corresponding automorphism of `𝒪^n`. This is not a `simp` lemma, because it would hide the inverse
from `MulEquiv.apply_symm_apply`. -/
lemma levelGroupMulEquiv_symm_apply (a : Aut (trivialBundle n N T)) :
    (levelGroupMulEquiv n N T).symm a = (Descent.autFreeVectorBundleMulEquiv n _).symm
      (Aut.autMulEquivOfIso (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)) a) :=
  (rfl)

/-- **Base change in the level group.** Pulling back automorphisms of the trivial bundle along
`g : T' ⟶ T` pulls back the entries of matrices along `T' ×_B N ⟶ T ×_B N`. -/
@[simp]
theorem mappingConstAutMap_levelGroupMulEquiv {T' : Over B} (g : T' ⟶ T)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    Pseudofunctor.mappingConstAutMap (Descent.vectorBundlePseudofunctor n).core N
        (Descent.freeVectorBundle n N.left) g.op.toLoc (levelGroupMulEquiv n N T A) =
      levelGroupMulEquiv n N T'
        (A.map (((Over.fiberProduct B).obj N).map g).appTop.hom) := by
  -- The fibre of `vectorBundleStack n N` over `T` is that of the core of the pseudofunctor of
  -- vector bundles over `T ×_B N` only by definition, so `rw` does not find these terms.
  refine (congrArg _ (levelGroupMulEquiv_apply n A)).trans
    (Eq.trans ?_ (levelGroupMulEquiv_apply n _).symm)
  exact Pseudofunctor.mappingConstAutMap_autMulEquivOfIso _ _ _ g.op.toLoc
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T))
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T'))
    (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).obj N).map g))
    (mappingConstIso_hom_comp_mapFreeVectorBundleIso n N g) _ _
    (Descent.map_autFreeVectorBundleMulEquiv n _ A)

/-- **Restriction in the level group.** Restricting automorphisms of the trivial bundle along
`j : N' ⟶ N` pulls back the entries of matrices along `T ×_B N' ⟶ T ×_B N`. -/
@[simp]
theorem mappingConstAutRestrict_levelGroupMulEquiv {N' : Over B} (j : N' ⟶ N)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    Pseudofunctor.mappingConstAutRestrict (Descent.vectorBundlePseudofunctor n).core j
        (Descent.mapFreeVectorBundleIso n j.left) (.mk (op T)) (levelGroupMulEquiv n N T A) =
      levelGroupMulEquiv n N' T (A.map (((Over.fiberProduct B).map j).app T).appTop.hom) := by
  -- As in `mappingConstAutMap_levelGroupMulEquiv`, the fibres agree only by definition.
  refine (congrArg _ (levelGroupMulEquiv_apply n A)).trans
    (Eq.trans ?_ (levelGroupMulEquiv_apply n _).symm)
  exact Pseudofunctor.mappingConstAutRestrict_autMulEquivOfIso _ j _ (.mk (op T))
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T))
    (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N' T))
    (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).map j).app T))
    (mappingConstRestrictIso_hom_comp_mapFreeVectorBundleIso n j T) _ _
    (Descent.map_autFreeVectorBundleMulEquiv n _ A)

variable {n i}

/-- **The action on level structures commutes with base change.** The base change along
`g : T' ⟶ T` of `A • x` is the base change of `x`, acted on by the pullback of the matrix `A` along
`T' ×_B N ⟶ T ×_B N`. -/
theorem map_obj_smul {T' : Over B} (g : T' ⟶ T)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤))
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    ((vectorBundleLevelStack n i).map g.op.toLoc).toFunctor.obj (levelGroupMulEquiv n N T A • x) =
      levelGroupMulEquiv n N T' (A.map (((Over.fiberProduct B).obj N).map g).appTop.hom) •
        ((vectorBundleLevelStack n i).map g.op.toLoc).toFunctor.obj x := by
  rw [← mappingConstAutMap_levelGroupMulEquiv]
  exact Pseudofunctor.framedMapping.map_obj_smul g.op.toLoc _ x

/-- **The action on level structures commutes with restriction.** The restriction of `A • x` along
`j : N' ⟶ N` is the restriction of `x`, acted on by the pullback of the matrix `A` along
`T ×_B N' ⟶ T ×_B N`. So `restrict` is equivariant for the group homomorphism
`GL_n(Γ(T ×_B N, 𝒪)) → GL_n(Γ(T ×_B N', 𝒪))`. -/
theorem restrict_app_obj_smul {N' : Over B} (j : N' ⟶ N) (k : N' ⟶ X) (h : j ≫ i = k)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤))
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    ((restrict n i j k h).app (.mk (op T))).toFunctor.obj (levelGroupMulEquiv n N T A • x) =
      levelGroupMulEquiv n N' T (A.map (((Over.fiberProduct B).map j).app T).appTop.hom) •
        ((restrict n i j k h).app (.mk (op T))).toFunctor.obj x := by
  rw [← mappingConstAutRestrict_levelGroupMulEquiv]
  exact Pseudofunctor.framedMappingRestrict_app_obj_smul _ i j k h _ _ x

/-- **The action on level structures.** An invertible matrix `A` of functions on `T ×_B N` composes
the trivialization with the automorphism of the free sheaf corresponding to `A`. -/
@[simp]
theorem trivialization_smul (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤))
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    trivialization (levelGroupMulEquiv n N T A • x) = trivialization x ≪≫
      ((vectorBundleStack.objEquiv n N T).functor.map
        (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso.hom).iso := by
  have h : (Pseudofunctor.framedMapping.framing (levelGroupMulEquiv n N T A • x)).hom ≫
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom =
        ((Pseudofunctor.framedMapping.framing x).hom ≫
          (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).hom) ≫
            (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso.hom := by
    rw [levelGroupMulEquiv_apply]
    exact Pseudofunctor.framedMapping.framing_autMulEquivOfIso_smul_hom_comp
      (F := (Descent.vectorBundlePseudofunctor n).core) (i := i)
      (G := Descent.freeVectorBundle n N.left) (T := .mk (op T))
      (W := Descent.freeVectorBundle n (pullback T.hom N.hom))
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T))
      (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A) x
  refine Iso.ext ((trivialization_hom (levelGroupMulEquiv n N T A • x)).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ ((vectorBundleStack.objEquiv n N T).functor.map
    (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso.hom).iso.hom)
      (trivialization_hom x).symm)
  -- The equivalence `vectorBundleStack.objEquiv n N T` is by definition the core of `F` below. What
  -- is left is `h` under `F`, and associativity.
  let F := (Descent.vectorBundlePseudofunctorEquiv n (pullback T.hom N.hom)).functor.core
  let c := (Descent.vectorBundlePseudofunctorCoreEquivPullbackIso n
    (((Over.fiberProduct B).map i).app T)).inv.app (((forget n i).app (.mk (op T))).toFunctor.obj x)
  exact congrArg (fun f ↦ (CoreHom.iso f).hom) ((congrArg (fun f ↦ c ≫ F.map f) h).trans
    ((congrArg (c ≫ ·) (F.map_comp _ _)).trans (Category.assoc c _ _).symm))

/-- The action of `trivialization_smul` on underlying modules: `A` composes the trivialization with
the endomorphism of `𝒪^n` with matrix `A`. -/
theorem trivialization_smul_hom_hom_hom
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤))
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (trivialization (levelGroupMulEquiv n N T A • x)).hom.hom.hom =
      (trivialization x).hom.hom.hom ≫
        (freeMatrixHom (A.val.submatrix ULift.down ULift.down)).hom := by
  rw [trivialization_smul, ← Descent.autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom]
  -- Composition in the full subcategory `FixedRank` is that of the underlying modules by
  -- definition. `rw` with the projection lemmas fails, because the modules are free sheaves only by
  -- definition.
  exact congrArg (_ ≫ ·) (vectorBundleStack.objEquiv_functor_map_iso_hom_hom_hom n N T _)

/-- **Level structures on a fixed bundle are simply transitively permuted by the level group.** For
bundles with level structure `x` and `y` over `T` and an isomorphism `a` between the underlying
bundles, there is exactly one `A` in `GL_n(Γ(T ×_B N, 𝒪))` such that `a` is an isomorphism of
bundles with level structure from `A • x` to `y`. -/
theorem existsUnique_smul_iso (x y : (vectorBundleLevelStack n i).obj (.mk (op T)))
    (a : ((forget n i).app (.mk (op T))).toFunctor.obj x ≅
      ((forget n i).app (.mk (op T))).toFunctor.obj y) :
    ∃! A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤),
      ∃ e : levelGroupMulEquiv n N T A • x ≅ y,
        ((forget n i).app (.mk (op T))).toFunctor.mapIso e = a :=
  (levelGroupMulEquiv n N T).bijective.existsUnique_iff.1
    (Pseudofunctor.framedMapping.existsUnique_smul_iso x y a)

end LevelGroup

/-- **Level structures exist locally.** If `N` is finite over `B`, then for every vector bundle `E`
on `T ×_B X`, the base changes of `E` to the members of some Zariski cover of `T` have a level
structure along `N`. So the morphism forgetting the level structure is locally essentially
surjective for the Zariski topology, and for all finer ones, such as the fppf topology. -/
theorem isLocallyEssSurj_forget [IsFinite N.hom] {J : GrothendieckTopology Scheme.{u}}
    (hJ : Scheme.zariskiTopology ≤ J) :
    Pseudofunctor.StrongTrans.IsLocallyEssSurj (forget n i) (J.over B) where
  exists_covering_lift {T} E := by
    let F := ((Pseudofunctor.mappingRestrict (Descent.vectorBundlePseudofunctor n).core i).app
      (.mk (op T))).toFunctor.obj E
    choose W hW hF using FixedRank.exists_mem_nonempty_pullback_iso_free
      (pullback.fst T.hom N.hom) ((vectorBundleStack.objEquiv n N T).functor.obj F).of
    let 𝒰 := T.left.openCoverOfIsOpenCover W
      (.mk (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩))
    refine ⟨(Sieve.overEquiv T).symm (Sieve.ofArrows 𝒰.X 𝒰.f),
      J.overEquiv_symm_mem_over T _ (hJ _ 𝒰.mem_grothendieckTopology), fun V g hg ↦ ?_⟩
    obtain ⟨x, a, ha⟩ : ∃ (x : T.left) (a : V.left ⟶ (W x).toScheme), a ≫ (W x).ι = g.left := by
      obtain ⟨_, a, _, ⟨x⟩, hg⟩ := (Sieve.overEquiv_symm_iff _ _).1 hg
      exact ⟨x, a, hg⟩
    -- `V ×_B N ⟶ T ×_B N` factors through the preimage of `W x`, where `E` is trivial along `N`.
    let q : pullback V.hom N.hom ⟶ pullback T.hom N.hom := ((Over.fiberProduct B).obj N).map g
    have hq : q ≫ pullback.fst T.hom N.hom = (pullback.fst V.hom N.hom ≫ a) ≫ (W x).ι :=
      (Over.fiberProduct_obj_map_comp_fst N g).trans
        ((congrArg _ ha.symm).trans (Category.assoc _ _ _).symm)
    have hr : Set.range q ⊆ Set.range (pullback.fst T.hom N.hom ⁻¹ᵁ W x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      rw [SetLike.mem_coe, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, hq]
      exact ((pullback.fst V.hom N.hom ≫ a) z).property
    have h : Nonempty ((FixedRank.pullback q).obj
        ((vectorBundleStack.objEquiv n N T).functor.obj F).of ≅ FixedRank.free _ n) := by
      rw [← IsOpenImmersion.lift_fac (pullback.fst T.hom N.hom ⁻¹ᵁ W x).ι q hr]
      exact FixedRank.nonempty_pullback_comp_iso_free _ _ _ (hF x)
    obtain ⟨φ⟩ := (nonempty_iso_trivialBundle_iff n
      (((vectorBundleStack n N).map g.op.toLoc).toFunctor.obj F)).2 (by
        rwa [vectorBundleStack.objEquiv_functor_obj_map_obj])
    exact ⟨Pseudofunctor.framedMapping.mk _ ((Cat.Hom.toNatIso ((Pseudofunctor.mappingRestrict
      (Descent.vectorBundlePseudofunctor n).core i).naturality g.op.toLoc)).app E ≪≫ φ),
      ⟨Iso.refl _⟩⟩

/-- **Empty level.** If `T ×_B N` is empty, forgetting the level structure is an equivalence over
`T`. In particular it is an equivalence over every `T` if `N` is empty. -/
theorem isEquivalence_forget_app (T : LocallyDiscrete (Over B)ᵒᵖ)
    [IsEmpty ↥(pullback T.as.unop.hom N.hom)] :
    ((forget n i).app T).toFunctor.IsEquivalence := by
  refine Pseudofunctor.isEquivalence_framedMappingForget_app.{u, u, u + 1, u + 1} _ _ _ T
    fun x y ↦ ?_
  let e := vectorBundleStack.objEquiv n N T.as.unop
  have : Unique (e.functor.obj x ⟶ e.functor.obj y) :=
    { default := ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      uniq _ := Core.hom_ext (Subsingleton.elim _ _) }
  exact ⟨e.fullyFaithfulFunctor.homEquiv.unique⟩

section Fibre

/-- A point `x` over `T` of the stack of vector bundles with level structure, as a vector bundle of
rank `n` on `T ×_B X` with full level structure along `T ×_B N ⟶ T ×_B X`, in the sense of
`FiniteLocallyFreeSheaf.FixedRank.WithLevel`. This functor is an equivalence, see `objEquiv`. -/
-- Exposed, so that the bundle underlying an object of the image is known in statements about its
-- trivialization.
@[expose]
noncomputable def toWithLevel (T : Over B) : (vectorBundleLevelStack n i).obj (.mk (op T)) ⥤
    FixedRank.WithLevel n (((Over.fiberProduct B).map i).app T) where
  obj x := CostructuredArrow.coreMk ((vectorBundleStack.objEquiv n X T).functor.obj
    (((forget n i).app (.mk (op T))).toFunctor.obj x)).of (trivialization x)
  map g := CostructuredArrow.homMk ((vectorBundleStack.objEquiv n X T).functor.map
    (((forget n i).app (.mk (op T))).toFunctor.map g))
      (Core.hom_ext (by
        rw [coreCategory_comp_iso, Iso.trans_hom]
        -- `Functor.core.map` is given by the map of the underlying isomorphism, by definition. `rw`
        -- with `Functor.core_map_iso_hom` fails: the bundles in the type of this morphism are
        -- written as first components of objects of `FixedRank.WithLevel`.
        exact (exists_map_eq_iff _).mp ⟨g, rfl⟩))
  -- The first component of a morphism is the image under a composite of functors, by definition.
  map_id x := CostructuredArrow.hom_ext _ _
    ((((forget n i).app (.mk (op T))).toFunctor ⋙
      (vectorBundleStack.objEquiv n X T).functor).map_id x)
  map_comp g h := CostructuredArrow.hom_ext _ _
    ((((forget n i).app (.mk (op T))).toFunctor ⋙
      (vectorBundleStack.objEquiv n X T).functor).map_comp g h)

variable {n i} {T : Over B}

@[simp]
lemma toWithLevel_obj (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (toWithLevel n i T).obj x = CostructuredArrow.coreMk
      ((vectorBundleStack.objEquiv n X T).functor.obj
        (((forget n i).app (.mk (op T))).toFunctor.obj x)).of (trivialization x) :=
  rfl

@[simp]
lemma toWithLevel_map_left {x y : (vectorBundleLevelStack n i).obj (.mk (op T))} (g : x ⟶ y) :
    ((toWithLevel n i T).map g).left = (vectorBundleStack.objEquiv n X T).functor.map
      (((forget n i).app (.mk (op T))).toFunctor.map g) :=
  rfl

instance isEquivalence_toWithLevel : (toWithLevel n i T).IsEquivalence where
  faithful := ⟨fun h ↦ ((forget n i).app (.mk (op T))).toFunctor.map_injective
    ((vectorBundleStack.objEquiv n X T).functor.map_injective congr(($h).left))⟩
  -- By definition (`toWithLevel_obj`, `toWithLevel_map_left`) the trivialization of the image of
  -- `x` is `trivialization x`, and the first component of the image of `v` is the image of `v` in
  -- the stack of bundles.
  full := ⟨fun {x y} g ↦ by
    obtain ⟨u, hu⟩ := (vectorBundleStack.objEquiv n X T).functor.map_surjective g.left
    have hg : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map g.left.iso.hom ≫
        (trivialization y).hom = (trivialization x).hom :=
      CostructuredArrow.map_left_iso_hom_comp_hom_iso_hom g
    obtain ⟨v, rfl⟩ := (exists_map_eq_iff (x := x) (y := y) u).mpr (by rw [hu]; exact hg)
    exact ⟨v, CostructuredArrow.hom_ext _ _ ((toWithLevel_map_left v).trans hu)⟩⟩
  essSurj := ⟨fun V ↦ by
    let e := (vectorBundleStack.objEquiv n X T).functor.objObjPreimageIso V.left
    let φ := (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).mapIso e.hom.iso ≪≫
      V.trivialization
    -- The left-hand side is `φ.hom`. The two sides are compared by `trivialization_mk` as a term,
    -- since `T ×_B X` is written as a pullback there and as `Over.fiberProduct` here.
    have hφ : (FixedRank.pullback (((Over.fiberProduct B).map i).app T)).map e.hom.iso.hom ≫
        V.trivialization.hom = (trivialization (mk _ φ)).hom :=
      (congrArg Iso.hom (trivialization_mk _ φ)).symm
    -- The bundle underlying `mk _ φ` is the given one, by definition (`forget_app_obj_mk`).
    exact ⟨mk _ φ, ⟨CostructuredArrow.coreIsoMk e.hom.iso hφ⟩⟩⟩

variable (n i T)

/-- **The fibre over `T` of the stack of vector bundles with level structure** is equivalent to the
groupoid of vector bundles of rank `n` on `T ×_B X` with full level structure along
`T ×_B N ⟶ T ×_B X`. -/
noncomputable def objEquiv : (vectorBundleLevelStack n i).obj (.mk (op T)) ≌
    FixedRank.WithLevel n (((Over.fiberProduct B).map i).app T) :=
  (toWithLevel n i T).asEquivalence

@[simp]
lemma objEquiv_functor : (objEquiv n i T).functor = toWithLevel n i T := (rfl)

/-- **Points over the base.** If `T ≅ B`, in particular for `T = B`, the fibre over `T` of the stack
of vector bundles with level structure is equivalent to the groupoid of vector bundles of rank `n`
on `X` with full level structure along `i : N ⟶ X`. -/
noncomputable def objEquivOfIsIso [IsIso T.hom] : (vectorBundleLevelStack n i).obj (.mk (op T)) ≌
    FixedRank.WithLevel n i.left :=
  have (Y : Over B) : IsIso (Over.fiberProductSnd Y T) := by
    rw [Over.fiberProductSnd_eq]
    exact pullback_snd_iso_of_left_iso T.hom Y.hom
  (objEquiv n i T).trans (FixedRank.WithLevel.pullback n
    ⟨Over.fiberProduct_map_app_comp_fiberProductSnd i T⟩).asEquivalence.symm

/-- The point which corresponds under `objEquivOfIsIso` to a bundle with level structure on `X` is
given by its pullback to `T ×_B X`. -/
@[simp]
lemma objEquivOfIsIso_inverse [IsIso T.hom] : (objEquivOfIsIso n i T).inverse =
    FixedRank.WithLevel.pullback n ⟨Over.fiberProduct_map_app_comp_fiberProductSnd i T⟩ ⋙
      (objEquiv n i T).inverse :=
  (rfl)

end Fibre

end vectorBundleLevelStack

end TauCeti.AlgebraicGeometry
