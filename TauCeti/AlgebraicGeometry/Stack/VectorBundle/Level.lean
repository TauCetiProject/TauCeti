/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Free
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Basic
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
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.forget`,
  `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.restrict`: forget the level structure, or
  restrict it along `N' ⟶ N`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.levelGroupMulEquiv`: the group acting on level
  structures over `T` is `GL_n(Γ(T ×_B N, 𝒪))`, compatibly with base change
  (`TauCeti.AlgebraicGeometry.vectorBundleLevelStack.mappingConstAutMap_levelGroupMulEquiv`);
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.existsUnique_smul_iso`: the action is simply
  transitive on the level structures of a fixed bundle;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isLocallyEssSurj_forget`: for `N` finite over
  `B`, level structures exist Zariski locally on `T`;
* `TauCeti.AlgebraicGeometry.vectorBundleLevelStack.isEquivalence_forget_app`: for `N = ∅` there is
  nothing to choose, and forgetting the level structure is an equivalence.

## References

* Yakov Varshavsky, *Moduli spaces of principal F-bundles*, Selecta Math. 10 (2004), 131–166, for
  level structures on bundles along a finite subscheme of a curve.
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
  (framingEquiv i E).apply_symm_apply φ

/-- A vector bundle with level structure is given by its bundle and its trivialization. -/
@[simp]
lemma mk_trivialization (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    mk (((forget n i).app (.mk (op T))).toFunctor.obj x) (trivialization x) = x :=
  (congrArg (Pseudofunctor.framedMapping.mk _) ((framingEquiv i _).symm_apply_apply _)).trans
    (Pseudofunctor.framedMapping.mk_framing x)

end Trivialization

section LevelGroup

/-- Conjugation is compatible with functors: the image of `m ≪≫ a ≪≫ m.symm` under `G`, transported
along `c`, is the conjugate by `m'` of an automorphism `a'` corresponding to `G.map a.hom`. -/
private lemma conj_mapIso_conj {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {x y : C}
    {x' y' : D} (c : x' ≅ G.obj x) (m : x ≅ y) (k : G.obj y ≅ y') (m' : x' ≅ y') (a : y ≅ y)
    (a' : y' ≅ y') (h₁ : c.hom ≫ G.map m.hom ≫ k.hom = m'.hom)
    (h₂ : G.map a.hom ≫ k.hom = k.hom ≫ a'.hom) :
    c ≪≫ G.mapIso (m ≪≫ a ≪≫ m.symm) ≪≫ c.symm = m' ≪≫ a' ≪≫ m'.symm := by
  obtain rfl : m' = c ≪≫ G.mapIso m ≪≫ k := Iso.ext h₁.symm
  have h : G.map a.hom = k.hom ≫ a'.hom ≫ k.inv := by
    rw [← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  ext1
  simp [h]

private lemma mapIso_trans_conj_trans {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x y z : C} {w : D} (r : F.obj x ≅ w) (φ : x ≅ y) (m : y ≅ z) (a : z ≅ z) :
    r.symm ≪≫ F.mapIso (φ ≪≫ m ≪≫ a ≪≫ m.symm) ≪≫ F.mapIso m =
      (r.symm ≪≫ F.mapIso φ ≪≫ F.mapIso m) ≪≫ F.mapIso a := by
  ext1
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, Category.comp_id]

variable (N) in
/-- **The level group.** The automorphism group of the trivial bundle on `T ×_B N`, which acts on
the level structures over `T`, is `GL_n(Γ(T ×_B N, 𝒪))`: the group of points over `T` of the Weil
restriction of `GL_n` from `N` to `B`. -/
noncomputable def levelGroupMulEquiv (T : Over B) :
    Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤) ≃* Aut (trivialBundle n N T) :=
  (Descent.autFreeVectorBundleMulEquiv n _).trans
    (Aut.autMulEquivOfIso (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).symm)

variable {T : Over B}

/-- The automorphism of the pullback of the trivial bundle given by a matrix `A` is the
automorphism of `𝒪^n` given by `A`, up to the identification of the pullback of `𝒪^n`. -/
lemma levelGroupMulEquiv_apply_asIso
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    (levelGroupMulEquiv n N T A).asIso =
      Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T) ≪≫
        (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso ≪≫
          (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)).symm :=
  (rfl)

/-- **Base change in the level group.** Pulling back automorphisms of the trivial bundle along
`g : T' ⟶ T` pulls back the entries of matrices along `T' ×_B N ⟶ T ×_B N`. So the action on level
structures is compatible with base change, by
`CategoryTheory.Pseudofunctor.framedMapping.map_obj_smul`. -/
theorem mappingConstAutMap_levelGroupMulEquiv {T' : Over B} (g : T' ⟶ T)
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤)) :
    Pseudofunctor.mappingConstAutMap (Descent.vectorBundlePseudofunctor n).core N
        (Descent.freeVectorBundle n N.left) g.op.toLoc (levelGroupMulEquiv n N T A) =
      levelGroupMulEquiv n N T'
        (A.map (((Over.fiberProduct B).obj N).map g).appTop.hom) := by
  refine Aut.ext ((Pseudofunctor.mappingConstAutMap_apply_asIso _ _ _ _ _).trans ?_)
  refine conj_mapIso_conj ((vectorBundleStack n N).map g.op.toLoc).toFunctor _ _
    (Descent.mapFreeVectorBundleIso n (((Over.fiberProduct B).obj N).map g)) _ _ _ ?_
    (Descent.map_autFreeVectorBundleMulEquiv n _ A)
  rw [Pseudofunctor.mappingConstIso_hom]
  exact Descent.mapFreeVectorBundleIso_comp n _ _ _
    (Over.fiberProduct_obj_map_comp_fiberProductSnd N g)

variable {n i}

/-- **The action on level structures.** An invertible matrix `A` of functions on `T ×_B N` composes
the trivialization with the automorphism of `𝒪^n` given by `A`. -/
theorem trivialization_smul_hom_hom_hom
    (A : Matrix.GeneralLinearGroup (Fin n) Γ(pullback T.hom N.hom, ⊤))
    (x : (vectorBundleLevelStack n i).obj (.mk (op T))) :
    (trivialization (levelGroupMulEquiv n N T A • x)).hom.hom.hom =
      (trivialization x).hom.hom.hom ≫
        (freeMatrixHom (A.val.submatrix ULift.down ULift.down)).hom := by
  let F := (vectorBundleStack.objEquiv n N T).functor
  let a := (Descent.autFreeVectorBundleMulEquiv n (pullback T.hom N.hom) A).asIso
  have h : trivialization (levelGroupMulEquiv n N T A • x) =
      trivialization x ≪≫ (F.map a.hom).iso :=
    congrArg (fun f ↦ f.hom.iso) (mapIso_trans_conj_trans F
      ((vectorBundleStack.mappingRestrictObjEquivIso n i T).app _)
      (Pseudofunctor.framedMapping.framing x)
      (Descent.mapFreeVectorBundleIso n (Over.fiberProductSnd N T)) a)
  rw [h, ← Descent.autFreeVectorBundleMulEquiv_apply_asIso_hom_iso_hom_hom_hom]
  exact congrArg (_ ≫ ·) (vectorBundleStack.objEquiv_functor_map_iso_hom_hom_hom n N T a.hom)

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
      (pullback.lift_fst _ _ _).trans ((congrArg _ ha.symm).trans (Category.assoc _ _ _).symm)
    have hr : Set.range q ⊆ Set.range (pullback.fst T.hom N.hom ⁻¹ᵁ W x).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change pullback.fst T.hom N.hom (q z) ∈ W x
      rw [← Scheme.Hom.comp_apply, hq]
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

/-- **Empty level.** If `N` is empty, forgetting the level structure is an equivalence over every
`T`. -/
theorem isEquivalence_forget_app [IsEmpty N.left] (T : LocallyDiscrete (Over B)ᵒᵖ) :
    ((forget n i).app T).toFunctor.IsEquivalence := by
  refine Pseudofunctor.isEquivalence_framedMappingForget_app.{u, u, u + 1, u + 1} _ _ _ T
    fun x y ↦ ?_
  let e := vectorBundleStack.objEquiv n N T.as.unop
  have : IsEmpty ↥(pullback T.as.unop.hom N.hom) :=
    Function.isEmpty (pullback.snd T.as.unop.hom N.hom)
  have : Unique (e.functor.obj x ⟶ e.functor.obj y) :=
    { default := ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      uniq _ := Core.hom_ext (Subsingleton.elim _ _) }
  exact ⟨e.fullyFaithfulFunctor.homEquiv.unique⟩

end vectorBundleLevelStack

end TauCeti.AlgebraicGeometry
