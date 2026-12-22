/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Subfunctor.Image
public import TauCeti.Algebra.Category.Grp.FunctorTensor
public import TauCeti.CategoryTheory.Elements.Abelian
public import TauCeti.CategoryTheory.Elements.Fiber
public import TauCeti.CategoryTheory.Elements.TautologicalSection
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.Algebra.DirectSum.Finsupp
import TauCeti.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Left Kan extension of free abelian and tensor functors along a category of elements

For a set-valued functor `X : C ⥤ Type w` with projection
`π := Functor.Elements.π X : X.Elements ⥤ C`, this file establishes the natural identifications
of `CategoryTheory.Functor.elementsLeftKan X` on restricted functors and on fibrewise free abelian
group functors:

* `CategoryTheory.Functor.tensorTautologicalSection` and
  `CategoryTheory.Functor.elementsLeftKanCompIso`: for any `N : C ⥤ AddCommGrpCat.{w}`,
  `(elementsLeftKan X).obj (π ⋙ N) ≅ N ⊗ ℤ[X]`, built objectwise from
  `finsuppLEquivDirectSum` and `TensorProduct.equivFinsuppOfBasisRight`.
* `CategoryTheory.Functor.elementsLeftKanFreeFiberIso`: for any morphism `f : Y ⟶ X` of
  set-valued functors, applying `elementsLeftKan X` to the free abelian group functor on
  `fiberFunctor X f` recovers `Y ⋙ AddCommGrpCat.free`.
* `CategoryTheory.Functor.elementsLeftKanFreeSubfunctorIso` and
  `CategoryTheory.Functor.elementsLeftKanFreeConstIso`: specializations of
  `elementsLeftKanFreeFiberIso` to `U.ι` (for a subfunctor `U : Subfunctor X`) and `𝟙 X`.
* `CategoryTheory.Functor.relTautologicalSection`: the induced map of relative chains
  `ℤ[pt] / ℤ[U'] ⟶ π ⋙ (ℤ[X] / ℤ[U])`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/TorsionTheories.lean` (declarations `New.Variety.tautologicalSection`,
  `New.Variety.isBijective_relFreeAb_tautologicalSection`, `New.Variety.sliceEquiv`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Adapted and generalized to arbitrary categories,
  morphisms of set-valued functors, and universe levels.
-/

public section

open CategoryTheory Abelian Limits

universe w v u

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- For `N : C ⥤ AddCommGrpCat.{w}`, the natural map `π ⋙ N ⟶ π ⋙ (N ⊗ ℤ[X])` sending `n` at
`(c, x)` to `n ⊗ₜ [x]`. -/
noncomputable def tensorTautologicalSection (N : C ⥤ AddCommGrpCat.{w}) :
    Elements.π X ⋙ N ⟶
      Elements.π X ⋙ ((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free) where
  app a := AddCommGrpCat.ofHom
    ((TensorProduct.mk ℤ (N.obj a.obj) (FreeAddCommGroup (X.obj a.obj))).flip
      (FreeAddCommGroup.of a.val)).toAddMonoidHom
  naturality a b f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)
    have h := objectwiseTensor.obj_obj_map_tmul N (X ⋙ AddCommGrpCat.free) f.hom n
      (FreeAddCommGroup.of a.val)
    have hmap : (X ⋙ AddCommGrpCat.free).map f.hom (FreeAddCommGroup.of a.val) =
        FreeAddCommGroup.of b.val :=
      (FreeAddCommGroup.map_of_apply (f := X.map f.hom) a.val).trans
        (congrArg FreeAddCommGroup.of f.map_val)
    rw [hmap] at h
    exact h.symm

/-- Evaluating `tensorTautologicalSection X N` at `(c, x)` sends `n` to `n ⊗ₜ [x]`. -/
-- `show` normalizes the `(Elements.π X ⋙ _).obj a` domain/codomain wrappers for `simpNF`.
@[simp]
lemma tensorTautologicalSection_app_apply (N : C ⥤ AddCommGrpCat.{w}) (a : X.Elements)
    (n : N.obj a.obj) :
    (show N.obj a.obj ⟶ (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj a.obj from
      (tensorTautologicalSection X N).app a) n =
      n ⊗ₜ[ℤ] FreeAddCommGroup.of a.val := by
  rfl

open Classical in
/-- Objectwise isomorphism `((elementsLeftKan X).obj (π ⋙ N)).obj c ≅ (N ⊗ ℤ[X]).obj c`,
constructed from `finsuppLEquivDirectSum` and `TensorProduct.equivFinsuppOfBasisRight`. -/
private noncomputable def elementsLeftKanCompIsoObj (N : C ⥤ AddCommGrpCat.{w}) (c : C) :
    ((elementsLeftKan X).obj (Elements.π X ⋙ N)).obj c ≅
      (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj c :=
  let e : (DirectSum (X.obj c) fun _ : X.obj c ↦ N.obj c) ≃+
      TensorProduct ℤ (N.obj c) (FreeAddCommGroup (X.obj c)) :=
    ((finsuppLEquivDirectSum ℤ (N.obj c) (X.obj c)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight (FreeAddCommGroup.basis (X.obj c))).symm).toAddEquiv
  elementsLeftKan.objIsoDirectSum X (Elements.π X ⋙ N) c ≪≫ e.toAddCommGrpIso

open Classical in
/-- Action of `(elementsLeftKanCompIsoObj X N c).hom` on the `x`-th summand inclusion. -/
private lemma ι_comp_elementsLeftKanCompIsoObj_hom (N : C ⥤ AddCommGrpCat.{w}) (c : C)
    (x : X.obj c) :
    elementsLeftKan.ι X (Elements.π X ⋙ N) c x ≫ (elementsLeftKanCompIsoObj X N c).hom =
      (tensorTautologicalSection X N).app (X.elementsMk c x) := by
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun n ↦ ?_)
  dsimp only [elementsLeftKanCompIsoObj, Iso.trans_hom, AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply, AddEquiv.toAddCommGrpIso_hom, AddCommGrpCat.hom_ofHom]
  have hι : (elementsLeftKan.objIsoDirectSum X (Elements.π X ⋙ N) c).hom
      (elementsLeftKan.ι X (Elements.π X ⋙ N) c x n) =
      DirectSum.of (fun _ : X.obj c ↦ N.obj c) x n :=
    ConcreteCategory.congr_hom
      (elementsLeftKan.ι_comp_objIsoDirectSum_hom X (Elements.π X ⋙ N) c x) n
  rw [hι]
  have h1 : (finsuppLEquivDirectSum ℤ (N.obj c) (X.obj c)).symm
      (DirectSum.of (fun _ : X.obj c ↦ N.obj c) x n) = Finsupp.single x n := by
    rw [LinearEquiv.symm_apply_eq, finsuppLEquivDirectSum_single, DirectSum.lof_eq_of]
  have h2 : (TensorProduct.equivFinsuppOfBasisRight (FreeAddCommGroup.basis (X.obj c))).symm
      (Finsupp.single x n) = n ⊗ₜ[ℤ] FreeAddCommGroup.of x := by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index (by simp),
      FreeAddCommGroup.basis_apply]
  exact (congrArg (TensorProduct.equivFinsuppOfBasisRight
    (FreeAddCommGroup.basis (X.obj c))).symm h1).trans h2

/-- Natural isomorphism `(elementsLeftKan X).obj (π ⋙ N) ≅ N ⊗ ℤ[X]` sending the summand at `x`
to `n ⊗ₜ [x]`. -/
noncomputable def elementsLeftKanCompIso (N : C ⥤ AddCommGrpCat.{w}) :
    (elementsLeftKan X).obj (Elements.π X ⋙ N) ≅
      ((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (elementsLeftKanCompIsoObj X N) fun {c c'} f ↦
    elementsLeftKan.hom_ext X fun x ↦ by
      rw [elementsLeftKan.ι_comp_map_apply_assoc, ι_comp_elementsLeftKanCompIsoObj_hom,
        ← Category.assoc, ι_comp_elementsLeftKanCompIsoObj_hom]
      exact (tensorTautologicalSection X N).naturality
        (⟨f, rfl⟩ : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x))

/-- Action of `(elementsLeftKanCompIso X N).hom.app c` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanCompIso_hom_app (N : C ⥤ AddCommGrpCat.{w}) (c : C) (x : X.obj c) :
    elementsLeftKan.ι X (Elements.π X ⋙ N) c x ≫ (elementsLeftKanCompIso X N).hom.app c =
      (tensorTautologicalSection X N).app (X.elementsMk c x) :=
  ι_comp_elementsLeftKanCompIsoObj_hom X N c x

/-- Inverse map for `elementsLeftKanFreeFiberIsoObj`: sends each generator `y : Y.obj c` to the
generator `⟨y, rfl⟩` in the `f.app c y`-th summand of the direct sum. -/
private noncomputable def elementsLeftKanFreeFiberIsoObjInv {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C) :
    (Y ⋙ AddCommGrpCat.free).obj c ⟶
      ((elementsLeftKan X).obj (fiberFunctor X f ⋙ AddCommGrpCat.free)).obj c :=
  (AddCommGrpCat.adj.homEquiv (Y.obj c) _).symm <| TypeCat.ofHom fun y ↦
    (AddCommGrpCat.adj.homEquiv _ _
      (elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c (f.app c y)))
      ((fiberFunctor.objEquiv X f (X.elementsMk c (f.app c y))).symm ⟨y, rfl⟩)

/-- Summand round-trip for `elementsLeftKanFreeFiberIsoObj`: projecting a fiber generator to
`Y.obj c` and re-inserting it via `elementsLeftKanFreeFiberIsoObjInv` is the identity. -/
private lemma elementsLeftKanFreeFiberIsoObj_hom_inv_id {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C) :
    (elementsLeftKan.desc X fun x ↦
      AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x))) ≫
        elementsLeftKanFreeFiberIsoObjInv X f c = 𝟙 _ :=
  elementsLeftKan.hom_ext X fun x ↦ by
    simp only [elementsLeftKan.ι_comp_desc_assoc, Category.comp_id,
      elementsLeftKanFreeFiberIsoObjInv]
    apply (AddCommGrpCat.adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left]
    dsimp only [Functor.comp_obj, Elements.π_obj]
    rw [Equiv.apply_symm_apply]
    ext y
    obtain ⟨⟨y, hy⟩, rfl⟩ := (fiberFunctor.objEquiv X f (X.elementsMk c x)).symm.surjective y
    simp only [ConcreteCategory.comp_apply, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk]
    rw [fiberFunctor.proj_app_apply, Equiv.apply_symm_apply]
    let φ (z : X.obj c) (hz : f.app c y = z) :=
      (AddCommGrpCat.adj.homEquiv _ _
        (elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c z))
        ((fiberFunctor.objEquiv X f (X.elementsMk c z)).symm ⟨y, hz⟩)
    exact Eq.rec (motive := fun z hz ↦ φ (f.app c y) rfl = φ z hz) rfl hy

/-- Generator round-trip for `elementsLeftKanFreeFiberIsoObj`: inserting `y : Y.obj c` into the
`f.app c y`-th summand and projecting back recovers `y`. -/
private lemma elementsLeftKanFreeFiberIsoObj_inv_hom_id {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C) :
    elementsLeftKanFreeFiberIsoObjInv X f c ≫
      (elementsLeftKan.desc X fun x ↦
        AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x))) = 𝟙 _ := by
  apply (AddCommGrpCat.adj.homEquiv _ _).injective
  dsimp only [Functor.comp_obj, elementsLeftKanFreeFiberIsoObjInv]
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
  ext y
  let y₀ : (fiberFunctor X f).obj (X.elementsMk c (f.app c y)) :=
    (fiberFunctor.objEquiv X f (X.elementsMk c (f.app c y))).symm ⟨y, rfl⟩
  let g : (fiberFunctor X f).obj (X.elementsMk c (f.app c y)) ⟶ Y.obj c :=
    (fiberFunctor.proj X f).app (X.elementsMk c (f.app c y))
  have hι := ConcreteCategory.congr_hom
    (elementsLeftKan.ι_comp_desc X (M := fiberFunctor X f ⋙ AddCommGrpCat.free)
      (A := (Y ⋙ AddCommGrpCat.free).obj c)
      (fun x ↦ AddCommGrpCat.free.map
        ((fiberFunctor.proj X f).app (X.elementsMk c x) :
          (fiberFunctor X f).obj (X.elementsMk c x) ⟶ Y.obj c))
      (f.app c y))
    (AddCommGrpCat.adj.unit.app ((fiberFunctor X f).obj (X.elementsMk c (f.app c y))) y₀)
  have hnat := ConcreteCategory.congr_hom (AddCommGrpCat.adj.unit.naturality g) y₀
  have hgy : g y₀ = y := by
    simp only [g, y₀]
    rw [fiberFunctor.proj_app_apply, Equiv.apply_symm_apply]
  simp only [Functor.id_map, ConcreteCategory.comp_apply, Functor.comp_map, hgy] at hnat
  exact hι.trans hnat.symm

/-- Component isomorphism `((elementsLeftKan X).obj (fiberFunctor X f ⋙ free)).obj c ≅ ℤ[Y(c)]`
for any morphism `f : Y ⟶ X` of set-valued functors. -/
private noncomputable def elementsLeftKanFreeFiberIsoObj {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C) :
    ((elementsLeftKan X).obj (fiberFunctor X f ⋙ AddCommGrpCat.free)).obj c ≅
      (Y ⋙ AddCommGrpCat.free).obj c where
  hom := elementsLeftKan.desc X fun x ↦
    AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x))
  inv := elementsLeftKanFreeFiberIsoObjInv X f c
  hom_inv_id := elementsLeftKanFreeFiberIsoObj_hom_inv_id X f c
  inv_hom_id := elementsLeftKanFreeFiberIsoObj_inv_hom_id X f c

/-- Natural isomorphism `(elementsLeftKan X).obj (fiberFunctor X f ⋙ ℤ[-]) ≅ ℤ[Y]` for any
morphism `f : Y ⟶ X` of set-valued functors. -/
noncomputable def elementsLeftKanFreeFiberIso {Y : C ⥤ Type w} (f : Y ⟶ X) :
    (elementsLeftKan X).obj (fiberFunctor X f ⋙ AddCommGrpCat.free) ≅ Y ⋙ AddCommGrpCat.free :=
  NatIso.ofComponents (elementsLeftKanFreeFiberIsoObj X f) fun {c c'} g ↦
    elementsLeftKan.hom_ext X fun x ↦ by
      simp only [elementsLeftKan.ι_comp_map_apply_assoc, elementsLeftKanFreeFiberIsoObj,
        elementsLeftKan.ι_comp_desc_assoc, elementsLeftKan.ι_comp_desc, Functor.comp_map,
        ← Functor.map_comp]
      exact congrArg AddCommGrpCat.free.map
        ((fiberFunctor.proj X f).naturality
          (⟨g, rfl⟩ : X.elementsMk c x ⟶ X.elementsMk c' (X.map g x)))

/-- Action of `(elementsLeftKanFreeFiberIso X f).hom.app c` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanFreeFiberIso_hom_app {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C)
    (x : X.obj c) :
    elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c x ≫
        (elementsLeftKanFreeFiberIso X f).hom.app c =
      AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x)) :=
  elementsLeftKan.ι_comp_desc X _ x

/-- General summand action for `elementsLeftKanFreeFiberIso` precomposed with an isomorphism
`e : F ≅ fiberFunctor X f`. -/
private lemma ι_comp_mapIso_isoWhiskerRight_elementsLeftKanFreeFiberIso_hom_app
    {F : X.Elements ⥤ Type w} {Y : C ⥤ Type w} (f : Y ⟶ X)
    (e : F ≅ fiberFunctor X f) (c : C) (x : X.obj c) :
    elementsLeftKan.ι X (F ⋙ AddCommGrpCat.free) c x ≫
        (((elementsLeftKan X).mapIso (isoWhiskerRight e AddCommGrpCat.free) ≪≫
          elementsLeftKanFreeFiberIso X f).hom.app c) =
      AddCommGrpCat.free.map (TypeCat.ofHom fun p : F.obj (X.elementsMk c x) ↦
        (fiberFunctor.objEquiv X f (X.elementsMk c x) (e.hom.app (X.elementsMk c x) p)).val) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom,
    elementsLeftKan.ι_comp_map_app_assoc, ι_comp_elementsLeftKanFreeFiberIso_hom_app,
    isoWhiskerRight_hom, whiskerRight_app, ← Functor.map_comp]
  congr 1
  ext p
  simp only [ConcreteCategory.comp_apply, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk]
  rw [fiberFunctor.proj_app_apply]

/-- Natural isomorphism `(elementsLeftKan X).obj (ℤ[U']) ≅ ℤ[U]` for a subfunctor `U` of `X`,
where `U'` is the preimage of `U` along `tautologicalSection X`. -/
noncomputable def elementsLeftKanFreeSubfunctorIso (U : Subfunctor X) :
    (elementsLeftKan X).obj
        (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ⋙
          AddCommGrpCat.free) ≅
      U.toFunctor ⋙ AddCommGrpCat.free :=
  (elementsLeftKan X).mapIso (isoWhiskerRight (preimageTautologicalIsoFiber X U) AddCommGrpCat.free)
    ≪≫ elementsLeftKanFreeFiberIso X U.ι

/-- Action of `(elementsLeftKanFreeSubfunctorIso X U).hom.app c` on the `x`-th summand
inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanFreeSubfunctorIso_hom_app (U : Subfunctor X) (c : C) (x : X.obj c) :
    elementsLeftKan.ι X
        (((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ⋙
          AddCommGrpCat.free) c x ≫
        (elementsLeftKanFreeSubfunctorIso X U).hom.app c =
      AddCommGrpCat.free.map (TypeCat.ofHom fun h ↦
        ⟨x, (mem_preimage_tautologicalSection_iff X U
          (X.elementsMk c x) h.val).mp h.property⟩) := by
  rw [elementsLeftKanFreeSubfunctorIso,
    ι_comp_mapIso_isoWhiskerRight_elementsLeftKanFreeFiberIso_hom_app]
  congr 1
  ext h
  simp only [TypeCat.hom_ofHom]
  exact objEquiv_preimageTautologicalIsoFiber_hom_app X U (X.elementsMk c x) h

/-- Natural isomorphism `(elementsLeftKan X).obj ℤ[pt] ≅ ℤ[X]`. -/
noncomputable def elementsLeftKanFreeConstIso :
    (elementsLeftKan X).obj ((Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free) ≅
      X ⋙ AddCommGrpCat.free :=
  (elementsLeftKan X).mapIso (isoWhiskerRight (constPUnitIsoFiber X) AddCommGrpCat.free) ≪≫
    elementsLeftKanFreeFiberIso X (𝟙 X)

/-- Action of `(elementsLeftKanFreeConstIso X).hom.app c` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanFreeConstIso_hom_app (c : C) (x : X.obj c) :
    elementsLeftKan.ι X ((Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free) c x ≫
        (elementsLeftKanFreeConstIso X).hom.app c =
      AddCommGrpCat.free.map (TypeCat.ofHom fun _ : PUnit.{w + 1} ↦ x) := by
  rw [elementsLeftKanFreeConstIso,
    ι_comp_mapIso_isoWhiskerRight_elementsLeftKanFreeFiberIso_hom_app]
  congr 1
  ext p
  simp only [TypeCat.hom_ofHom]
  exact objEquiv_constPUnitIsoFiber_hom_app X (X.elementsMk c x) p

/-- Compatibility of `elementsLeftKanFreeConstIso X` with the adjunction unit and
`tautologicalSection X`. -/
lemma unit_comp_whiskerLeft_elementsLeftKanFreeConstIso_hom :
    (elementsLeftKanAdjunction X).unit.app
        ((Functor.const X.Elements).obj PUnit.{w + 1} ⋙ AddCommGrpCat.free) ≫
      (Elements.π X).whiskerLeft (elementsLeftKanFreeConstIso X).hom =
      whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫ (Functor.associator _ _ _).hom := by
  refine NatTrans.ext (funext fun a ↦ ?_)
  simp only [NatTrans.comp_app, whiskerLeft_app, elementsLeftKanAdjunction_unit_app_app,
    whiskerRight_app, associator_hom_app, Category.comp_id, Elements.π_obj,
    ι_comp_elementsLeftKanFreeConstIso_hom_app]
  congr 1
  ext p
  simp only [TypeCat.hom_ofHom]
  exact (tautologicalSection_app_apply X a p).symm

/-- Cokernel vanishing condition verifying that `relTautologicalSection X U` is well-defined. -/
private lemma relTautologicalSection_condition (U : Subfunctor X) :
    whiskerRight
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free ≫
      whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
      (Functor.associator _ _ _).hom ≫
      (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) = 0 := by
  have h0 :
      whiskerRight ((Elements.π X).whiskerLeft U.ι) AddCommGrpCat.free ≫
        (Functor.associator _ _ _).hom ≫
        (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) = 0 := by
    refine NatTrans.ext (funext fun a ↦ ?_)
    have hc := NatTrans.congr_app (cokernel.condition (whiskerRight U.ι AddCommGrpCat.free))
      ((Elements.π X).obj a)
    simpa only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
      Category.id_comp, NatTrans.app_zero] using hc
  have hfac' :
      whiskerRight
          ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free ≫
        whiskerRight (tautologicalSection X) AddCommGrpCat.free =
      whiskerRight (preimageTautologicalIsoFiber X U).hom AddCommGrpCat.free ≫
        whiskerRight (fiberFunctor.proj X U.ι) AddCommGrpCat.free ≫
        whiskerRight ((Elements.π X).whiskerLeft U.ι) AddCommGrpCat.free := by
    simp only [← whiskerRight_comp, preimage_tautologicalSection_ι_comp]
  simp only [reassoc_of% hfac', h0, comp_zero]

/-- The induced map of relative chains `ℤ[pt] / ℤ[U'] ⟶ π ⋙ (ℤ[X] / ℤ[U])` for a subfunctor
`U : Subfunctor X`, where `U'` is the preimage of `U` along `tautologicalSection X`. -/
noncomputable def relTautologicalSection (U : Subfunctor X) :
    cokernel (whiskerRight
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free) ⟶
      Elements.π X ⋙ cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.desc _
    (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
      (Functor.associator _ _ _).hom ≫
      (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)))
    (relTautologicalSection_condition X U)

/-- Precomposing `relTautologicalSection X U` with the cokernel projection recovers the free
tautological section composed with the target cokernel projection. -/
@[reassoc (attr := simp)]
lemma cokernel_π_comp_relTautologicalSection (U : Subfunctor X) :
    cokernel.π (whiskerRight
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free) ≫
      relTautologicalSection X U =
      whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
        (Functor.associator _ _ _).hom ≫
        (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Functor
