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
public import TauCeti.CategoryTheory.Elements.TautologicalSection
public import TauCeti.CategoryTheory.Subfunctor.Basic
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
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
* `CategoryTheory.Functor.fiberFunctor` and `CategoryTheory.Functor.elementsLeftKanFreeFiberIso`:
  for any morphism `f : Y ⟶ X` of set-valued functors, applying `elementsLeftKan X` to the free
  abelian group functor on the fibre functor `(c, x) ↦ {y : Y.obj c // f.app c y = x}` recovers
  `Y ⋙ AddCommGrpCat.free`.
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
@[simp]
lemma tensorTautologicalSection_app_apply (N : C ⥤ AddCommGrpCat.{w}) (a : X.Elements)
    (n : N.obj a.obj) :
    (show N.obj a.obj ⟶ (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj a.obj from
      (tensorTautologicalSection X N).app a) n =
      (show (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj a.obj from
        n ⊗ₜ[ℤ] FreeAddCommGroup.of a.val) := by
  rfl

open Classical in
/-- Objectwise isomorphism `((elementsLeftKan X).obj (π ⋙ N)).obj c ≅ (N ⊗ ℤ[X]).obj c`,
constructed from `finsuppLEquivDirectSum` and `TensorProduct.equivFinsuppOfBasisRight`. -/
noncomputable def elementsLeftKanCompIsoObj (N : C ⥤ AddCommGrpCat.{w}) (c : C) :
    ((elementsLeftKan X).obj (Elements.π X ⋙ N)).obj c ≅
      (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free)).obj c :=
  let b : Module.Basis (X.obj c) ℤ (FreeAddCommGroup (X.obj c)) :=
    Module.Basis.ofRepr (FreeAddCommGroup.equivFinsupp (X.obj c)).toIntLinearEquiv
  let e : (DirectSum (X.obj c) fun _ : X.obj c ↦ N.obj c) ≃+
      TensorProduct ℤ (N.obj c) (FreeAddCommGroup (X.obj c)) :=
    ((finsuppLEquivDirectSum ℤ (N.obj c) (X.obj c)).symm.trans
      (TensorProduct.equivFinsuppOfBasisRight b).symm).toAddEquiv
  elementsLeftKan.objIsoDirectSum X (Elements.π X ⋙ N) c ≪≫ e.toAddCommGrpIso

open Classical in
/-- Action of `(elementsLeftKanCompIsoObj X N c).hom` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanCompIsoObj_hom (N : C ⥤ AddCommGrpCat.{w}) (c : C) (x : X.obj c) :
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
  let b : Module.Basis (X.obj c) ℤ (FreeAddCommGroup (X.obj c)) :=
    Module.Basis.ofRepr (FreeAddCommGroup.equivFinsupp (X.obj c)).toIntLinearEquiv
  have h1 : (finsuppLEquivDirectSum ℤ (N.obj c) (X.obj c)).symm
      (DirectSum.of (fun _ : X.obj c ↦ N.obj c) x n) = Finsupp.single x n := by
    rw [LinearEquiv.symm_apply_eq, finsuppLEquivDirectSum_single]
    rfl
  have hb : b x = FreeAddCommGroup.of x := by
    simp [b, FreeAddCommGroup.equivFinsupp]
  have h2 : (TensorProduct.equivFinsuppOfBasisRight b).symm (Finsupp.single x n) =
      n ⊗ₜ[ℤ] FreeAddCommGroup.of x := by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_single_index (by simp), hb]
  exact (congrArg (TensorProduct.equivFinsuppOfBasisRight b).symm h1).trans h2

/-- Natural isomorphism `(elementsLeftKan X).obj (π ⋙ N) ≅ N ⊗ ℤ[X]` sending the summand at `x`
to `n ⊗ₜ [x]`. -/
noncomputable def elementsLeftKanCompIso (N : C ⥤ AddCommGrpCat.{w}) :
    (elementsLeftKan X).obj (Elements.π X ⋙ N) ≅
      ((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free) :=
  NatIso.ofComponents (elementsLeftKanCompIsoObj X N) fun {c c'} f ↦
    elementsLeftKan.hom_ext X fun x ↦ by
      simp only [elementsLeftKan.ι_comp_map_apply_assoc, ι_comp_elementsLeftKanCompIsoObj_hom,
        ι_comp_elementsLeftKanCompIsoObj_hom_assoc]
      exact (tensorTautologicalSection X N).naturality
        (⟨f, rfl⟩ : X.elementsMk c x ⟶ X.elementsMk c' (X.map f x))

/-- Action of `(elementsLeftKanCompIso X N).hom.app c` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanCompIso_hom_app (N : C ⥤ AddCommGrpCat.{w}) (c : C) (x : X.obj c) :
    elementsLeftKan.ι X (Elements.π X ⋙ N) c x ≫ (elementsLeftKanCompIso X N).hom.app c =
      (tensorTautologicalSection X N).app (X.elementsMk c x) :=
  ι_comp_elementsLeftKanCompIsoObj_hom X N c x

/-- For a morphism `f : Y ⟶ X` of set-valued functors, the fibre functor on `X.Elements` sending
`(c, x)` to `{y : Y.obj c // f.app c y = x}`. -/
def fiberFunctor {Y : C ⥤ Type w} (f : Y ⟶ X) : X.Elements ⥤ Type w where
  obj a := { y : Y.obj a.obj // f.app a.obj y = a.val }
  map {a b} g := TypeCat.ofHom fun y ↦
    ⟨Y.map g.hom y.val, by
      have h := ConcreteCategory.congr_hom (f.naturality g.hom) y.val
      exact h.trans ((congrArg (X.map g.hom) y.property).trans g.map_val)⟩
  map_id a := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_id a.obj) y.val
  map_comp g₁ g₂ := by
    ext y
    exact ConcreteCategory.congr_hom (Y.map_comp g₁.hom g₂.hom) y.val

/-- Projection from the fibre functor `fiberFunctor X f` to `Elements.π X ⋙ Y`. -/
noncomputable def fiberFunctor.proj {Y : C ⥤ Type w} (f : Y ⟶ X) :
    fiberFunctor X f ⟶ Elements.π X ⋙ Y where
  app _ := TypeCat.ofHom fun y ↦ y.val
  naturality _ _ _ := rfl

/-- Component isomorphism `((elementsLeftKan X).obj (fiberFunctor X f ⋙ free)).obj c ≅ ℤ[Y(c)]`
for any morphism `f : Y ⟶ X` of set-valued functors. -/
noncomputable def elementsLeftKanFreeFiberIsoObj {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C) :
    ((elementsLeftKan X).obj (fiberFunctor X f ⋙ AddCommGrpCat.free)).obj c ≅
      (Y ⋙ AddCommGrpCat.free).obj c where
  hom := elementsLeftKan.desc X fun x ↦
    AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x))
  inv := (AddCommGrpCat.adj.homEquiv (Y.obj c) _).symm <| TypeCat.ofHom fun y ↦
    (AddCommGrpCat.adj.homEquiv _ _
      (elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c (f.app c y))) ⟨y, rfl⟩
  hom_inv_id := elementsLeftKan.hom_ext X fun x ↦ by
    simp only [elementsLeftKan.ι_comp_desc_assoc, Category.comp_id]
    apply (AddCommGrpCat.adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
    ext y
    rcases y with ⟨y, hy⟩
    have aux : ∀ (z : X.obj c) (hz : f.app c y = z),
        (AddCommGrpCat.adj.homEquiv _ _
          (elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c (f.app c y))) ⟨y, rfl⟩ =
        (AddCommGrpCat.adj.homEquiv _ _
          (elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c z)) ⟨y, hz⟩ := by
      rintro _ rfl
      rfl
    exact aux x hy
  inv_hom_id := by
    apply (AddCommGrpCat.adj.homEquiv _ _).injective
    dsimp only [Functor.comp_obj]
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_id]
    ext y
    let g : (fiberFunctor X f).obj (X.elementsMk c (f.app c y)) ⟶ Y.obj c :=
      (fiberFunctor.proj X f).app (X.elementsMk c (f.app c y))
    have hι := ConcreteCategory.congr_hom
      (elementsLeftKan.ι_comp_desc X (M := fiberFunctor X f ⋙ AddCommGrpCat.free)
        (A := (Y ⋙ AddCommGrpCat.free).obj c)
        (fun x ↦ AddCommGrpCat.free.map
          ((fiberFunctor.proj X f).app (X.elementsMk c x) :
            (fiberFunctor X f).obj (X.elementsMk c x) ⟶ Y.obj c))
        (f.app c y))
      (AddCommGrpCat.adj.unit.app ((fiberFunctor X f).obj (X.elementsMk c (f.app c y))) ⟨y, rfl⟩)
    have hnat := ConcreteCategory.congr_hom (AddCommGrpCat.adj.unit.naturality g) ⟨y, rfl⟩
    exact hι.trans hnat.symm

/-- Natural isomorphism `(elementsLeftKan X).obj (fiberFunctor X f ⋙ ℤ[-]) ≅ ℤ[Y]` for any
morphism `f : Y ⟶ X` of set-valued functors. -/
noncomputable def elementsLeftKanFreeFiberIso {Y : C ⥤ Type w} (f : Y ⟶ X) :
    (elementsLeftKan X).obj (fiberFunctor X f ⋙ AddCommGrpCat.free) ≅ Y ⋙ AddCommGrpCat.free :=
  NatIso.ofComponents (elementsLeftKanFreeFiberIsoObj X f) fun {c c'} g ↦
    elementsLeftKan.hom_ext X fun x ↦ by
      simp only [elementsLeftKan.ι_comp_map_apply_assoc, elementsLeftKanFreeFiberIsoObj,
        elementsLeftKan.ι_comp_desc_assoc, elementsLeftKan.ι_comp_desc]
      apply (AddCommGrpCat.adj.homEquiv _ _).injective
      ext y
      rfl

/-- Action of `(elementsLeftKanFreeFiberIso X f).hom.app c` on the `x`-th summand inclusion. -/
@[reassoc (attr := simp)]
lemma ι_comp_elementsLeftKanFreeFiberIso_hom_app {Y : C ⥤ Type w} (f : Y ⟶ X) (c : C)
    (x : X.obj c) :
    elementsLeftKan.ι X (fiberFunctor X f ⋙ AddCommGrpCat.free) c x ≫
        (elementsLeftKanFreeFiberIso X f).hom.app c =
      AddCommGrpCat.free.map ((fiberFunctor.proj X f).app (X.elementsMk c x)) :=
  elementsLeftKan.ι_comp_desc X _ x

/-- Membership in the preimage of `U : Subfunctor X` along `tautologicalSection X` at `a` holds
exactly when `a.val ∈ U.obj a.obj`. -/
lemma mem_preimage_tautologicalSection_iff (U : Subfunctor X) (a : X.Elements)
    (p : PUnit.{w + 1}) :
    p ∈ ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).obj a ↔
      a.val ∈ U.obj a.obj := by
  simp

/-- Identification of the preimage of `U : Subfunctor X` along `tautologicalSection X` with the
fibre functor of `U.ι`. -/
noncomputable def preimageTautologicalIsoFiber (U : Subfunctor X) :
    ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).toFunctor ≅
      fiberFunctor X U.ι :=
  NatIso.ofComponents
    (fun a ↦
      { hom := TypeCat.ofHom fun h ↦
          ⟨⟨a.val, (mem_preimage_tautologicalSection_iff X U a h.val).mp h.property⟩, rfl⟩
        inv := TypeCat.ofHom fun y ↦
          ⟨PUnit.unit, (mem_preimage_tautologicalSection_iff X U a PUnit.unit).mpr
            (y.property ▸ y.val.property)⟩
        hom_inv_id := by ext ⟨p, hp⟩; cases p; rfl
        inv_hom_id := by ext ⟨⟨y, hy⟩, h⟩; exact Subtype.ext (Subtype.ext h.symm) })
    fun f ↦ by
      ext ⟨p, hp⟩
      exact Subtype.ext (Subtype.ext f.map_val.symm)

/-- Identification of the constant one-point functor on `X.Elements` with the fibre functor of
`𝟙 X`. -/
noncomputable def constPUnitIsoFiber :
    (Functor.const X.Elements).obj PUnit.{w + 1} ≅ fiberFunctor X (𝟙 X) :=
  NatIso.ofComponents
    (fun a ↦
      { hom := TypeCat.ofHom fun _ ↦ ⟨a.val, rfl⟩
        inv := TypeCat.ofHom fun _ ↦ PUnit.unit
        hom_inv_id := by ext p; cases p; rfl
        inv_hom_id := by ext ⟨y, hy⟩; exact Subtype.ext hy.symm })
    fun f ↦ by
      ext p
      exact Subtype.ext f.map_val.symm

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
  simp only [elementsLeftKanFreeSubfunctorIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapIso_hom, elementsLeftKan.ι_comp_map_app_assoc,
    ι_comp_elementsLeftKanFreeFiberIso_hom_app, isoWhiskerRight_hom, whiskerRight_app,
    ← Functor.map_comp]
  rfl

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
  simp only [elementsLeftKanFreeConstIso, Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom,
    elementsLeftKan.ι_comp_map_app_assoc, ι_comp_elementsLeftKanFreeFiberIso_hom_app,
    isoWhiskerRight_hom, whiskerRight_app, ← Functor.map_comp]
  rfl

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
  exact (tautologicalSection_app_apply X a p).symm

/-- The induced map of relative chains `ℤ[pt] / ℤ[U'] ⟶ π ⋙ (ℤ[X] / ℤ[U])` for a subfunctor
`U : Subfunctor X`, where `U'` is the preimage of `U` along `tautologicalSection X`. -/
noncomputable def relTautologicalSection (U : Subfunctor X) :
    cokernel (whiskerRight
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι AddCommGrpCat.free) ⟶
      Elements.π X ⋙ cokernel (whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.desc _
    (whiskerRight (tautologicalSection X) AddCommGrpCat.free ≫
      (Functor.associator _ _ _).hom ≫
      (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free))) <| by
    have hfac :
        ((U.whiskerLeft (Elements.π X)).preimage (tautologicalSection X)).ι ≫
            tautologicalSection X =
          (preimageTautologicalIsoFiber X U).hom ≫ fiberFunctor.proj X U.ι ≫
            (Elements.π X).whiskerLeft U.ι := by
      refine NatTrans.ext (funext fun a ↦ ?_)
      ext ⟨p, _⟩
      exact tautologicalSection_app_apply X a p
    have h0 :
        whiskerRight ((Elements.π X).whiskerLeft U.ι) AddCommGrpCat.free ≫
          (Functor.associator _ _ _).hom ≫
          (Elements.π X).whiskerLeft (cokernel.π (whiskerRight U.ι AddCommGrpCat.free)) = 0 := by
      refine NatTrans.ext (funext fun a ↦ ?_)
      have hc := NatTrans.congr_app (cokernel.condition (whiskerRight U.ι AddCommGrpCat.free))
        ((Elements.π X).obj a)
      simpa only [NatTrans.comp_app, whiskerRight_app, associator_hom_app, whiskerLeft_app,
        Category.id_comp, NatTrans.app_zero] using hc
    rw [← Category.assoc, ← Category.assoc, ← whiskerRight_comp, hfac, whiskerRight_comp,
      whiskerRight_comp, Category.assoc, Category.assoc, Category.assoc, h0, comp_zero, comp_zero]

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
