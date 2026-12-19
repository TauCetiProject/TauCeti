/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.NaturalExtension

/-!
# Extension from a system of simple representatives

Comparisons on a family covering the simple objects by isomorphisms extend naturally.
Compatibility includes all morphisms between representatives, and does not assume scalar
endomorphisms. The resulting extension is independent of the chosen covering isomorphisms.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u v' u' w

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  {ι : Type w} (R : ι → C) [∀ i, Simple (R i)]

/-- Compatible comparisons on a covering system of simple representatives. -/
@[ext] structure SimpleRepresentativeData where
  /-- The comparison on each representative. -/
  app : ∀ i, F.obj (R i) ⟶ G.obj (R i)
  /-- Compatibility with every morphism between representatives. -/
  naturality : ∀ i j (f : R i ⟶ R j), F.map f ≫ app j = app i ≫ G.map f

namespace SimpleRepresentativeData

noncomputable section

variable {R} (a : SimpleRepresentativeData (F := F) (G := G) R)
  (index : ∀ (S : C) [Simple S], ι)
  (cover : ∀ (S : C) [Simple S], S ≅ R (index S))

/-- Transport representative components to every simple object. -/
def toSimpleData : SimpleNatTransData F G where
  app S := F.map (cover S).hom ≫ a.app (index S) ≫ G.map (cover S).inv
  naturality S T _ _ f := by
    calc
      _ = F.map (cover S).hom ≫ F.map ((cover S).inv ≫ f ≫ (cover T).hom) ≫
          a.app (index T) ≫ G.map (cover T).inv := by simp [Functor.map_comp]
      _ = F.map (cover S).hom ≫ a.app (index S) ≫
          G.map ((cover S).inv ≫ f ≫ (cover T).hom) ≫ G.map (cover T).inv := by
        simpa only [Category.assoc] using congrArg
          (fun k ↦ F.map (cover S).hom ≫ k ≫ G.map (cover T).inv)
          (a.naturality _ _ ((cover S).inv ≫ f ≫ (cover T).hom))
      _ = _ := by simp [Functor.map_comp]

omit [IsFiniteSemisimpleCategory C] [Preadditive D] [F.Additive] [G.Additive]
  [∀ i, Simple (R i)] in
/-- The component on a simple object is transported along its covering isomorphism. -/
@[simp 900] theorem toSimpleData_app_simple (S : C) [Simple S] :
    (a.toSimpleData index cover).app S =
      F.map (cover S).hom ≫ a.app (index S) ≫ G.map (cover S).inv := by
  rfl

omit [IsFiniteSemisimpleCategory C] [Preadditive D] [F.Additive] [G.Additive] in
/-- The transported component on a representative is its original component. -/
@[simp] theorem toSimpleData_app (i : ι) :
    (a.toSimpleData index cover).app (R i) = a.app i := by
  rw [toSimpleData_app_simple, ← Category.assoc, a.naturality]
  simp

omit [∀ i, Simple (R i)] in
/-- The entire natural transformation is determined by the representative components. -/
theorem extend_unique (b : F ⟶ G) (h : ∀ i, b.app (R i) = a.app i) :
    b = (a.toSimpleData index cover).extend := by
  apply (a.toSimpleData index cover).extend_unique
  intro S _
  have hb := b.naturality (cover S).hom
  rw [h] at hb
  apply (cancel_mono (G.map (cover S).hom)).1
  simpa [toSimpleData, Category.assoc] using hb.symm

/-- Changing the chosen covering isomorphisms leaves the extension unchanged. -/
theorem extend_eq (index' : ∀ (S : C) [Simple S], ι)
    (cover' : ∀ (S : C) [Simple S], S ≅ R (index' S)) :
    (a.toSimpleData index cover).extend = (a.toSimpleData index' cover').extend := by
  apply a.extend_unique index' cover'
  intro i
  simp

end
end SimpleRepresentativeData

noncomputable section

omit [∀ i, Simple (R i)] in
/-- Natural transformations are determined on any covering family of simple representatives. -/
theorem natTrans_ext_of_representatives
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (b c : F ⟶ G) (h : ∀ i, b.app (R i) = c.app (R i)) : b = c := by
  let a : SimpleRepresentativeData (F := F) (G := G) R :=
    ⟨fun i ↦ b.app (R i), fun i j f ↦ b.naturality f⟩
  exact (a.extend_unique index cover b (fun _ ↦ rfl)).trans
    (a.extend_unique index cover c (fun i ↦ (h i).symm)).symm

omit [∀ i, Simple (R i)] in
/-- Compatible isomorphisms on simple representatives extend to an isomorphism of functors. -/
def extendRepresentativeIso
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f) :
    F ≅ G := by
  let b : SimpleRepresentativeData (F := F) (G := G) R :=
    ⟨fun i ↦ (a i).hom, h⟩
  exact extendSimpleIso
    (fun S _ ↦ F.mapIso (cover S) ≪≫ a (index S) ≪≫ (G.mapIso (cover S)).symm)
    (fun S T _ _ f ↦ by
      have hb := (b.toSimpleData index cover).naturality S T f
      rw [SimpleRepresentativeData.toSimpleData_app_simple,
        SimpleRepresentativeData.toSimpleData_app_simple] at hb
      simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv]
        using hb)

/-- The extended isomorphism has the prescribed component at each representative. -/
@[simp] theorem extendRepresentativeIso_hom_app
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f)
    (i : ι) : (extendRepresentativeIso R index cover a h).hom.app (R i) = (a i).hom := by
  let b : SimpleRepresentativeData (F := F) (G := G) R :=
    ⟨fun i ↦ (a i).hom, h⟩
  rw [extendRepresentativeIso, extendSimpleIso_hom_app]
  exact b.toSimpleData_app index cover i

omit [∀ i, Simple (R i)] in
/-- On any simple object, the component is the comparison transported from its representative. -/
@[simp] theorem extendRepresentativeIso_hom_app_simple
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f)
    (S : C) [Simple S] :
    (extendRepresentativeIso R index cover a h).hom.app S =
      F.map (cover S).hom ≫ (a (index S)).hom ≫ G.map (cover S).inv := by
  rw [extendRepresentativeIso, extendSimpleIso_hom_app]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv]

/-- The natural isomorphism is independent of the covering isomorphisms. -/
theorem extendRepresentativeIso_eq
    (index index' : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (cover' : ∀ (S : C) [Simple S], S ≅ R (index' S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f) :
    extendRepresentativeIso R index cover a h = extendRepresentativeIso R index' cover' a h := by
  apply Iso.ext
  apply natTrans_ext_of_representatives R index cover
  intro i
  simp

/-- The inverse component on each representative is the prescribed inverse. -/
@[simp] theorem extendRepresentativeIso_inv_app
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f)
    (i : ι) : (extendRepresentativeIso R index cover a h).inv.app (R i) = (a i).inv := by
  have e : (extendRepresentativeIso R index cover a h).app (R i) = a i :=
    Iso.ext (extendRepresentativeIso_hom_app R index cover a h i)
  exact congrArg Iso.inv e

omit [∀ i, Simple (R i)] in
/-- The inverse component is transported back along the same covering isomorphism. -/
@[simp] theorem extendRepresentativeIso_inv_app_simple
    (index : ∀ (S : C) [Simple S], ι)
    (cover : ∀ (S : C) [Simple S], S ≅ R (index S))
    (a : ∀ i, F.obj (R i) ≅ G.obj (R i))
    (h : ∀ i j (f : R i ⟶ R j), F.map f ≫ (a j).hom = (a i).hom ≫ G.map f)
    (S : C) [Simple S] :
    (extendRepresentativeIso R index cover a h).inv.app S =
      G.map (cover S).hom ≫ (a (index S)).inv ≫ F.map (cover S).inv := by
  rw [extendRepresentativeIso, extendSimpleIso_inv_app]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Functor.mapIso_hom,
    Category.assoc]

end
end TauCeti
