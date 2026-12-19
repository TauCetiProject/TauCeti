/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.Basic

/-!
# Extending natural transformations from simple objects

Compatible components on all simple objects extend uniquely between additive functors from a
finite semisimple abelian category. Compatibility includes every morphism between simple objects,
so no scalar-endomorphism or algebraically closed field hypothesis is required.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Components on simple objects, compatible with all morphisms between them. -/
@[ext] structure SimpleNatTransData (F G : C ⥤ D) where
  /-- The component at each simple object. -/
  app : ∀ (S : C) [Simple S], F.obj S ⟶ G.obj S
  /-- Compatibility with every morphism between simple objects. -/
  naturality : ∀ (S T : C) [Simple S] [Simple T] (f : S ⟶ T),
    F.map f ≫ app T = app S ≫ G.map f

namespace SimpleNatTransData

noncomputable section

omit [F.Additive] in
private theorem exists_app (a : SimpleNatTransData F G) (X : C) :
    ∃ b : F.obj X ⟶ G.obj X, ∀ (S : C) [Simple S] (s : S ⟶ X),
      F.map s ≫ b = a.app S ≫ G.map s := by
  obtain ⟨ι, _, f, hf, _, ⟨e⟩⟩ :=
    IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let (i : ι) : Simple (f i) := hf i
  refine ⟨∑ i, F.map (e.hom ≫ biproduct.π f i) ≫ a.app (f i) ≫
    G.map (biproduct.ι f i ≫ e.inv), fun S _ s ↦ ?_⟩
  have hX : (∑ i, (s ≫ e.hom ≫ biproduct.π f i) ≫
      (biproduct.ι f i ≫ e.inv)) = s := by
    calc
      _ = (s ≫ e.hom) ≫ (∑ i, biproduct.π f i ≫ biproduct.ι f i) ≫ e.inv := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      _ = s := by simp
  calc
    F.map s ≫ (∑ i, F.map (e.hom ≫ biproduct.π f i) ≫ a.app (f i) ≫
        G.map (biproduct.ι f i ≫ e.inv))
        = ∑ i, a.app S ≫ G.map ((s ≫ e.hom ≫ biproduct.π f i) ≫
            (biproduct.ι f i ≫ e.inv)) := by
          rw [Preadditive.comp_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Category.assoc, ← Category.assoc, ← F.map_comp,
            a.naturality, Category.assoc, ← G.map_comp]
    _ = a.app S ≫ G.map s := by
      rw [← Preadditive.comp_sum, ← G.map_sum, hX]

/-- The unique natural transformation extending the compatible simple components. -/
def extend (a : SimpleNatTransData F G) : F ⟶ G where
  app X := (exists_app a X).choose
  naturality X Y f := by
    apply F.hom_ext_of_simple
    intro S _ s
    calc
      _ = F.map (s ≫ f) ≫ (exists_app a Y).choose := by
        rw [F.map_comp, Category.assoc]
      _ = a.app S ≫ G.map (s ≫ f) := (exists_app a Y).choose_spec S (s ≫ f)
      _ = (F.map s ≫ (exists_app a X).choose) ≫ G.map f := by
        rw [(exists_app a X).choose_spec, G.map_comp, Category.assoc]
      _ = _ := Category.assoc _ _ _

/-- The extension has the prescribed component at every simple object. -/
@[simp] theorem extend_app (a : SimpleNatTransData F G) (S : C) [Simple S] :
    a.extend.app S = a.app S := by
  simpa [extend] using (exists_app a S).choose_spec S (𝟙 S)

/-- Uniqueness holds on the entire category, including arbitrary finite direct sums. -/
theorem extend_unique (a : SimpleNatTransData F G) (b : F ⟶ G)
    (h : ∀ (S : C) [Simple S], b.app S = a.app S) : b = a.extend := by
  apply natTrans_ext_of_simple
  intro S _
  rw [extend_app, h]

end
end SimpleNatTransData

noncomputable section

/-- Compatible isomorphisms on simple objects extend to an isomorphism of additive functors.
The compatibility condition is with all simple-to-simple morphisms, rather than only scalars. -/
def extendSimpleIso (a : ∀ (S : C) [Simple S], F.obj S ≅ G.obj S)
    (h : ∀ (S T : C) [Simple S] [Simple T] (f : S ⟶ T),
      F.map f ≫ (a T).hom = (a S).hom ≫ G.map f) : F ≅ G := by
  let b : SimpleNatTransData F G := ⟨fun S _ ↦ (a S).hom, h⟩
  let c : SimpleNatTransData G F :=
    ⟨fun S _ ↦ (a S).inv, fun S T _ _ f ↦ by
      apply (a T).comp_inv_eq.mpr
      rw [Category.assoc, h, Iso.inv_hom_id_assoc]⟩
  refine ⟨b.extend, c.extend, ?_, ?_⟩
  · apply natTrans_ext_of_simple
    intro S _
    simp [b, c]
  · apply natTrans_ext_of_simple
    intro S _
    simp [b, c]

/-- The extended isomorphism agrees with the original isomorphism on each simple object. -/
@[simp] theorem extendSimpleIso_hom_app
    (a : ∀ (S : C) [Simple S], F.obj S ≅ G.obj S)
    (h : ∀ (S T : C) [Simple S] [Simple T] (f : S ⟶ T),
      F.map f ≫ (a T).hom = (a S).hom ≫ G.map f) (S : C) [Simple S] :
    (extendSimpleIso a h).hom.app S = (a S).hom := by
  simp [extendSimpleIso]

/-- The inverse extension has the prescribed inverse component at each simple object. -/
@[simp] theorem extendSimpleIso_inv_app
    (a : ∀ (S : C) [Simple S], F.obj S ≅ G.obj S)
    (h : ∀ (S T : C) [Simple S] [Simple T] (f : S ⟶ T),
      F.map f ≫ (a T).hom = (a S).hom ≫ G.map f) (S : C) [Simple S] :
    (extendSimpleIso a h).inv.app S = (a S).inv := by
  simp [extendSimpleIso]

end
end TauCeti
