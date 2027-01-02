/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CatInfty
public import TauCeti.AlgebraicTopology.Quasicategory.FunctorsOfProperty
public import TauCeti.AlgebraicTopology.SimplicialNerve.Subcategory

/-!
# Subcategories of the quasicategory of quasicategories

Given a class of quasicategories and a multiplicative class of functors, we obtain
a quasicategory embedded in Cat∞. Its edges are exactly the chosen functors. The
mapping simplicial sets of its simplicial presentation are the cores of the full
quasicategories of these functors.
-/

public section

open CategoryTheory SimplicialCategory SimplicialNerve MonoidalClosed Simplicial SSet.QCat

universe u

namespace SSet.CatInftyΔ

/-- Forget the use of cores in the enrichment of quasicategories. -/
@[expose] def toQCat : CatInftyΔ.{u} ⥤ QCat.{u} where
  obj X := ⟨X.obj.toSSet, X.property⟩
  map f := ObjectProperty.homMk f.hom.hom

/-- Regard a quasicategory as an object of the simplicial presentation of Cat∞. -/
abbrev ofQCat (X : QCat.{u}) : CatInftyΔ.{u} :=
  ⟨CoreEnriched.of X.obj, X.property⟩

@[simp]
lemma toQCat_obj_ofQCat (X : QCat.{u}) : toQCat.obj (ofQCat X) = X := rfl

/-- The underlying functor of the morphism represented by a vertex of a mapping space. -/
lemma toQCat_map_symm_homEquiv' (X Y : CatInftyΔ.{u}) (x : sHom X Y _⦋0⦌) :
    toQCat.map ((homEquiv' X Y).symm x) =
      (homEquiv' (toQCat.obj X) (toQCat.obj Y)).symm x.val := by
  obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective x
  rw [Equiv.symm_apply_apply]
  apply (Equiv.eq_symm_apply _).2
  change unitHomEquiv _ (eHomEquiv SSet f.hom.hom) =
    unitHomEquiv _ (eHomEquiv SSet f.hom ≫ (sHom X.obj.toSSet Y.obj.toSSet).core.ι)
  rw [CoreEnriched.eHomEquiv_ι]

variable (P : ObjectProperty QCat.{u}) (W : FunctorProperty.{u}) [W.IsMultiplicative]

/-- Restrict the simplicial presentation of Cat∞ to quasicategories satisfying `P`
and functors satisfying `W`. -/
abbrev subcategory :=
  Restricted (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat)

/-- Object constructor for the restricted simplicial category. -/
abbrev objMk (X : QCat.{u}) (h : P X) : subcategory P W :=
  ⟨⟨ofQCat X⟩, h⟩

/-- The corresponding subquasicategory of Cat∞. -/
noncomputable abbrev nerve : SSet.{u + 1} := SimplicialNerve (subcategory P W)

/-- Inclusion of the subquasicategory in Cat∞. -/
noncomputable abbrev ι : nerve P W ⟶ catInfty :=
  simplicialNerveMap (inclusion (fun X ↦ P (toQCat.obj X)) (W.inverseImage toQCat))

/-- Equivalence between vertices of the nerve and the specified quasicategories. -/
noncomputable def objEquiv : nerve P W _⦋0⦌ ≃ {X : QCat.{u} // P X} :=
  (vertexEquiv _).trans
    { toFun X := ⟨toQCat.obj X.obj.obj, X.property⟩
      invFun X := objMk P W X.val X.property
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The vertex of the nerve given by a quasicategory satisfying `P`. -/
noncomputable abbrev vertex (X : QCat.{u}) (h : P X) : nerve P W _⦋0⦌ :=
  (vertexEquiv _).symm (objMk P W X h)

@[simp]
lemma objEquiv_vertex (X : QCat.{u}) (h : P X) :
    objEquiv P W (vertex P W X h) = ⟨X, h⟩ :=
  (objEquiv P W).apply_symm_apply ⟨X, h⟩

lemma ι_app_vertex (X : QCat.{u}) (h : P X) :
    (ι P W).app _ (vertex P W X h) = (vertexEquiv _).symm (ofQCat X) :=
  simplicialNerveMap_app_vertexEquiv_symm _ _

/-- The edges with prescribed endpoints correspond to the specified functors. -/
noncomputable def edgeEquiv {X Y : QCat.{u}} (hx : P X) (hy : P Y) :
    Edge (vertex P W X hx) (vertex P W Y hy) ≃ {F : X ⟶ Y // W F} :=
  (restrictedEdgeEquiv _ _ (objMk P W X hx) (objMk P W Y hy)).trans
    { toFun f := ⟨toQCat.map f.val, f.property⟩
      invFun f := ⟨ObjectProperty.homMk (InducedCategory.homMk f.val.hom), f.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- On edges, the inclusion into Cat∞ retains the underlying functor. -/
lemma edgeEquiv_val {X Y : QCat.{u}} (hx : P X) (hy : P Y)
    (e : Edge (vertex P W X hx) (vertex P W Y hy)) :
    (edgeEquiv P W hx hy e).val = toQCat.map
      (SimplicialNerve.homEquiv ((e.map (ι P W)).ofEq
        (ι_app_vertex P W X hx) (ι_app_vertex P W Y hy))) := by
  exact congrArg toQCat.map (homEquiv_map_inclusion _ _
    (X := objMk P W X hx) (Y := objMk P W Y hy) e).symm

lemma sHom_objMk_eq {X Y : QCat.{u}} (hx : P X) (hy : P Y) :
    sHom (objMk P W X hx) (objMk P W Y hy) =
      (fullEnhancedSubcategory.inCore (X := (ihom X.obj).obj Y.obj)
        (fun x ↦ W ((homEquiv' X Y).symm x)) : SSet) := by
  have he : (fun x : sHom (ofQCat X) (ofQCat Y) _⦋0⦌ ↦ W (toQCat.map
        ((homEquiv' (ofQCat X) (ofQCat Y)).symm x))) =
      (fun x ↦ W ((homEquiv' X Y).symm x.val)) := by
    funext x
    exact congrArg (fun f ↦ W f) (toQCat_map_symm_homEquiv' _ _ x)
  exact congrArg (fun p ↦ ((sHom (ofQCat X) (ofQCat Y)).fullEnhancedSubcategory p : SSet)) he

/-- The mapping space of the restricted simplicial category is the core of the
full functor quasicategory on the selected functors. -/
noncomputable def sHomIso {X Y : QCat.{u}} (hx : P X) (hy : P Y) :
    sHom (objMk P W X hx) (objMk P W Y hy) ≅ ((functorsOfProperty W X Y : SSet).core : SSet) :=
  eqToIso (sHom_objMk_eq P W hx hy) ≪≫ (fullEnhancedSubcategory.coreIso _).symm

end SSet.CatInftyΔ
