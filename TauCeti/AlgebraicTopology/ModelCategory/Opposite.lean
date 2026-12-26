/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Bifibrant
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.CategoryTheory.ObjectProperty.Opposite

/-!
# Cofibrant and fibrant objects of the opposite model category

For a model category `C`, an object of `Cᵒᵖ` is cofibrant exactly when the underlying object of
`C` is fibrant, and conversely. Hence bifibrant objects of `Cᵒᵖ` are the opposites of bifibrant
objects of `C`, and the full subcategories of cofibrant, fibrant and bifibrant objects of `Cᵒᵖ` are
equivalent to the opposites of those of fibrant, cofibrant and bifibrant objects of `C`.

These results do not need a model structure. Those on cofibrant objects of `Cᵒᵖ` only use that `C`
has a terminal object and a class of fibrations that respects isomorphisms, those on fibrant objects
the dual assumptions, and those on bifibrant objects both. Isomorphisms enter because the chosen
initial object of `Cᵒᵖ` is only isomorphic to the opposite of the chosen terminal object of `C`.
-/

public section

open CategoryTheory Limits Opposite

universe v u

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

section Cofibrant

variable [CategoryWithFibrations C] [HasTerminal C] [(fibrations C).RespectsIso]

/-- An object of the opposite category is cofibrant exactly when the underlying object is
fibrant. -/
lemma isCofibrant_op_iff (X : Cᵒᵖ) : IsCofibrant X ↔ IsFibrant X.unop := by
  have : (cofibrations Cᵒᵖ).RespectsIso := by
    rw [cofibrations_op]
    infer_instance
  rw [isCofibrant_iff_of_isInitial (terminal.from X.unop).op
    (initialOpOfTerminal terminalIsTerminal), cofibration_op_iff]

/-- The opposite of a fibrant object is cofibrant. -/
instance isCofibrant_op (X : C) [IsFibrant X] : IsCofibrant (op X) :=
  (isCofibrant_op_iff (op X)).2 ‹_›

/-- The object of `C` underlying a cofibrant object of `Cᵒᵖ` is fibrant. -/
instance isFibrant_unop (X : Cᵒᵖ) [IsCofibrant X] : IsFibrant X.unop :=
  (isCofibrant_op_iff X).1 ‹_›

variable (C)

/-- The cofibrant objects of `Cᵒᵖ` are the opposites of the fibrant objects of `C`. -/
lemma cofibrantObjects_op : cofibrantObjects Cᵒᵖ = (fibrantObjects C).op := by
  ext X
  exact isCofibrant_op_iff X

/-- The cofibrant objects of `Cᵒᵖ` form a category equivalent to the opposite of the category
of fibrant objects of `C`. Both functors are the identity on underlying objects and morphisms. -/
@[expose] def cofibrantOpEquivalence : CofibrantObject Cᵒᵖ ≌ (FibrantObject C)ᵒᵖ :=
  (ObjectProperty.fullSubcategoryCongr (cofibrantObjects_op C)).trans
    (fibrantObjects C).opEquivalence

@[simp]
lemma cofibrantOpEquivalence_functor_obj_unop_obj (X : CofibrantObject Cᵒᵖ) :
    ((cofibrantOpEquivalence C).functor.obj X).unop.obj = X.obj.unop := rfl

@[simp]
lemma cofibrantOpEquivalence_functor_map_unop_hom {X Y : CofibrantObject Cᵒᵖ} (f : X ⟶ Y) :
    ((cofibrantOpEquivalence C).functor.map f).unop.hom = f.hom.unop := rfl

@[simp]
lemma cofibrantOpEquivalence_inverse_obj_obj (X : (FibrantObject C)ᵒᵖ) :
    ((cofibrantOpEquivalence C).inverse.obj X).obj = op X.unop.obj := rfl

@[simp]
lemma cofibrantOpEquivalence_inverse_map_hom {X Y : (FibrantObject C)ᵒᵖ} (f : X ⟶ Y) :
    ((cofibrantOpEquivalence C).inverse.map f).hom = f.unop.hom.op := rfl

end Cofibrant

section Fibrant

variable [CategoryWithCofibrations C] [HasInitial C] [(cofibrations C).RespectsIso]

/-- An object of the opposite category is fibrant exactly when the underlying object is
cofibrant. -/
lemma isFibrant_op_iff (X : Cᵒᵖ) : IsFibrant X ↔ IsCofibrant X.unop := by
  have : (fibrations Cᵒᵖ).RespectsIso := by
    rw [fibrations_op]
    infer_instance
  rw [isFibrant_iff_of_isTerminal (initial.to X.unop).op
    (terminalOpOfInitial initialIsInitial), fibration_op_iff]

/-- The opposite of a cofibrant object is fibrant. -/
instance isFibrant_op (X : C) [IsCofibrant X] : IsFibrant (op X) :=
  (isFibrant_op_iff (op X)).2 ‹_›

/-- The object of `C` underlying a fibrant object of `Cᵒᵖ` is cofibrant. -/
instance isCofibrant_unop (X : Cᵒᵖ) [IsFibrant X] : IsCofibrant X.unop :=
  (isFibrant_op_iff X).1 ‹_›

variable (C)

/-- The fibrant objects of `Cᵒᵖ` are the opposites of the cofibrant objects of `C`. -/
lemma fibrantObjects_op : fibrantObjects Cᵒᵖ = (cofibrantObjects C).op := by
  ext X
  exact isFibrant_op_iff X

/-- The fibrant objects of `Cᵒᵖ` form a category equivalent to the opposite of the category
of cofibrant objects of `C`. Both functors are the identity on underlying objects and morphisms. -/
@[expose] def fibrantOpEquivalence : FibrantObject Cᵒᵖ ≌ (CofibrantObject C)ᵒᵖ :=
  (ObjectProperty.fullSubcategoryCongr (fibrantObjects_op C)).trans
    (cofibrantObjects C).opEquivalence

@[simp]
lemma fibrantOpEquivalence_functor_obj_unop_obj (X : FibrantObject Cᵒᵖ) :
    ((fibrantOpEquivalence C).functor.obj X).unop.obj = X.obj.unop := rfl

@[simp]
lemma fibrantOpEquivalence_functor_map_unop_hom {X Y : FibrantObject Cᵒᵖ} (f : X ⟶ Y) :
    ((fibrantOpEquivalence C).functor.map f).unop.hom = f.hom.unop := rfl

@[simp]
lemma fibrantOpEquivalence_inverse_obj_obj (X : (CofibrantObject C)ᵒᵖ) :
    ((fibrantOpEquivalence C).inverse.obj X).obj = op X.unop.obj := rfl

@[simp]
lemma fibrantOpEquivalence_inverse_map_hom {X Y : (CofibrantObject C)ᵒᵖ} (f : X ⟶ Y) :
    ((fibrantOpEquivalence C).inverse.map f).hom = f.unop.hom.op := rfl

end Fibrant

section Bifibrant

variable (C) [CategoryWithCofibrations C] [HasInitial C] [(cofibrations C).RespectsIso]
  [CategoryWithFibrations C] [HasTerminal C] [(fibrations C).RespectsIso]

/-- The bifibrant objects of `Cᵒᵖ` are the opposites of the bifibrant objects of `C`. -/
lemma bifibrantObjects_op : bifibrantObjects Cᵒᵖ = (bifibrantObjects C).op := by
  rw [bifibrantObjects, bifibrantObjects, cofibrantObjects_op, fibrantObjects_op,
    ObjectProperty.op_inf, inf_comm]

/-- The bifibrant objects of `Cᵒᵖ` form a category equivalent to the opposite of the category
of bifibrant objects of `C`. Both functors are the identity on underlying objects and morphisms. -/
@[expose] def bifibrantOpEquivalence : BifibrantObject Cᵒᵖ ≌ (BifibrantObject C)ᵒᵖ :=
  (ObjectProperty.fullSubcategoryCongr (bifibrantObjects_op C)).trans
    (bifibrantObjects C).opEquivalence

@[simp]
lemma bifibrantOpEquivalence_functor_obj_unop_obj (X : BifibrantObject Cᵒᵖ) :
    ((bifibrantOpEquivalence C).functor.obj X).unop.obj = X.obj.unop := rfl

@[simp]
lemma bifibrantOpEquivalence_functor_map_unop_hom {X Y : BifibrantObject Cᵒᵖ} (f : X ⟶ Y) :
    ((bifibrantOpEquivalence C).functor.map f).unop.hom = f.hom.unop := rfl

@[simp]
lemma bifibrantOpEquivalence_inverse_obj_obj (X : (BifibrantObject C)ᵒᵖ) :
    ((bifibrantOpEquivalence C).inverse.obj X).obj = op X.unop.obj := rfl

@[simp]
lemma bifibrantOpEquivalence_inverse_map_hom {X Y : (BifibrantObject C)ᵒᵖ} (f : X ⟶ Y) :
    ((bifibrantOpEquivalence C).inverse.map f).hom = f.unop.hom.op := rfl

end Bifibrant

end HomotopicalAlgebra
