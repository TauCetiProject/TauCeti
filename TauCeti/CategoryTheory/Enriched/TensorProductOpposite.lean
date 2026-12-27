/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu
public import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Opposites of tensor products of enriched categories

For a symmetric monoidal category, taking the opposite of the tensor enrichment agrees
with taking the tensor of the two opposite enrichments. The two encodings have different
object types, so the comparison is expressed by mutually inverse enriched functors.
Their maps on entire hom objects are identities.

## References

* G. M. Kelly, Basic Concepts of Enriched Category Theory, TAC Reprints No. 10 (2005),
  Section 1.4, printed page 12, equations (1.17)–(1.19).

Contributed by Jin-Cheng Guu (jcguu95@gmail.com), aided by Muse Spark and Codex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace TauCeti

universe v u u₁ u₂

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

/-- Composition on the whole hom object agrees under the coordinatewise opposite map. -/
theorem eComp_tensor_opposite (X Y Z : (C × D)ᵒᵖ) :
    eComp V X Y Z =
      eComp V (Opposite.op X.unop.1, Opposite.op X.unop.2)
        (Opposite.op Y.unop.1, Opposite.op Y.unop.2)
        (Opposite.op Z.unop.1, Opposite.op Z.unop.2) := by
  simp only [eComp_op_eq, eComp_tensor_eq]
  change (β_ _ _).hom ≫ tensorμ _ _ _ _ ≫ _ = tensorμ _ _ _ _ ≫ _
  rw [← Category.assoc, braiding_comp_tensorμ, Category.assoc, tensorHom_comp_tensorHom]
  rfl

/-- Distribute the opposite tag over the two coordinates of a tensor-enriched product. -/
def tensorProductOpposite : EnrichedFunctor V (C × D)ᵒᵖ (Cᵒᵖ × Dᵒᵖ) where
  obj X := (Opposite.op X.unop.1, Opposite.op X.unop.2)
  map _ _ := 𝟙 _
  map_id _ := by
    simp only [Category.comp_id]
    rfl
  map_comp X Y Z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact eComp_tensor_opposite (V := V) X Y Z

/-- Collect two coordinatewise opposite tags into the opposite of the product. -/
def tensorProductUnopposite : EnrichedFunctor V (Cᵒᵖ × Dᵒᵖ) (C × D)ᵒᵖ where
  obj X := Opposite.op (X.1.unop, X.2.unop)
  map _ _ := 𝟙 _
  map_id _ := by
    simp only [Category.comp_id]
    rfl
  map_comp X Y Z := by
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact (eComp_tensor_opposite (V := V) (Opposite.op (X.1.unop, X.2.unop))
      (Opposite.op (Y.1.unop, Y.2.unop)) (Opposite.op (Z.1.unop, Z.2.unop))).symm

/-- The comparison on hom objects is the identity. -/
@[simp]
theorem tensorProductOpposite_map (X Y : (C × D)ᵒᵖ) :
    (tensorProductOpposite (V := V) (C := C) (D := D)).map X Y = 𝟙 _ := rfl

/-- The inverse comparison on hom objects is the identity. -/
@[simp]
theorem tensorProductUnopposite_map (X Y : Cᵒᵖ × Dᵒᵖ) :
    (tensorProductUnopposite (V := V) (C := C) (D := D)).map X Y = 𝟙 _ := rfl

/-- Distributing and collecting the opposite tags is the identity enriched functor. -/
@[simp]
theorem tensorProductOpposite_comp_unopposite :
    (tensorProductOpposite (V := V) (C := C) (D := D)).comp V tensorProductUnopposite =
      EnrichedFunctor.id V (C × D)ᵒᵖ := by
  refine EnrichedFunctor.ext V (fun X ↦ ?_) (fun X Y ↦ ?_)
  · rfl
  · simp [EnrichedFunctor.comp, tensorProductOpposite, tensorProductUnopposite,
    EnrichedFunctor.id]

/-- Collecting and distributing the opposite tags is the identity enriched functor. -/
@[simp]
theorem tensorProductUnopposite_comp_opposite :
    (tensorProductUnopposite (V := V) (C := C) (D := D)).comp V tensorProductOpposite =
      EnrichedFunctor.id V (Cᵒᵖ × Dᵒᵖ) := by
  refine EnrichedFunctor.ext V (fun X ↦ ?_) (fun X Y ↦ ?_)
  · rfl
  · simp [EnrichedFunctor.comp, tensorProductOpposite, tensorProductUnopposite,
    EnrichedFunctor.id]

end TauCeti
