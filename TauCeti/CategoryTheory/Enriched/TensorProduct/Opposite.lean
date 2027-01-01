/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorMu
public import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Opposites of tensor products of enriched categories

For a symmetric monoidal category, taking the opposite of the tensor enrichment agrees
with taking the tensor of the two opposite enrichments. The two encodings have different
object types, so the comparison is expressed by mutually inverse enriched functors.
Their maps on entire hom objects are identities.

## Main definitions

* `TauCeti.tensorProductOpposite`: the enriched functor `(C × D)ᵒᵖ ⥤ Cᵒᵖ × Dᵒᵖ` distributing
  the opposite tag over the two coordinates.
* `TauCeti.tensorProductUnopposite`: the enriched functor `Cᵒᵖ × Dᵒᵖ ⥤ (C × D)ᵒᵖ` collecting
  the two opposite tags.

## Main results

* `Opposite.eComp_tensor_opposite`: composition on whole hom objects agrees under the
  coordinatewise opposite map.
* `TauCeti.tensorProductOpposite_comp_unopposite` and
  `TauCeti.tensorProductUnopposite_comp_opposite`: the two comparison functors are mutually
  inverse.

## References

* G. M. Kelly, Basic Concepts of Enriched Category Theory, TAC Reprints No. 10 (2005),
  Section 1.4, printed page 12, equations (1.17)–(1.19).

Contributed by Jin-Cheng Guu (jcguu95@gmail.com), aided by Muse Spark and Codex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

universe v u u₁ u₂

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]

namespace Opposite

open TauCeti

/-- Composition on the whole hom object agrees under the coordinatewise opposite map. -/
theorem eComp_tensor_opposite (X Y Z : (C × D)ᵒᵖ) :
    eComp V X Y Z =
      eComp V (op X.unop.1, op X.unop.2) (op Y.unop.1, op Y.unop.2)
        (op Z.unop.1, op Z.unop.2) := by
  rw [eComp_op_eq, eComp_tensor_eq, eComp_tensor_eq, eComp_op_eq, eComp_op_eq,
    ← tensorHom_comp_tensorHom]
  -- The braiding on the left is taken at the hom objects `Y.unop ⟶[V] X.unop` and
  -- `Z.unop ⟶[V] Y.unop` of the tensor enrichment. By `eHom_tensor_eq`, which holds by `rfl`,
  -- these are the tensor products of the coordinate hom objects at which
  -- `braiding_comp_tensorμ` is stated. A rewrite cannot change these objects inside `β_`, so the
  -- instance is supplied explicitly and matched up to that definitional equality.
  exact braiding_comp_tensorμ_assoc (Y.unop.1 ⟶[V] X.unop.1) (Y.unop.2 ⟶[V] X.unop.2)
    (Z.unop.1 ⟶[V] Y.unop.1) (Z.unop.2 ⟶[V] Y.unop.2) _

end Opposite

namespace TauCeti

/-- Distribute the opposite tag over the two coordinates of a tensor-enriched product. -/
def tensorProductOpposite : EnrichedFunctor V (C × D)ᵒᵖ (Cᵒᵖ × Dᵒᵖ) where
  obj X := (Opposite.op X.unop.1, Opposite.op X.unop.2)
  map _ _ := 𝟙 _
  -- Both identities are `(λ_ (𝟙_ V)).inv ≫ (eId V X.unop.1 ⊗ₘ eId V X.unop.2)` by
  -- `eId_tensor_eq`, since the opposite enrichment keeps the identity of each object.
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact Opposite.eComp_tensor_opposite X Y Z

/-- Collect two coordinatewise opposite tags into the opposite of the product. -/
def tensorProductUnopposite : EnrichedFunctor V (Cᵒᵖ × Dᵒᵖ) (C × D)ᵒᵖ where
  obj X := Opposite.op (X.1.unop, X.2.unop)
  map _ _ := 𝟙 _
  -- As for `tensorProductOpposite`, both identities are the tensor product of the coordinate
  -- identities by `eId_tensor_eq`.
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]
    exact (Opposite.eComp_tensor_opposite (Opposite.op (X.1.unop, X.2.unop))
      (Opposite.op (Y.1.unop, Y.2.unop)) (Opposite.op (Z.1.unop, Z.2.unop))).symm

end TauCeti

namespace Opposite

open TauCeti

/-- The comparison distributes the opposite tag over the two coordinates. -/
@[simp]
theorem tensorProductOpposite_obj (X : (C × D)ᵒᵖ) :
    (tensorProductOpposite (V := V) (C := C) (D := D)).obj X = (op X.unop.1, op X.unop.2) :=
  rfl

/-- The comparison on hom objects is the identity. -/
@[simp]
theorem tensorProductOpposite_map (X Y : (C × D)ᵒᵖ) :
    (tensorProductOpposite (V := V) (C := C) (D := D)).map X Y = 𝟙 _ :=
  rfl

end Opposite

namespace Prod

open TauCeti

/-- The inverse comparison collects the two coordinatewise opposite tags. -/
@[simp]
theorem tensorProductUnopposite_obj (X : Cᵒᵖ × Dᵒᵖ) :
    (tensorProductUnopposite (V := V) (C := C) (D := D)).obj X =
      Opposite.op (X.1.unop, X.2.unop) :=
  rfl

/-- The inverse comparison on hom objects is the identity. -/
@[simp]
theorem tensorProductUnopposite_map (X Y : Cᵒᵖ × Dᵒᵖ) :
    (tensorProductUnopposite (V := V) (C := C) (D := D)).map X Y = 𝟙 _ :=
  rfl

end Prod

namespace TauCeti

/-- Distributing and collecting the opposite tags is the identity enriched functor. -/
@[simp]
theorem tensorProductOpposite_comp_unopposite :
    (tensorProductOpposite (V := V) (C := C) (D := D)).comp V tensorProductUnopposite =
      EnrichedFunctor.id V (C × D)ᵒᵖ :=
  -- On objects the composite is the identity by the definitional eta rules for `Prod` and
  -- `Opposite`. The hom maps simplify to identities, and the remaining `eqToHom` relates hom
  -- objects that agree by those eta rules, so `eqToHom_refl` closes the goal.
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    simp only [EnrichedFunctor.comp_map, Opposite.tensorProductOpposite_obj,
      Prod.tensorProductUnopposite_obj, Opposite.tensorProductOpposite_map,
      Prod.tensorProductUnopposite_map, Category.comp_id, EnrichedFunctor.id_map]
    exact (Category.id_comp _).trans (eqToHom_refl _ _)

/-- Collecting and distributing the opposite tags is the identity enriched functor. -/
@[simp]
theorem tensorProductUnopposite_comp_opposite :
    (tensorProductUnopposite (V := V) (C := C) (D := D)).comp V tensorProductOpposite =
      EnrichedFunctor.id V (Cᵒᵖ × Dᵒᵖ) :=
  -- On objects the composite is the identity by the definitional eta rules for `Prod` and
  -- `Opposite`. The hom maps simplify to identities, and the remaining `eqToHom` relates hom
  -- objects that agree by those eta rules, so `eqToHom_refl` closes the goal.
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ by
    simp only [EnrichedFunctor.comp_map, Prod.tensorProductUnopposite_obj,
      Opposite.tensorProductOpposite_obj, Opposite.op_unop, Prod.tensorProductUnopposite_map,
      Opposite.tensorProductOpposite_map, Category.comp_id, EnrichedFunctor.id_map]
    exact (Category.id_comp _).trans (eqToHom_refl _ _)

end TauCeti
