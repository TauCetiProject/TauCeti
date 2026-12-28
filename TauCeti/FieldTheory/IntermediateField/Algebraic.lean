/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Algebraic and finite extensions of intermediate fields

The inverse image of a finite intermediate field under an algebra map is finite-dimensional
(`IntermediateField.finiteDimensional_comap`). This lets finite subextensions be transported between
ambient extensions, for example when comparing their Krull topologies.

A finite tuple of integral elements comes from a tuple in a common finite intermediate field
(`IntermediateField.exists_finiteDimensional_val_comp_eq`). This reduces statements about tuples in
an algebraic extension to statements about tuples in finite extensions.

An element that is algebraic over an intermediate field is algebraic over every larger one, also if
the larger one is taken with respect to another base field (`IsAlgebraic.tower_top_of_subset`).
-/

public section

namespace IntermediateField

variable {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]

/-- The preimage of a finite intermediate field `M` of `E/F` under an `F`-algebra map `g` into `E`
is finite over `F`: restricting `g` embeds it `F`-linearly into `M`. -/
instance finiteDimensional_comap (M : IntermediateField F E) [FiniteDimensional F M]
    (g : L →ₐ[F] E) : FiniteDimensional F (M.comap g) :=
  .of_injective ((g.comp (val _)).codRestrict M.toSubalgebra fun x ↦ x.property).toLinearMap
    (RingHom.injective _)

/-- The coordinates of a finite tuple of elements of `E` integral over `F` lie in a common finite
intermediate field `M`, so the tuple is the image of a tuple `y` from `M`. -/
theorem exists_finiteDimensional_val_comp_eq {ι : Type*} [Finite ι] (x : ι → E)
    (hx : ∀ i, IsIntegral F (x i)) :
    ∃ (M : IntermediateField F E) (_ : FiniteDimensional F M) (y : ι → M), M.val ∘ y = x :=
  ⟨adjoin F (Set.range x), finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hx i),
    fun i ↦ ⟨x i, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩

end IntermediateField

/-- An element of `E` algebraic over an intermediate field of `E / F` is algebraic over every larger
intermediate field, also with respect to another base field. -/
theorem IsAlgebraic.tower_top_of_subset {F F' E : Type*} [Field F] [Field F'] [Field E]
    [Algebra F E] [Algebra F' E] {A : IntermediateField F E} {A' : IntermediateField F' E}
    (h : (A : Set E) ⊆ A') {x : E} (hx : IsAlgebraic A x) : IsAlgebraic A' x :=
  hx.ringHom_of_comp_eq ((algebraMap A E).codRestrict A' fun a ↦ h a.property)
    (RingHom.id E) (RingHom.injective _) (RingHom.ext fun _ ↦ by simp)
