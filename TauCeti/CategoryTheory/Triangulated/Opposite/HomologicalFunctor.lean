/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated

/-!
# Cohomological functors to abelian groups on distinguished triangles

A cohomological functor `H : Cᵒᵖ ⥤ AddCommGrpCat` on a pretriangulated category `C`, that is a
homological functor on the opposite category, turns a distinguished triangle
`A₁ ⟶ A₂ ⟶ A₃ ⟶ A₁⟦1⟧` into an exact sequence `H(A₃) ⟶ H(A₂) ⟶ H(A₁)`. Mathlib states this as
exactness of a short complex (`CategoryTheory.Functor.map_distinguished_op_exact`); this file gives
the elementwise `Function.Exact` form.

## Main results

* `CategoryTheory.Functor.exact_map_op_of_distinguished`: the exact sequence
  `H(A₃) ⟶ H(A₂) ⟶ H(A₁)` of a cohomological functor to abelian groups.
-/

public section

universe w v u

namespace CategoryTheory.Functor

open Pretriangulated Pretriangulated.Opposite

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A cohomological functor to abelian groups turns a distinguished triangle
`A₁ ⟶ A₂ ⟶ A₃ ⟶ A₁⟦1⟧` into an exact sequence `H(A₃) ⟶ H(A₂) ⟶ H(A₁)`. -/
theorem exact_map_op_of_distinguished (H : Cᵒᵖ ⥤ AddCommGrpCat.{w}) [H.IsHomological]
    {t : Triangle C} (ht : t ∈ distTriang C) :
    Function.Exact (H.map t.mor₂.op).hom (H.map t.mor₁.op).hom :=
  (ShortComplex.ab_exact_iff_function_exact _).1 (H.map_distinguished_op_exact t ht)

end CategoryTheory.Functor
