/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.FieldTheory.TranscendentalSeparable

/-!
# Smoothness at the generic point over a field

An integral scheme locally of finite type over a field whose function field is separably
generated is smooth at its generic point. No perfectness assumption on the field is needed, and
nothing is asserted about the closed points. The proof applies the stalk criterion
`AlgebraicGeometry.Scheme.mem_smoothLocus_iff_formallySmooth_stalk` of
`TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic` at the generic point.

## Main results

* `AlgebraicGeometry.Scheme.genericPoint_mem_smoothLocus_of_isSeparablyGenerated`: the generic
  point is smooth when the function field is separably generated.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]

/-- A separably generated function field makes the generic point smooth, with no perfectness
assumption on the base field. -/
theorem genericPoint_mem_smoothLocus_of_isSeparablyGenerated [IsIntegral X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [Algebra.IsSeparablyGenerated k X.functionField] :
    genericPoint X ∈ (X ↘ Spec (.of k)).smoothLocus := by
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := X.functionField)
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ((↑) : s → X.functionField)))
      X.functionField := by
    exact (Subtype.range_coe (s := s)).symm ▸ hsep
  have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  rw [mem_smoothLocus_iff_formallySmooth_stalk]
  exact X.functionFieldBaseAlgebra_eq_stalkBaseAlgebra k ▸ this

end AlgebraicGeometry.Scheme
