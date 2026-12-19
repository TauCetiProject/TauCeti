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
# Smooth points over a field

For a scheme over a field, smoothness at a point is formal smoothness of its local ring as an
algebra over the field. In particular an integral scheme whose function field is separably
generated is smooth at its generic point. This criterion applies over imperfect fields too;
it does not assert smoothness at the closed points. The generic-point criterion uses Mathlib’s
`Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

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
  -- The function field is the generic stalk, with its base algebra defined through generic germs.
  convert this using 1
  apply Algebra.algebra_ext
  intro c
  rw [Scheme.algebraMap_stalk_eq_baseRingToStalk,
    Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
    Scheme.baseRingToStalk_apply, Scheme.baseRingToFunctionField_apply]

end AlgebraicGeometry.Scheme
