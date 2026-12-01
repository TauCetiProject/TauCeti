/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Dimension of complex coordinates indexed by infinite places

For a totally complex number field `E`, the complex coordinates at all infinite places of
`E` have the same real dimension as the rational dimension of the original space.
-/

public section

open Module NumberField

namespace TauCeti.NumberField.IsTotallyComplex

/-- The real dimension of the complex Euclidean coordinates at the infinite places equals
the rational dimension of `ι → E`. -/
theorem finrank_real_euclideanSpace_infinitePlace_eq_finrank_rat {E ι : Type*}
    [Field E] [NumberField E] [IsTotallyComplex E] :
    finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) = finrank ℚ (ι → E) := by
  have hdegree : finrank ℚ E = Nat.card (InfinitePlace E) * 2 := by
    simpa [Nat.card_eq_fintype_card, IsTotallyComplex.mult_eq] using
      (InfinitePlace.sum_mult_eq (K := E)).symm
  have hcomplex : finrank ℂ (EuclideanSpace ℂ (ι × InfinitePlace E)) =
      Nat.card ι * Nat.card (InfinitePlace E) := by
    rw [(WithLp.linearEquiv 2 ℂ ((ι × InfinitePlace E) → ℂ)).finrank_eq,
      finrank_fun_eq_nat_card, Nat.card_prod]
  calc
    finrank ℝ (EuclideanSpace ℂ (ι × InfinitePlace E)) =
        2 * finrank ℂ (EuclideanSpace ℂ (ι × InfinitePlace E)) := finrank_real_of_complex _
    _ = finrank ℚ E * finrank E (ι → E) := by
      rw [hcomplex, hdegree, finrank_fun_eq_nat_card]
      ac_rfl
    _ = finrank ℚ (ι → E) := finrank_mul_finrank ℚ E _

end TauCeti.NumberField.IsTotallyComplex
