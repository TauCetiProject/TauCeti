/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SolvablyClosed.Closure
import TauCeti.FieldTheory.GaloisGroups.Certificate.Examples
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Normal.Closure

/-!
# Solvably closed subfields of `ℚ^alg`

The field `ℚ^alg` of algebraic numbers is solvably closed, and so is the maximal solvable extension
`ℚ^sol` of `ℚ`. The two are different: the roots of `X⁵ - X - 1`, whose Galois group is `S₅`, do not
lie in `ℚ^sol`. The maximal abelian extension `ℚ^ab` is not solvably closed: it does not contain a
cube root of `2`, because `ℚ(∛2)` is not Galois over `ℚ`. So `ℚ^ab ⊊ ℚ^sol ⊊ ℚ^alg`.

## Main results

* `TauCeti.not_isSolvablyClosed_maximalAbelianExtension_rat`: `ℚ^ab` is not solvably closed.
* `TauCeti.notMem_solvableClosure_rat_of_pow_five_sub_self_sub_one_eq_zero`: the roots of
  `X⁵ - X - 1` do not lie in `ℚ^sol`.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

/-- The field of algebraic numbers is solvably closed. -/
example : IsSolvablyClosed (AlgebraicClosure ℚ) := isSolvablyClosed_of_isSepClosed _

/-- The maximal solvable extension of `ℚ` is solvably closed. -/
example : IsSolvablyClosed (solvableClosure ℚ (AlgebraicClosure ℚ)) :=
  isSolvablyClosed_solvableClosure (isSolvablyClosed_of_isSepClosed _)

/-- **No abelian extension of `ℚ` contains a cube root of `2`**: such an extension would make
`ℚ(∛2)` a Galois extension of degree `3`, but the splitting field of `X³ - 2` has degree `6`. -/
theorem pow_three_ne_two_of_mem_maximalAbelianExtension_rat {y : AlgebraicClosure ℚ}
    (hy : y ∈ maximalAbelianExtension ℚ (AlgebraicClosure ℚ)) : y ^ 3 ≠ 2 := fun h ↦ by
  have : IsAbelianGalois ℚ ℚ⟮y⟯ :=
    le_maximalAbelianExtension_iff.mp (adjoin_simple_le_iff.mpr hy)
  have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  have hcard := natCard_gal_minpoly_eq_finrank (AdjoinSimple.gen ℚ y)
    (adjoin_adjoinSimple_gen_eq_top y)
  rw [minpoly_gen, adjoin.finrank hy, minpoly_eq_X_pow_three_sub_two h,
    natCard_gal_X_pow_three_sub_two] at hcard
  have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  omega

/-- **The maximal abelian extension of `ℚ` is not solvably closed**: it contains no cube root
of `2`. -/
theorem not_isSolvablyClosed_maximalAbelianExtension_rat :
    ¬ IsSolvablyClosed (maximalAbelianExtension ℚ (AlgebraicClosure ℚ)) := fun h ↦ by
  obtain ⟨y, hy⟩ := h.exists_pow_eq 3 2
  exact pow_three_ne_two_of_mem_maximalAbelianExtension_rat y.property (congrArg Subtype.val hy)

/-- **The roots of `X⁵ - X - 1` do not lie in the maximal solvable extension of `ℚ`**, because the
Galois group of this polynomial over `ℚ` is `S₅`. -/
theorem notMem_solvableClosure_rat_of_pow_five_sub_self_sub_one_eq_zero {x : AlgebraicClosure ℚ}
    (hx : x ^ 5 - x - 1 = 0) : x ∉ solvableClosure ℚ (AlgebraicClosure ℚ) := fun h ↦ by
  have hlabel := hasGaloisLabel_X_pow_five_sub_X_sub_one
  rw [solvableClosure_eq_solvableByRad (isSolvablyClosed_of_isSepClosed _)] at h
  have hsol := (hlabel.isSolvable_iff_ne_five_or_lt_three le_rfl).mp <|
    isSolvable_gal_of_irreducible h hlabel.irreducible (by simpa using hx)
  simp at hsol

/-- The maximal solvable extension of `ℚ` is not the field of all algebraic numbers. -/
example : solvableClosure ℚ (AlgebraicClosure ℚ) ≠ ⊤ := fun h ↦ by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (X ^ 5 - X - 1 : ℚ[X]) (by
      rw [show (X ^ 5 - X - 1 : ℚ[X]).degree = 5 by compute_degree!]; norm_num)
  exact notMem_solvableClosure_rat_of_pow_five_sub_self_sub_one_eq_zero (by simpa using hx)
    (h ▸ mem_top)

end TauCeti
