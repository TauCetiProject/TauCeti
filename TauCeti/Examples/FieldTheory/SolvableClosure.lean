/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.SolvableClosure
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
* `TauCeti.solvableClosure_rat_ne_top`: `ℚ^sol` is not `ℚ^alg`.
* `TauCeti.not_injective_restrictNormalHom_solvableClosure_rat`: `Gal(ℚ^sol/ℚ)` is a proper quotient
  of the absolute Galois group of `ℚ`.
-/

public section

open Polynomial IntermediateField

namespace TauCeti

/-- The field of algebraic numbers is solvably closed. -/
example : IsSolvablyClosed (AlgebraicClosure ℚ) := inferInstance

/-- The maximal solvable extension of `ℚ` is solvably closed. -/
example : IsSolvablyClosed (solvableClosure ℚ (AlgebraicClosure ℚ)) := inferInstance

/-- **In any extension `E` of `ℚ`, no element of the maximal abelian extension of `ℚ` in `E` is a
cube root of `2`.** -/
theorem pow_three_ne_two_of_mem_maximalAbelianExtension_rat {E : Type*} [Field E] [Algebra ℚ E]
    {y : E} (hy : y ∈ maximalAbelianExtension ℚ E) : y ^ 3 ≠ 2 := fun h ↦ by
  -- Prefer the algebra structure of the intermediate field to `DivisionRing.toRatAlgebra`.
  let : Algebra ℚ ℚ⟮y⟯ := ℚ⟮y⟯.algebra'
  have : IsAbelianGalois ℚ ℚ⟮y⟯ :=
    le_maximalAbelianExtension_iff.mp (adjoin_simple_le_iff.mpr hy)
  have hy : IsIntegral ℚ y := .of_pow three_pos <| by
    rw [h, ← map_ofNat (algebraMap ℚ E) 2]
    exact isIntegral_algebraMap
  have : FiniteDimensional ℚ ℚ⟮y⟯ := adjoin.finiteDimensional hy
  -- `ℚ(y)` is a Galois extension of degree `3`, but the splitting field of `X³ - 2` has degree `6`.
  have hcard := natCard_gal_minpoly_eq_finrank (AdjoinSimple.gen ℚ y)
    (adjoin_adjoinSimple_gen_eq_top y)
  rw [minpoly_gen, adjoin.finrank hy, minpoly_eq_X_pow_three_sub_two h,
    natCard_gal_X_pow_three_sub_two] at hcard
  have hdeg : (X ^ 3 - 2 : ℚ[X]).natDegree = 3 := by compute_degree!
  omega

/-- **The maximal abelian extension of `ℚ`, in any extension of `ℚ`, is not solvably closed**: it
contains no cube root of `2`. -/
theorem not_isSolvablyClosed_maximalAbelianExtension_rat (E : Type*) [Field E] [Algebra ℚ E] :
    ¬ IsSolvablyClosed (maximalAbelianExtension ℚ E) := fun _ ↦ by
  have : CharZero (maximalAbelianExtension ℚ E) := algebraRat.charZero _
  obtain ⟨y, hy⟩ := IsSolvablyClosed.exists_pow_nat_eq (2 : maximalAbelianExtension ℚ E) 3
  exact pow_three_ne_two_of_mem_maximalAbelianExtension_rat y.property (congrArg Subtype.val hy)

/-- **The roots of `X⁵ - X - 1` in an extension of `ℚ` do not lie in the solvable closure of `ℚ`**,
because the Galois group of this polynomial over `ℚ` is `S₅`. -/
theorem notMem_solvableClosure_rat_of_pow_five_sub_self_sub_one_eq_zero {E : Type*} [Field E]
    [Algebra ℚ E] {x : E} (hx : x ^ 5 - x - 1 = 0) : x ∉ solvableClosure ℚ E := fun h ↦ by
  have hlabel := hasGaloisLabel_X_pow_five_sub_X_sub_one
  have hsol := isSolvable_gal_minpoly_of_mem_solvableClosure h
  rw [← minpoly.eq_of_irreducible_of_monic hlabel.irreducible (by simpa using hx)
    (monic_X_pow_five_sub_X_sub_one.map _)] at hsol
  simp [hlabel.isSolvable_iff_ne_five_or_lt_three le_rfl] at hsol

/-- The maximal solvable extension of `ℚ` is not the field of all algebraic numbers. -/
theorem solvableClosure_rat_ne_top : solvableClosure ℚ (AlgebraicClosure ℚ) ≠ ⊤ := fun h ↦ by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ)
    (X ^ 5 - X - 1 : ℚ[X]) (by
      rw [show (X ^ 5 - X - 1 : ℚ[X]).degree = 5 by compute_degree!]; norm_num)
  exact notMem_solvableClosure_rat_of_pow_five_sub_self_sub_one_eq_zero (by simpa using hx)
    (h ▸ mem_top)

/-- The absolute Galois group of `ℚ` has a nontrivial element that acts trivially on the maximal
solvable extension of `ℚ`. -/
theorem not_injective_restrictNormalHom_solvableClosure_rat :
    ¬ Function.Injective (AlgEquiv.restrictNormalHom (solvableClosure ℚ (AlgebraicClosure ℚ)) :
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* _) := fun h ↦ by
  rw [← MonoidHom.ker_eq_bot_iff, IntermediateField.restrictNormalHom_ker] at h
  exact solvableClosure_rat_ne_top (IntermediateField.fixingSubgroup_eq_bot_iff.mp h)

end TauCeti
