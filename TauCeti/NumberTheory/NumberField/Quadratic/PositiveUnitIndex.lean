/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.PositiveUnitIndex
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# The positive unit square index in real quadratic fields

For a real quadratic field the index of the squares in the totally positive units
is one if there is a unit of norm minus one, and two otherwise. This is the index
that compares the projective Hilbert modular groups of determinant one and of
totally positive unit determinant at level one (Assaf et al., *A database of basic
numerical invariants of Hilbert modular surfaces*, §2.1).
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

open scoped Classical in
/-- The positive unit square index of a real quadratic field, decided by the
solvability of the negative norm equation in integer units. -/
theorem square_relIndex_totallyPositiveIntegerUnits_of_finrank_eq_two
    (hK : Module.finrank ℚ K = 2) :
    (Subgroup.square (𝓞 K)ˣ).relIndex totallyPositiveIntegerUnits =
      if ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 then 1 else 2 := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hd : 0 < d := by
    refine lt_of_le_of_ne (le_of_not_gt fun hneg ↦ ?_) hsf.ne_zero.symm
    have := (isTotallyComplex_iff_neg_of_minpoly_eq_X_sq_sub_C hmin hgen).mpr hneg
    have h := IsTotallyReal.finrank K
    rw [hK, IsTotallyComplex.nrRealPlaces_eq_zero] at h
    contradiction
  rw [square_relIndex_totallyPositiveIntegerUnits, IsTotallyReal.nrComplexPlaces_eq_zero,
    pow_zero, mul_one]
  split
  next hu =>
    have hinj := (NumberField.NarrowClassGroup.toClassGroup_injective_iff_exists_norm_eq_neg_one
      hmin hgen hd).mpr hu
    rw [(MonoidHom.ker_eq_bot_iff _).mpr hinj, Subgroup.card_bot]
  next hu =>
    exact NarrowClassGroup.card_ker_toClassGroup_eq_two_of_forall_norm_ne_neg_one
      hmin hgen hd (not_exists.mp hu)

end TauCeti.NumberField
