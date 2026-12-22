/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DeepCost
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Edge.Restriction
import TauCeti.Algebra.CharP.LocalRing

/-!
# The determinant of an edge restriction against the divisor constant

The split inclusion of `TauCeti.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`
bounds the determinant of the square factor of an edge restriction by the summed dimensions of
the deep forms over the residue field, truncated at any common bound for the depths. When the
residue field has characteristic `p` and `2 * r ≤ k`, those dimensions add up to at most the divisor
constant times the number of exponents, and the bound becomes one that no longer mentions the deep
forms. This is the case where the square root `w` of `p` is not a unit. When `w` is a unit the
residue characteristic is not `p` and the dimension bound is not available, but the determinant, a
divisor of a power of `w`, is already a unit, so the same divisibility holds.

This is `New.FrobeniusCycle.IsLargeDegree.exists_basis_det_dvd` in
[lsernau/grh-lean, `New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean`][short-proof],
which assumes a large degree where only `2 * r ≤ k` is needed.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/ElementaryDivisors/ElementaryDivisorTheorem.lean
-/

public section

open IsLocalRing Matrix TauCeti.GeneralLinear

namespace TauCeti.FrobeniusCycle

variable {W R X E : Type*} [CommRing W] [IsLocalRing W] [CommRing R] [IsLocalRing R]
  [PreValuationRing R] [Fintype X] [DecidableEq X] [Fintype E] {N k : ℕ}
  (T : FrobeniusCycle W R N) (n r : ℕ) (src : E → X) (g : E → GL (Fin k) W)

/-- **The determinant bound for the origin functions.** Let `T` be a Frobenius cycle over a local
prevaluation ring `R` in which the square root `w` of `p` is regular, and let `2 * r ≤ k`. The edge
`e` has the origin `src e` and the change of basis `g e`, and every right parahoric coset is
represented at each origin (`hcover`). Then the edge restriction of the integral functions on
origins factors as `Q * D` with `Q` a split inclusion whose image is exactly the origin functions,
and the determinant of the square factor `D` divides a power of `w`, whose exponent is the number
of origins times the integer part of the product of the divisor constant and the number of
exponents. -/
theorem exists_originFunctions_factorization_det_dvd_pow_divisorConstant (hk : 2 * r ≤ k)
    (hw : IsLeftRegular T.w)
    (hcover : ∀ (x : X) (a : GL (Fin k) W), ∃ e, src e = x ∧
      a * (g e)⁻¹ ∈ parahoricSubgroup (twoBlockLabel r) (maximalIdeal W)) :
    ∃ (Q : Matrix (E × Exponent N k n) (X × Exponent N k n) R)
      (L : Matrix (X × Exponent N k n) (E × Exponent N k n) R)
      (D : Matrix (X × Exponent N k n) (X × Exponent N k n) R),
      L * Q = 1 ∧ T.edgeRestriction n r src g = Q * D ∧
      Q.mulVecLin.range = T.originFunctions n r src g ∧
      D.det ∣ T.w ^ (Fintype.card X *
        ⌊T.divisorConstant k n r * Fintype.card (Exponent N k n)⌋₊) := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun β : Exponent N k n ↦ T.depth r β.val
  obtain ⟨Q, L, D, hL, hD, hrange, hdet⟩ :=
    T.exists_originFunctions_factorization_det_dvd n r src g hw hcover hB
  refine ⟨Q, L, D, hL, hD, hrange, ?_⟩
  -- A unit `w` bounds the determinant already, and otherwise `p` is a residue characteristic.
  by_cases hu : IsUnit T.w
  · exact (isUnit_of_dvd_unit hdet (hu.pow _)).dvd
  have hp : (T.p : R) ∈ maximalIdeal R := by
    rw [← T.w_sq, pow_two]
    exact Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).mpr hu)
  have : CharP (ResidueField R) (T.map (residue R)).p := by
    simpa only [map_p] using (charP_residueField_iff T.prime).mpr hp
  refine hdet.trans (pow_dvd_pow _ (Nat.mul_le_mul_left _ (Nat.le_floor ?_)))
  simpa only [Nat.cast_sum, map_divisorConstant] using
    (T.map (residue R)).sum_finrank_deepForms_le (k := k) n hk B

end TauCeti.FrobeniusCycle
