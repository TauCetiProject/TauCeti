/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.FieldTheory.GaloisGroups.Cubic
import TauCeti.FieldTheory.GaloisGroups.NormalClosure
import TauCeti.FieldTheory.GaloisGroups.Quartic.Examples
import TauCeti.FieldTheory.IntermediateField.SquareRootTower.Galois
import TauCeti.FieldTheory.IntermediateField.SquareRootTower.NormalClosure

/-!
# Checks: towers of square roots over `ℚ`

A cube root of two lies in no field obtained from `ℚ` by successively adjoining square roots, so the
cube cannot be duplicated with ruler and compass. The root of unity `e ^ (2πi/17)` lies in such a
field and `e ^ (2πi/7)` does not, as for the regular polygons with `17` and `7` sides. A root of
`X ^ 4 + X + 1` lies in no such field either, although its degree `4` is a power of two: its
conjugates generate a field of degree `24`.
-/

open Polynomial

namespace TauCeti.Examples.SquareRootTower

/-- A cube root of two has degree three over `ℚ`, so it lies in no tower of square roots. -/
example {z : ℂ} (hz : z ^ 3 = 2) :
    ¬ ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧ z ∈ F := by
  rintro ⟨F, hF, hzF⟩
  obtain ⟨k, hk⟩ := hF.exists_natDegree_minpoly_eq_two_pow hzF
  rw [minpoly_eq_X_pow_three_sub_two hz,
    show (X ^ 3 - 2 : ℚ[X]).natDegree = 3 by compute_degree!] at hk
  obtain _ | k := k <;> omega

/-- The vertices of the regular `17`-gon are reached by successive square roots. -/
example : ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧
    Complex.exp (2 * Real.pi * Complex.I / (17 : ℕ)) ∈ F :=
  ((Complex.isPrimitiveRoot_exp 17 (by norm_num)).exists_isSquareRootTower_mem_iff
    (cyclotomic.irreducible_rat (by norm_num))).2 ⟨4, by decide⟩

/-- The vertices of the regular heptagon are not reached by successive square roots. -/
example : ¬ ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧
    Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ)) ∈ F := by
  rw [(Complex.isPrimitiveRoot_exp 7 (by norm_num)).exists_isSquareRootTower_mem_iff
    (cyclotomic.irreducible_rat (by norm_num)), show Nat.totient 7 = 6 by decide]
  rintro ⟨_ | _ | k, hk⟩ <;> omega

/-- A root of `X ^ 4 + X + 1` has degree four over `ℚ`, but it lies in no tower of square roots: the
Galois group of its minimal polynomial has order `24`, which is not a power of two. -/
example {z : ℂ} (hz : z ^ 4 + z + 1 = 0) :
    ¬ ∃ F : IntermediateField ℚ ℂ, F.IsSquareRootTower ∧ z ∈ F := by
  have hirr := irreducible_X_pow_four_add_X_add_one
  have hmin : minpoly ℚ z = X ^ 4 + X + 1 :=
    (minpoly.eq_of_irreducible_of_monic hirr (by simp [hz]) (by monicity!)).symm
  have hint : IsIntegral ℚ z := minpoly.ne_zero_iff.1 (hmin ▸ hirr.ne_zero)
  rw [IntermediateField.exists_isSquareRootTower_mem_iff_exists_finrank_normalClosure_eq_two_pow
    (IsAlgClosed.splits _)]
  rintro ⟨k, hk⟩
  rw [← (splittingFieldEquivNormalClosure hint (IsAlgClosed.splits _)).toLinearEquiv.finrank_eq,
    hmin, ← Gal.card_of_separable hirr.separable, natCard_gal_X_pow_four_add_X_add_one] at hk
  have h3 : 3 ∣ 2 ^ k := hk ▸ by norm_num
  exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)

end TauCeti.Examples.SquareRootTower
