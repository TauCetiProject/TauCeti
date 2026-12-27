/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic
-- The simple-root coordinates are defined there by a private half sum.
import all TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.Basic

/-!
# Bounds on the entries of a root of type `Dₙ`

The entries of a root `x` of type `Dₙ`, in the classical model, are `-1`, `0` or `1`. Their sum `S`
satisfies `|S| ≤ 2`, and `|S - 2 xᵢ| ≤ 2` for every `i`. The coordinates of `x` in the simple roots,
in the Bourbaki numbering, are partial sums of the entries, except at the last two nodes, where
twice the coordinate is `S - 2 xₙ₋₁` and `S`, with the entries numbered from `0`.

These bounds show that the coefficients of a root at the end nodes of the diagram, which are the
nodes `1`, `n - 1` and `n`, are `-1`, `0` or `1`. This is used to determine the minuscule
fundamental weights of type `Dₙ`.

## Main results

* `TauCeti.DynkinType.TypeDRoot.abs_apply_le_one`: the entries of a root are `-1`, `0` or `1`.
* `TauCeti.DynkinType.TypeDRoot.abs_sum_le_two` and
  `TauCeti.DynkinType.TypeDRoot.abs_sum_sub_two_mul_le_two`: the bounds on the sum of the entries.
* `TauCeti.DynkinType.typeDBourbakiSimpleRootCoordinates_of_add_two_lt`,
  `TauCeti.DynkinType.two_mul_typeDBourbakiSimpleRootCoordinates_of_add_two_eq` and
  `TauCeti.DynkinType.two_mul_typeDBourbakiSimpleRootCoordinates_of_add_one_eq`: the coordinates in
  the simple roots.
-/

public section

namespace TauCeti.DynkinType

variable {n : ℕ}

/-! ### The entries of a root -/

/-- The three bounds on the entries `xᵢ` and their sum `S`, by the shape of the root. -/
private theorem abs_typeDRoot_le (x : TypeDRoot n) (i : Fin n) :
    |x.val i| ≤ 1 ∧ |∑ j, x.val j| ≤ 2 ∧ |∑ j, x.val j - 2 * x.val i| ≤ 2 := by
  obtain ⟨a, c, hac, hx⟩ := TypeDRoot.exists_eq_single_sub_or_add_or_neg_add x
  have hac' : (a : ℕ) ≠ c := Fin.val_ne_of_ne hac
  rcases hx with hx | hx | hx <;> rw [hx] <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true] <;>
    simp only [Pi.single_apply, Fin.ext_iff, abs_le] <;>
    split_ifs <;> omega

/-- The entries of a root of type `Dₙ` are `-1`, `0` or `1`. -/
theorem TypeDRoot.abs_apply_le_one (x : TypeDRoot n) (i : Fin n) : |x.val i| ≤ 1 :=
  (abs_typeDRoot_le x i).1

/-- The sum of the entries of a root of type `Dₙ` is at most `2` in absolute value. -/
theorem TypeDRoot.abs_sum_le_two (x : TypeDRoot n) : |∑ i, x.val i| ≤ 2 := by
  obtain ⟨a, -⟩ := TypeDRoot.exists_eq_single_sub_or_add_or_neg_add x
  exact (abs_typeDRoot_le x a).2.1

/-- Changing the sign of one entry of a root of type `Dₙ` leaves the sum of the entries at most `2`
in absolute value. -/
theorem TypeDRoot.abs_sum_sub_two_mul_le_two (x : TypeDRoot n) (i : Fin n) :
    |∑ j, x.val j - 2 * x.val i| ≤ 2 :=
  (abs_typeDRoot_le x i).2.2

/-! ### The coordinates in the simple roots -/

/-- On the chain of the Bourbaki numbering except its last node, that is, for `k + 2 < n`, the
coefficients are the partial sums of the entries. -/
theorem typeDBourbakiSimpleRootCoordinates_of_add_two_lt (hn : 2 ≤ n) (v : Fin n → ℤ) {k : Fin n}
    (hk : (k : ℕ) + 2 < n) :
    typeDBourbakiSimpleRootCoordinates n hn v k = ∑ j ∈ Finset.Iic k, v j :=
  ite_eq_left hk

/-- At the last chain node of the Bourbaki numbering, twice the coefficient is the sum of the
entries minus twice the last entry. -/
theorem two_mul_typeDBourbakiSimpleRootCoordinates_of_add_two_eq (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i, v i)) {k : Fin n} (hk : (k : ℕ) + 2 = n) :
    2 * typeDBourbakiSimpleRootCoordinates n hn v k = ∑ i, v i - 2 * v ⟨n - 1, by omega⟩ := by
  rw [typeDBourbakiSimpleRootCoordinates, ite_eq_right (by omega), ite_eq_left (by omega), mul_sub,
    two_mul_typeDHalfTotal hv]

/-- At the last node of the Bourbaki numbering, twice the coefficient is the sum of the entries. -/
theorem two_mul_typeDBourbakiSimpleRootCoordinates_of_add_one_eq (hn : 2 ≤ n) {v : Fin n → ℤ}
    (hv : Even (∑ i, v i)) {k : Fin n} (hk : (k : ℕ) + 1 = n) :
    2 * typeDBourbakiSimpleRootCoordinates n hn v k = ∑ i, v i := by
  rw [typeDBourbakiSimpleRootCoordinates, ite_eq_right (by omega), ite_eq_right (by omega),
    two_mul_typeDHalfTotal hv]

end TauCeti.DynkinType
