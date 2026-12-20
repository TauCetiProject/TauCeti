/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Monotone labelling coefficients of Butcher trees

The coefficient of a tree in the Taylor derivative of the exact flow is
`α(t) = |t|! / (σ(t) γ(t))`. We prove that this division is exact and give a recursion
for the quotient. See J. C. Butcher, *Numerical Methods for Ordinary Differential
Equations*, 3rd ed., Theorem 305A, p. 155, and Hairer, Lubich and Wanner, *Geometric
Numerical Integration*, 2nd ed., (1.27), p. 58.

The root takes the smallest label. Group the remaining labels by the shape of the
child subtree in which they occur (`Nat.multinomial`). For each shape, partition its
labels into unordered blocks of equal size (`Nat.uniformBell`), then label each copy
independently. Grouping by shape keeps distinct children of the same order separate.
-/

public section

namespace TauCeti.ButcherTree

/-- The monotone labelling coefficient `α(t)` of a rooted tree. -/
noncomputable def monotoneLabelingCoeff (t : ButcherTree) : ℕ :=
  t.order.factorial / (t.symmetry * t.density)

theorem monotoneLabelingCoeff_def (t : ButcherTree) :
    t.monotoneLabelingCoeff = t.order.factorial / (t.symmetry * t.density) := (rfl)

private theorem node_factorial (s : Multiset ButcherTree)
    (ih : ∀ u ∈ s, u.symmetry * u.density * u.monotoneLabelingCoeff = u.order.factorial) :
    (node s).order.factorial = (node s).symmetry * (node s).density *
      (Nat.multinomial s.toFinset (fun u ↦ s.count u * u.order) *
        ∏ u ∈ s.toFinset, Nat.uniformBell (s.count u) u.order *
          u.monotoneLabelingCoeff ^ s.count u) := by
  have blocks : ∀ u ∈ s.toFinset, (s.count u * u.order).factorial =
      (u.symmetry ^ s.count u * (s.count u).factorial * u.density ^ s.count u) *
        (Nat.uniformBell (s.count u) u.order * u.monotoneLabelingCoeff ^ s.count u) := by
    intro u hu
    rw [← Nat.uniformBell_mul_eq _ (Nat.ne_of_gt u.one_le_order),
      ← ih u (Multiset.mem_toFinset.mp hu), mul_pow, mul_pow]
    ac_rfl
  rw [symmetry_node, density_node, order_node, Nat.add_comm 1, Nat.factorial_succ]
  simp only [Finset.sum_multiset_map_count, smul_eq_mul, Finset.prod_multiset_map_count]
  rw [← Nat.multinomial_spec, Finset.prod_congr rfl blocks]
  simp only [Finset.prod_mul_distrib, mul_assoc, mul_left_comm, mul_comm]

/-- The monotone labelling coefficient clears the symmetry and density factors exactly. -/
theorem symmetry_mul_density_mul_monotoneLabelingCoeff (t : ButcherTree) :
    t.symmetry * t.density * t.monotoneLabelingCoeff = t.order.factorial := by
  induction t using induction_on with
  | h s ih =>
    rw [monotoneLabelingCoeff_def]
    exact Nat.mul_div_cancel' ⟨_, node_factorial s ih⟩

/-- The monotone labelling coefficient is positive for every tree. -/
theorem monotoneLabelingCoeff_pos (t : ButcherTree) : 0 < t.monotoneLabelingCoeff := by
  have h := t.order.factorial_pos
  rw [← t.symmetry_mul_density_mul_monotoneLabelingCoeff] at h
  exact pos_of_mul_pos_right h (Nat.zero_le _)

/-- The symmetry times the density divides the factorial of the order (Butcher, 305A). -/
theorem symmetry_mul_density_dvd_factorial (t : ButcherTree) :
    t.symmetry * t.density ∣ t.order.factorial :=
  ⟨_, t.symmetry_mul_density_mul_monotoneLabelingCoeff.symm⟩

/-- Recursion for the coefficient, partitioning labels among copies of each child shape. -/
@[simp] theorem monotoneLabelingCoeff_node (s : Multiset ButcherTree) :
    (node s).monotoneLabelingCoeff =
      Nat.multinomial s.toFinset (fun u ↦ s.count u * u.order) *
        ∏ u ∈ s.toFinset, Nat.uniformBell (s.count u) u.order *
          u.monotoneLabelingCoeff ^ s.count u := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (node s).symmetry_pos (node s).density_pos)
  rw [symmetry_mul_density_mul_monotoneLabelingCoeff]
  exact node_factorial s fun u _ ↦ u.symmetry_mul_density_mul_monotoneLabelingCoeff

end TauCeti.ButcherTree
