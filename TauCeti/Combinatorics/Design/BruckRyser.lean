/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Design.BruckRyserChowla
public import TauCeti.Combinatorics.Design.ProjectivePlane
import TauCeti.NumberTheory.SumTwoSquares

/-!
# The Bruck–Ryser theorem

If a finite projective plane has order `q ≡ 1` or `2 (mod 4)`, then `q` is a sum of two squares.
In particular there is no projective plane of order `6`.

More generally, for a symmetric `2`-`(v, k, 1)` design with `v ≡ 3 (mod 4)` the number `k - 1` is
a sum of two squares. This is the case `ℓ = 1` of the Bruck–Ryser–Chowla theorem
(`TauCeti.Design.IsSymmetricDesign.exists_brc_solution`): the equation `x² + z² = (k - 1) y²` has
an integer solution other than `0`, necessarily with `y ≠ 0`, so `k - 1` is a sum of two rational
squares, hence of two natural squares (`Nat.eq_sq_add_sq_iff_rat`). A projective plane of order
`q` is a symmetric `2`-`(q² + q + 1, q + 1, 1)` design, and `q² + q + 1 ≡ 3 (mod 4)` exactly when
`q ≡ 1` or `2 (mod 4)`.

## Main results

* `TauCeti.Design.IsSymmetricDesign.exists_eq_sq_add_sq`: for a symmetric `2`-`(v, k, 1)` design
  with `v ≡ 3 (mod 4)`, `k - 1` is a sum of two squares.
* `TauCeti.Design.exists_eq_sq_add_sq_of_projectivePlane`: **the Bruck–Ryser theorem**.
* `TauCeti.Design.projectivePlane_order_ne_six`: no projective plane of order `6`.

## References

* R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective planes*, Canadian
  Journal of Mathematics 1 (1949), 88–93.
* A. E. Brouwer and H. Van Maldeghem, *Strongly Regular Graphs*, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1, p. 201.

The proof of `projectivePlane_order_ne_six` is adapted from B. Braams, `lean-ASGT`,
`ASGT/StronglyRegularGraphsAndDesigns/BruckRyserChowla.lean` (`projectivePlane_order_ne_six`),
<https://github.com/bjbraams/lean-ASGT>.
-/

public section

namespace TauCeti.Design

variable {P L : Type*}

/-- **The Bruck–Ryser condition for `ℓ = 1`.** If a symmetric `2`-`(v, k, 1)` design exists and
`v ≡ 3 (mod 4)`, then `k - 1` is a sum of two squares. -/
theorem IsSymmetricDesign.exists_eq_sq_add_sq {inc : P → L → Prop} {v k : ℕ}
    (h : IsSymmetricDesign inc v k 1) (hv : v % 4 = 3) : ∃ a b : ℕ, k - 1 = a ^ 2 + b ^ 2 := by
  have hk : 1 < k := h.lt
  obtain ⟨x, y, z, hne, hxyz⟩ := h.exists_brc_solution (Nat.odd_iff.2 (by omega))
  rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))] at hxyz
  have hsum : x ^ 2 + z ^ 2 = ((k : ℤ) - 1) * y ^ 2 := by linear_combination hxyz
  -- `y = 0` would force `x² + z² = 0`, so `x = z = 0`.
  have hy : y ≠ 0 := by
    rintro rfl
    exact hne ⟨by nlinarith [sq_nonneg z], rfl, by nlinarith [sq_nonneg x]⟩
  refine Nat.eq_sq_add_sq_iff_rat.2 ⟨x / y, z / y, ?_⟩
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have hq : (x : ℚ) ^ 2 + (z : ℚ) ^ 2 = ((k - 1 : ℕ) : ℚ) * (y : ℚ) ^ 2 := by
    push_cast [Nat.cast_sub hk.le]
    exact_mod_cast hsum
  field_simp
  linear_combination -hq

variable [Membership P L]

/-- **The Bruck–Ryser theorem.** If a projective plane with finitely many points has order
`q ≡ 1` or `2 (mod 4)`, then `q` is a sum of two squares. -/
theorem exists_eq_sq_add_sq_of_projectivePlane [Finite P] [Configuration.ProjectivePlane P L]
    (hq : Configuration.ProjectivePlane.order P L % 4 = 1 ∨
      Configuration.ProjectivePlane.order P L % 4 = 2) :
    ∃ a b : ℕ, Configuration.ProjectivePlane.order P L = a ^ 2 + b ^ 2 := by
  set q := Configuration.ProjectivePlane.order P L
  have hv : (q ^ 2 + q + 1) % 4 = 3 := by
    rw [Nat.add_mod, Nat.add_mod (q ^ 2), Nat.pow_mod]
    rcases hq with hq | hq <;> rw [hq]
  simpa using (isSymmetricDesign_of_projectivePlane (P := P) (L := L)).exists_eq_sq_add_sq hv

/-- **There is no projective plane of order `6`**: `6 ≡ 2 (mod 4)` is not a sum of two squares. -/
theorem projectivePlane_order_ne_six [Finite P] [Configuration.ProjectivePlane P L] :
    Configuration.ProjectivePlane.order P L ≠ 6 := by
  intro h6
  obtain ⟨a, b, hab⟩ := exists_eq_sq_add_sq_of_projectivePlane (P := P) (L := L) (by omega)
  rw [h6] at hab
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  interval_cases a <;> interval_cases b <;> omega

end TauCeti.Design
