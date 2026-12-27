/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Minpoly

/-!
# Square roots of units that are polynomials in the unit

Let `k` be an algebraically closed field of characteristic different from two and `x` a unit of a
`k`-algebra `A`, integral over `k`. The algebra need not be commutative. Then `x` is the square of
a polynomial in `x`. Such a square root commutes with everything that commutes with `x`, and it is
self-adjoint for every bilinear form for which `x` is self-adjoint. This is the form in which square
roots of endomorphisms are used to compare two bilinear forms.

Both assumptions on `k` and the assumption that `x` is a unit are needed: a nilpotent matrix with
square zero need not be a square, and in characteristic two a square of a polynomial in a unipotent
matrix `1 + N` with `N ^ 2 = 0` is a scalar.

## Main results

* `IsUnit.exists_aeval_sq_eq`: a unit integral over `k` is the square of a polynomial in it.

The case of a unipotent element, over any ring in which `2` is a unit, is
`IsNilpotent.exists_aeval_sq_eq_one_add`.
-/

public section

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k]

/-- Modulo a product of linear factors `X - a` with `a ≠ 0`, the variable `X` is a square. -/
private theorem exists_prod_X_sub_C_dvd_sq_sub_X (h2 : (2 : k) ≠ 0) (s : Multiset k)
    (hs : (0 : k) ∉ s) : ∃ p : k[X], (s.map fun a ↦ X - C a).prod ∣ p ^ 2 - X := by
  induction s using Multiset.induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    obtain ⟨p, q, hq⟩ := ih hs.2
    rw [Multiset.map_cons, Multiset.prod_cons]
    set f := (s.map fun a ↦ X - C a).prod
    -- Replacing `p` by `p + c f` replaces `q` by `q + 2 c p + c² f`. We choose `c` so that this has
    -- the root `a`. If `f a = 0`, then `(p a)² = a ≠ 0`, so the equation for `c` is not constant.
    obtain ⟨c, hc⟩ : ∃ c : k, f.eval a * c ^ 2 + 2 * p.eval a * c + q.eval a = 0 := by
      by_cases hf : f.eval a = 0
      · have hp : p.eval a ≠ 0 := fun hp ↦ hs.1 <| by
          simpa [hf, hp, eq_comm] using congrArg (eval a) hq
        exact ⟨-q.eval a / (2 * p.eval a), by rw [hf]; field_simp; ring⟩
      · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root
          (C (f.eval a) * X ^ 2 + C (2 * p.eval a) * X + C (q.eval a))
          (by rw [degree_quadratic hf]; decide)
        exact ⟨c, by simpa using hc⟩
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr
      (show IsRoot (q + 2 * C c * p + C c ^ 2 * f) a by
        simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_ofNat]
        linear_combination hc)
    exact ⟨p + C c * f, r, by linear_combination hq + f * hr⟩

namespace IsUnit

/-- **Square roots of units.** Over an algebraically closed field of characteristic different from
two, a unit of an algebra that is integral over the field is the square of a polynomial in it. -/
theorem exists_aeval_sq_eq {A : Type*} [Ring A] [Algebra k A] {x : A} (hx : IsUnit x)
    (hint : IsIntegral k x) (h2 : (2 : k) ≠ 0) : ∃ p : k[X], aeval x p ^ 2 = x := by
  have h0 : (0 : k) ∉ (minpoly k x).roots := fun h ↦
    minpoly.coeff_zero_ne_zero_of_mem_nonZeroDivisors hint hx.mem_nonZeroDivisors <| by
      simpa [coeff_zero_eq_eval_zero] using isRoot_of_mem_roots h
  obtain ⟨p, hp⟩ := exists_prod_X_sub_C_dvd_sq_sub_X h2 _ h0
  rw [← (IsAlgClosed.splits (minpoly k x)).eq_prod_roots_of_monic (minpoly.monic hint)] at hp
  exact ⟨p, by simpa [sub_eq_zero] using (minpoly.dvd_iff).mp hp⟩

end IsUnit
