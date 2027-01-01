/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.PerfectMatching.CircleGraph
public import TauCeti.Combinatorics.PlanarMatching.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The circle count of crossingless matchings

A planar matching `a` of `2 n` points is a crossingless matching, drawn as `n` disjoint cups below
a horizontal line. For two of them, `a` and `b`, reflecting the cups of `b` to caps above the line
and gluing them on top of `a` gives a closed diagram, `W(b) a` in Khovanov's notation, whose
circles are the components of the circle graph `TauCeti.PerfectMatching.circleGraph a b`. Their
number `c(a, b) = TauCeti.PerfectMatching.circleCount a b` indexes the summands
`A ^ {⊗ c(a, b)}` of Khovanov's arc algebra, and this file proves the calculus of it that the arc
algebra needs.

* `c(a, a) = n`, `c(a, b) ≤ n`, with equality exactly when `a = b`, and `c` is invariant under
  simultaneous rotation and simultaneous reflection.
* The **triangle inequality** `c(a, b) + c(b, c) ≤ n + c(a, c)`.
* The **parity rule** `c(a, b) + c(b, c) ≡ n + c(a, c) (mod 2)`. Together with the triangle
  inequality it says that `(n + c(a, c) - c(a, b) - c(b, c)) / 2` is a natural number: in the
  multiplication `1_c H 1_b ⊗ 1_b H 1_a → 1_c H 1_a` of the arc algebra it is the number of
  splits among the `n` saddles. The parity rule needs planarity: each arc of a crossingless
  matching joins an even point to an odd one, so the even points are a common transversal of all
  crossingless matchings, and `TauCeti.PerfectMatching.circleCount_add_circleCount_modEq`
  applies. It fails for the three perfect matchings of four points, one of which crosses
  (`TauCeti.PerfectMatching.not_circleCount_add_circleCount_modEq_fin_four`).
* A **parity function**: `n - c(a, b) ≡ p(a) + p(b) (mod 2)` for `p(a) = n - c(a, a₀)` and any
  fixed `a₀`, which makes every summand of the arc algebra homogeneous of a single parity.

## Main results

* `TauCeti.PlanarMatching.circleCount_self`, `TauCeti.PlanarMatching.circleCount_le`,
  `TauCeti.PlanarMatching.circleCount_eq_iff`: `c(a, a) = n` and `c(a, b) ≤ n`, with equality
  exactly when `a = b`.
* `TauCeti.PlanarMatching.circleCount_rotate`, `TauCeti.PlanarMatching.circleCount_reflect`:
  invariance under rotation and reflection.
* `TauCeti.PlanarMatching.circleCount_add_circleCount_le`: the triangle inequality.
* `TauCeti.PlanarMatching.circleCount_add_circleCount_modEq`: the parity rule.
* `TauCeti.PlanarMatching.natCast_sub_circleCount_eq_add`, `TauCeti.PlanarMatching.exists_parity`:
  the parity function.

## References

* M. Khovanov, *A functor-valued invariant of tangles*, Algebr. Geom. Topol. 2 (2002), 665–741,
  §2.4.
* M. Khovanov, *Crossingless matchings and the cohomology of (n,n) Springer varieties*, Commun.
  Contemp. Math. 6 (2004), 561–577, §3.
-/

public section

open Finset

namespace TauCeti

namespace PlanarMatching

variable {k n : ℕ}

/-- **The even points are a transversal of every planar matching**: each arc joins an even point
to an odd one. -/
theorem isInvolutionTransversal_filter_even (a : PlanarMatching k) :
    IsInvolutionTransversal a.val.val univ {i : Fin k | Even (i : ℕ)} := by
  refine ⟨subset_univ _, fun i _ ↦ ?_⟩
  have h := a.odd_val_add_val_apply i
  rw [Nat.odd_add] at h
  simp only [mem_filter, mem_univ, true_and]
  rw [← Nat.not_odd_iff_even, h]

/-- A closed diagram `W(a) a` has one circle for each arc of `a`. -/
@[simp]
theorem circleCount_self (a : PlanarMatching (2 * n)) : a.val.circleCount a.val = n := by
  have h := a.val.two_mul_circleCount_self
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- A closed diagram `W(b) a` on `2 n` points has at most `n` circles. -/
theorem circleCount_le (a b : PlanarMatching (2 * n)) : a.val.circleCount b.val ≤ n := by
  have h := a.val.two_mul_circleCount_le b.val
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- A closed diagram `W(b) a` on `2 n` points has `n` circles exactly when `a = b`. -/
theorem circleCount_eq_iff {a b : PlanarMatching (2 * n)} :
    a.val.circleCount b.val = n ↔ a = b := by
  rw [← Subtype.ext_iff.symm, ← PerfectMatching.two_mul_circleCount_eq_card_iff,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Rotating both matchings does not change the number of circles. -/
theorem circleCount_rotate (a b : PlanarMatching k) :
    (rotate k a).val.circleCount (rotate k b).val = a.val.circleCount b.val := by
  rw [coe_rotate_apply, coe_rotate_apply, PerfectMatching.circleCount_congr]

/-- Reflecting both matchings does not change the number of circles. -/
theorem circleCount_reflect (a b : PlanarMatching k) :
    (reflect k a).val.circleCount (reflect k b).val = a.val.circleCount b.val := by
  rw [coe_reflect_apply, coe_reflect_apply, PerfectMatching.circleCount_congr]

/-- **The triangle inequality of the circle count**: `c(a, b) + c(b, c) ≤ n + c(a, c)`. -/
theorem circleCount_add_circleCount_le (a b c : PlanarMatching (2 * n)) :
    a.val.circleCount b.val + b.val.circleCount c.val ≤ n + a.val.circleCount c.val := by
  have h := a.val.two_mul_circleCount_add_two_mul_circleCount_le b.val c.val
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- **The parity rule of the circle count**: `c(a, b) + c(b, c) ≡ n + c(a, c) (mod 2)`. With the
triangle inequality, `(n + c(a, c) - c(a, b) - c(b, c)) / 2` is a natural number. -/
theorem circleCount_add_circleCount_modEq (a b c : PlanarMatching (2 * n)) :
    a.val.circleCount b.val + b.val.circleCount c.val ≡ n + a.val.circleCount c.val [MOD 2] := by
  have ha := isInvolutionTransversal_filter_even a
  have hcard := ha.two_mul_card (fun i _ ↦ mem_univ _) fun i _ ↦ a.val.apply_apply i
  rw [card_univ, Fintype.card_fin] at hcard
  have h := PerfectMatching.circleCount_add_circleCount_modEq ha
    (isInvolutionTransversal_filter_even b) (isInvolutionTransversal_filter_even c)
  rwa [show #{i : Fin (2 * n) | Even (i : ℕ)} = n by omega] at h

/-- **The parity function of crossingless matchings.** For every crossingless matching `a₀`, the
function `p(a) = n - c(a, a₀)` satisfies `n - c(a, b) ≡ p(a) + p(b) (mod 2)`. -/
theorem natCast_sub_circleCount_eq_add (a₀ a b : PlanarMatching (2 * n)) :
    (n : ZMod 2) - a.val.circleCount b.val =
      (n - a.val.circleCount a₀.val) + (n - b.val.circleCount a₀.val) := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (circleCount_add_circleCount_modEq a a₀ b)
  rw [PerfectMatching.circleCount_comm a₀.val] at h
  push_cast at h
  linear_combination h

/-- There is a function `p` on the crossingless matchings of `2 n` points with
`n - c(a, b) ≡ p(a) + p(b) (mod 2)` for all `a` and `b`. -/
theorem exists_parity (n : ℕ) :
    ∃ p : PlanarMatching (2 * n) → ZMod 2, ∀ a b,
      (n : ZMod 2) - a.val.circleCount b.val = p a + p b :=
  let a₀ := cast (two_mul n).symm (nested n)
  ⟨fun a ↦ n - a.val.circleCount a₀.val, natCast_sub_circleCount_eq_add a₀⟩

end PlanarMatching

end TauCeti
