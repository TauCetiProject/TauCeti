/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Analysis.Spline.CurrySchoenberg
public import TauCeti.Analysis.Spline.FunctionSpace
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Spline.BSpline.DividedDifference
import TauCeti.Data.Fin.Crossing

/-!
# The B-spline basis of the spline functions on an interval

Let `t` be an extended partition for the breakpoints `x 0 < x 1 < ⋯ < x (K + 1)`, the degree `n`
and the interior multiplicities `mult i ≤ n + 1`, and put `a = x 0`, `b = x (K + 1)` and
`N = n + 1 + ∑ i, mult i`. The theorem of Curry and Schoenberg (`TauCeti.curry_schoenberg`) says
that the polynomial pieces of the B-splines `N_{0,n}, …, N_{N-1,n}` form a basis of the spline
space. This file states it for functions on the closed interval `[a, b]`: the B-splines restricted
to `[a, b]` form a basis of the spline functions of `TauCeti.splineFunctionSpace`, are nonnegative,
and sum to `1`.

The B-splines are continuous from the right, so the right end point `b` needs care. The `n + 1`
right boundary knots are `t N, …, t (N + n)`, and all of them are at least `b`.

* If the last one exceeds `b`, the basis functions are the restrictions of the B-splines to
  `[a, b]`.
* If all of them equal `b`, every B-spline `N_{j,n}`, `j < N`, vanishes at `b`. The basis functions
  are then the restrictions of the B-splines, except that the last one takes at `b` its limit from
  the left, which is `1`.

In both cases the value of a basis function at `b` is the limit from the left of its B-spline.

## Main definitions

* `TauCeti.bSplineBasis`: the B-spline basis of the spline functions on `[x 0, x (K + 1)]`.

## Main statements

* `TauCeti.coe_bSplineBasis_eq_domRestrict_of_lt`: if the last right boundary knot exceeds
  `x (K + 1)`, the basis consists of the restrictions of the B-splines.
* `TauCeti.coe_bSplineBasis_eq_domRestrict_of_ne_last`, `TauCeti.coe_bSplineBasis_last`: the basis
  when all right boundary knots equal `x (K + 1)`.
* `TauCeti.tendsto_bSpline_bSplineBasis_right`: the values at the right end point are the limits
  from the left of the B-splines.
* `TauCeti.coe_bSplineBasis_nonneg`, `TauCeti.sum_coe_bSplineBasis`: the basis functions are
  nonnegative and sum to `1`.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  Theorem 4.9 and Corollary 4.10.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {n K : ℕ} {mult : Fin K → ℕ} {t : ℕ → ℝ} {x : Fin (K + 2) → ℝ}

/-- **The B-spline basis of the spline functions.** For an extended partition `t` for strictly
increasing breakpoints `x` with multiplicities `mult i ≤ n + 1`, the functions on
`[x 0, x (K + 1)]` with the polynomial pieces of the `n + 1 + ∑ i, mult i` B-splines `N_{j,n}` form
a basis of the spline functions of degree `n`. They agree with the B-splines on `[x 0, x (K + 1))`
(`TauCeti.bSplineBasis_apply_of_lt`), and at `x (K + 1)` they take the limits of the B-splines from
the left (`TauCeti.tendsto_bSpline_bSplineBasis_right`). -/
noncomputable def bSplineBasis (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    Module.Basis (Fin (n + 1 + ∑ i, mult i)) ℝ (splineFunctionSpace n K x mult) :=
  (Module.Basis.span (linearIndependent_bSplinePieces hx hmult ht)).map
    ((LinearEquiv.ofEq _ _ (span_bSplinePieces hx hmult ht)).trans (splineFunctionEquiv n hx mult))

/-- The basis function `j` is the function with the polynomial pieces of the B-spline `N_{j,n}`. -/
theorem coe_bSplineBasis (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) (j : Fin (n + 1 + ∑ i, mult i)) :
    (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) =
      splineEval x (bSplinePieces t n K mult j) := by
  simp [bSplineBasis, Module.Basis.span_apply]

/-- To the left of the right end point, the basis functions are the B-splines. -/
theorem bSplineBasis_apply_of_lt (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) (j : Fin (n + 1 + ∑ i, mult i))
    {z : Icc (x 0) (x (Fin.last (K + 1)))} (hz : (z : ℝ) < x (Fin.last (K + 1))) :
    (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) z = bSpline t n j z := by
  obtain ⟨j', hj'⟩ := Fin.exists_castSucc_le_and_lt_succ x z.property.1 hz
  rw [coe_bSplineBasis, splineEval_apply_of_mem_Ico hx.monotone _ hj',
    ht.bSpline_eq_eval_bSplinePieces hx.monotone j hj']

/-- The value of a basis function at the right end point `x (K + 1)` is the limit from the left of
its B-spline. -/
theorem tendsto_bSpline_bSplineBasis_right (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) (j : Fin (n + 1 + ∑ i, mult i)) :
    Tendsto (bSpline t n j) (𝓝[<] x (Fin.last (K + 1)))
      (𝓝 ((bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ)
        ⟨x (Fin.last (K + 1)), right_mem_Icc.2 (hx.monotone (Fin.zero_le _))⟩)) := by
  rw [coe_bSplineBasis, splineEval_apply_of_le _ (hx.monotone (Fin.le_last _))]
  refine ((Polynomial.continuous _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hK : x (Fin.last K).castSucc < x (Fin.last (K + 1)) := hx (Fin.castSucc_lt_last _)
  filter_upwards [Ico_mem_nhdsLT hK] with z hz
  exact (ht.bSpline_eq_eval_bSplinePieces hx.monotone j (j' := Fin.last K) hz).symm

/-- The basis functions are nonnegative. -/
theorem coe_bSplineBasis_nonneg (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) (j : Fin (n + 1 + ∑ i, mult i)) :
    0 ≤ (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) := by
  intro z
  obtain hz | hz := z.property.2.lt_or_eq
  · rw [bSplineBasis_apply_of_lt hx hmult ht j hz]
    exact bSpline_nonneg ht.monotone n j z
  · obtain rfl : z = ⟨_, right_mem_Icc.2 (hx.monotone (Fin.zero_le _))⟩ := Subtype.ext hz
    exact ge_of_tendsto' (tendsto_bSpline_bSplineBasis_right hx hmult ht j)
      (bSpline_nonneg ht.monotone n j)

/-- **Partition of unity.** The basis functions sum to `1` on the closed interval
`[x 0, x (K + 1)]`. -/
theorem sum_coe_bSplineBasis (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) :
    ∑ j, (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) = 1 := by
  have hsum {z : ℝ} (hz : z ∈ Ico (x 0) (x (Fin.last (K + 1)))) :
      ∑ j : Fin (n + 1 + ∑ i, mult i), bSpline t n j z = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => bSpline t n j z)]
    exact sum_bSpline_eq_one ht.monotone ⟨ht.left.trans hz.1, hz.2.trans_le ht.right⟩
  ext z
  rw [Finset.sum_apply, Pi.one_apply]
  obtain hz | hz := z.property.2.lt_or_eq
  · simp_rw [bSplineBasis_apply_of_lt hx hmult ht _ hz]
    exact hsum ⟨z.property.1, hz⟩
  · obtain rfl : z = ⟨_, right_mem_Icc.2 (hx.monotone (Fin.zero_le _))⟩ := Subtype.ext hz
    refine tendsto_nhds_unique
      (tendsto_finsetSum _ fun j _ => tendsto_bSpline_bSplineBasis_right hx hmult ht j)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT (hx (Fin.last_pos (n := K)))] with z hz
    exact (hsum hz).symm

/-! ### The values at the right end point -/

/-- The B-spline `N_{j,n}` is continuous at the right end point `x (K + 1)` if
`j < n + ∑ i, mult i` or if the last right boundary knot exceeds `x (K + 1)`. -/
private theorem continuousAt_bSpline_right (hx : StrictMono x)
    (ht : IsExtendedPartition t n K x mult) {j : ℕ}
    (h : j < n + ∑ i, mult i ∨ x (Fin.last (K + 1)) < t (n + 1 + ∑ i, mult i + n)) :
    ContinuousAt (bSpline t n j) (x (Fin.last (K + 1))) := by
  set N := n + 1 + ∑ i, mult i
  -- The knots equal to `x (K + 1)` have indices at least `N`.
  have hN {a : ℕ} (ha : t a = x (Fin.last (K + 1))) : N ≤ a := by
    have hlt : t (n + ∑ i, mult i) < t a := by
      rw [ha, ← pieceKnot_last]
      exact (ht.knot_pieceKnot_le hx.monotone (Fin.last K)).trans_lt (hx (Fin.castSucc_lt_last _))
    have := ht.monotone.reflect_lt hlt
    omega
  refine continuousAt_bSpline ht.monotone n j ?_
  calc Finset.card {a ∈ Finset.range (n + 2) | t (j + a) = x (Fin.last (K + 1))}
      ≤ Finset.card (Finset.Ico N (N + n)) := by
        refine Finset.card_le_card_of_injOn (j + ·) (fun a ha => ?_) (add_right_injective j).injOn
        obtain ⟨han, hta⟩ := Finset.mem_filter.1 ha
        rw [Finset.mem_range] at han
        have hlt : j + a < N + n := by
          obtain h | h := h
          · omega
          · exact ht.monotone.reflect_lt (hta ▸ h)
        exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hN hta, hlt⟩)
    _ = n := by simp

/-- A basis function whose B-spline is continuous at the right end point is the restriction of
the B-spline. -/
private theorem coe_bSplineBasis_eq_domRestrict_of_continuousAt (hx : StrictMono x)
    (hmult : ∀ i, mult i ≤ n + 1) (ht : IsExtendedPartition t n K x mult)
    {j : Fin (n + 1 + ∑ i, mult i)}
    (h : ContinuousAt (bSpline t n j) (x (Fin.last (K + 1)))) :
    (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) =
      (Icc (x 0) (x (Fin.last (K + 1)))).domRestrict (bSpline t n j) := by
  ext z
  rw [domRestrict_apply]
  obtain hz | hz := z.property.2.lt_or_eq
  · exact bSplineBasis_apply_of_lt hx hmult ht j hz
  · obtain rfl : z = ⟨_, right_mem_Icc.2 (hx.monotone (Fin.zero_le _))⟩ := Subtype.ext hz
    exact tendsto_nhds_unique (tendsto_bSpline_bSplineBasis_right hx hmult ht j)
      (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Curry–Schoenberg for functions, last knot beyond the interval.** If the last right boundary
knot `t (N + n)`, `N = n + 1 + ∑ i, mult i`, exceeds the right end point `x (K + 1)`, the B-splines
`N_{0,n}, …, N_{N-1,n}` restricted to `[x 0, x (K + 1)]` are the basis `TauCeti.bSplineBasis` of the
spline functions. -/
theorem coe_bSplineBasis_eq_domRestrict_of_lt (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult)
    (h : x (Fin.last (K + 1)) < t (n + 1 + ∑ i, mult i + n)) (j : Fin (n + 1 + ∑ i, mult i)) :
    (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) =
      (Icc (x 0) (x (Fin.last (K + 1)))).domRestrict (bSpline t n j) :=
  coe_bSplineBasis_eq_domRestrict_of_continuousAt hx hmult ht
    (continuousAt_bSpline_right hx ht (.inr h))

/-- Every basis function except the last is the restriction of its B-spline to
`[x 0, x (K + 1)]`, wherever the right boundary knots are. -/
theorem coe_bSplineBasis_eq_domRestrict_of_ne_last (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult) {j : Fin (n + 1 + ∑ i, mult i)}
    (hj : (j : ℕ) ≠ n + ∑ i, mult i) :
    (bSplineBasis hx hmult ht j : Icc (x 0) (x (Fin.last (K + 1))) → ℝ) =
      (Icc (x 0) (x (Fin.last (K + 1)))).domRestrict (bSpline t n j) :=
  coe_bSplineBasis_eq_domRestrict_of_continuousAt hx hmult ht
    (continuousAt_bSpline_right hx ht (.inl (by omega)))

/-- **Curry–Schoenberg for functions, clamped right end.** If all right boundary knots equal the
right end point `x (K + 1)`, the last basis function is the restriction of the last B-spline to
`[x 0, x (K + 1)]` with its value `0` at `x (K + 1)` replaced by its limit from the left, which is
`1`. The other basis functions are restrictions of B-splines by
`TauCeti.coe_bSplineBasis_eq_domRestrict_of_ne_last`. -/
theorem coe_bSplineBasis_last (hx : StrictMono x) (hmult : ∀ i, mult i ≤ n + 1)
    (ht : IsExtendedPartition t n K x mult)
    (h : t (n + 1 + ∑ i, mult i + n) = x (Fin.last (K + 1))) :
    (bSplineBasis hx hmult ht ⟨n + ∑ i, mult i, by omega⟩ :
        Icc (x 0) (x (Fin.last (K + 1))) → ℝ) =
      (Icc (x 0) (x (Fin.last (K + 1)))).domRestrict
        (Function.update (bSpline t n (n + ∑ i, mult i)) (x (Fin.last (K + 1))) 1) := by
  ext z
  rw [domRestrict_apply]
  obtain hz | hz := z.property.2.lt_or_eq
  · rw [Function.update_of_ne hz.ne, bSplineBasis_apply_of_lt hx hmult ht _ hz]
  · -- All other basis functions vanish at the right end point, and the sum is `1`.
    have hsum := congrFun (sum_coe_bSplineBasis hx hmult ht) z
    rw [Finset.sum_apply, Pi.one_apply, Fintype.sum_eq_single ⟨n + ∑ i, mult i, by omega⟩] at hsum
    · rw [hz, Function.update_self, hsum]
    · intro j hj
      rw [coe_bSplineBasis_eq_domRestrict_of_ne_last hx hmult ht fun hj' => hj (Fin.ext hj'),
        domRestrict_apply, hz]
      exact bSpline_eq_zero_of_le ht.monotone n j ((ht.monotone (by omega)).trans_eq h)

end TauCeti
