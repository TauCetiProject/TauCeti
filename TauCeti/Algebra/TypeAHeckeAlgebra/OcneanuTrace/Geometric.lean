/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Positive
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Discrete Wenzl parameters of geometric atomic Markov traces

Let `Q = q ^ 2` and let `c * [r + 1]_Q = 1`, where `[n]_Q = ∑ i < n, Q ^ i`. On the infinite type-A
Hecke algebra with parameter `q`, the Ocneanu trace with Markov parameter `z = c * q ^ (2 * r + 1)`
is realized on each finite stage by the atomic model on `r + 1` positive letters with geometric
weights `c * Q ^ a` (`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq`).

This file identifies its native and Wenzl projection parameters (`TauCeti.wenzlParam`) as
`a_(r + 1)(Q)` and `a_(-(r + 1))(Q) = 1 - a_(r + 1)(Q)`. Dually, the atomic model on `r + 1`
negative letters with weights `c * Q ^ (r - a)` realizes the parameter `z = -(c * q⁻¹)`
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`), and its native and Wenzl projection
parameters are `a_(-(r + 1))(Q)` and `a_(r + 1)(Q)`.

Every atomic model with nonnegative weights gives a positive trace. For a self-adjoint parameter
in a star-ordered field the geometric weights are nonnegative, so the Ocneanu trace with projection
parameter `a_d(Q)` is positive for every integer `d ≠ 0`. These are the discrete positive Markov
traces of Wenzl's classification at real parameters; the cases `d = 1` and `d = -1` are the index
and sign characters, and the junk value `a_0(Q) = 0` is the sign character again.

## Main results

* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_eigenprojection_geometric`: appending the
  native eigenprojection `s⁻¹ • (T n + q⁻¹)`, `s = q + q⁻¹`, multiplies the trace by `a_(r + 1)(Q)`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_wenzlProjection_geometric`: appending Wenzl's
  complementary projection `(1 + Q)⁻¹ • (Q - q • T n)` multiplies the trace by `a_(-(r + 1))(Q)`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_eigenprojection_negGeometric` and
  `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_mul_wenzlProjection_negGeometric`: the same for
  the models on negative letters, with the parameters `a_(-(r + 1))(Q)` and `a_(r + 1)(Q)`.
* `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace_star_mul_self_nonneg_of_wenzlParam`: **the
  Ocneanu trace with projection parameter `a_d(Q)` is positive.**

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, §3.
* Yu. A. Neretin, *Some remarks on traces on the infinite-dimensional Iwahori–Hecke algebra*,
  arXiv:2101.02133, §§1.6–1.7, for the atomic geometric models.
-/

public section

open Finset

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {K : Type*} [Field K] {q : Kˣ}

private theorem ocneanuTrace_param_geometric (hQ : 1 + (q : K) ^ 2 ≠ 0) {r : ℕ} {c : K}
    (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) :
    c * (q : K) ^ (2 * r + 1) =
      (q : K) * wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) -
        ↑q⁻¹ * (1 - wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hZ : ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := right_ne_zero_of_mul_eq_one hc
  rw [wenzlParam_natCast, Units.val_inv_eq_inv_val, geom_sum_succ' (n := r + 1)]
  field_simp
  linear_combination ((1 + (q : K) ^ 2) * (q : K) ^ (2 * r + 2)) * hc

/-- **The projection parameter of a geometric atomic model.** Let `Q = q ^ 2` and
`c * [r + 1]_Q = 1`. The Ocneanu trace with parameter `z = c * q ^ (2 * r + 1)`, which the atomic
model on `r + 1` positive letters with weights `c * Q ^ a` realizes
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_geometric_eq`), multiplies by `a_(r + 1)(Q)` when the
eigenprojection `s⁻¹ • (T n + q⁻¹)`, `s = q + q⁻¹`, is appended to an element of the stage on
`n + 1` strands. -/
theorem ocneanuTrace_mul_eigenprojection_geometric (s : Kˣ) (hs : (s : K) = q + ↑q⁻¹) {r : ℕ}
    {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (c * (q : K) ^ (2 * r + 1))
        (x * (↑s⁻¹ : K) • (T q n + algebraMap K _ (↑q⁻¹ : K))) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) *
        ocneanuTrace K q (c * (q : K) ^ (2 * r + 1)) x := by
  -- `1 + q ^ 2 = q * s` is nonzero since `s` is a unit.
  have hqs : 1 + (q : K) ^ 2 = q * s := hs ▸ q.val_mul_val_add_val_inv.symm
  have hQ : 1 + (q : K) ^ 2 ≠ 0 := hqs ▸ mul_ne_zero q.ne_zero s.ne_zero
  exact (isMarkovTrace_ocneanuTrace _).map_mul_eigenprojection s hs
    (ocneanuTrace_param_geometric hQ hc) hx

/-- **The Wenzl projection parameter of a geometric atomic model.** Let `Q = q ^ 2`, let
`u = 1 + Q` be a unit, and `c * [r + 1]_Q = 1`. Appending Wenzl's projection
`(1 + Q)⁻¹ • (Q - q • T n)` to an element of the stage on `n + 1` strands multiplies the Ocneanu
trace with parameter `z = c * q ^ (2 * r + 1)` by `a_(-(r + 1))(Q) = 1 - a_(r + 1)(Q)`. -/
theorem ocneanuTrace_mul_wenzlProjection_geometric (u : Kˣ) (hu : (u : K) = 1 + (q : K) ^ 2)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (c * (q : K) ^ (2 * r + 1))
        (x * (↑u⁻¹ : K) • (algebraMap K _ ((q : K) ^ 2) - (q : K) • T q n)) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) *
        ocneanuTrace K q (c * (q : K) ^ (2 * r + 1)) x := by
  have hden : (1 + (q : K) ^ 2) * ∑ a ∈ range ((r + 1 : ℕ) : ℤ).natAbs, ((q : K) ^ 2) ^ a ≠ 0 := by
    rw [Int.natAbs_natCast, ← hu]
    exact mul_ne_zero u.ne_zero (right_ne_zero_of_mul_eq_one hc)
  have hcomp : 1 - wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) := by
    linear_combination -(wenzlParam_add_wenzlParam_neg hden)
  rw [(isMarkovTrace_ocneanuTrace _).map_mul_wenzlProjection u hu
      (ocneanuTrace_param_geometric (hu ▸ u.ne_zero) hc) hx, hcomp]

private theorem ocneanuTrace_param_negGeometric (hQ : 1 + (q : K) ^ 2 ≠ 0) {r : ℕ} {c : K}
    (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) :
    -(c * ↑q⁻¹) =
      (q : K) * wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) -
        ↑q⁻¹ * (1 - wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2)) := by
  have hq : (q : K) ≠ 0 := q.ne_zero
  have hZ : ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := right_ne_zero_of_mul_eq_one hc
  rw [wenzlParam_neg_natCast, Nat.add_sub_cancel, Units.val_inv_eq_inv_val]
  rw [geom_sum_succ] at hc hZ ⊢
  field_simp
  linear_combination (-1 - (q : K) ^ 2) * hc

/-- **The projection parameter of a negative geometric atomic model.** Let `Q = q ^ 2` and
`c * [r + 1]_Q = 1`. The Ocneanu trace with parameter `z = -(c * q⁻¹)`, which the atomic model on
`r + 1` negative letters with weights `c * Q ^ (r - a)` realizes
(`TauCeti.TypeAHeckeAlgebra.atomicTrace_negGeometric_eq`), multiplies by `a_(-(r + 1))(Q)` when
the eigenprojection `s⁻¹ • (T n + q⁻¹)`, `s = q + q⁻¹`, is appended to an element of the stage on
`n + 1` strands. -/
theorem ocneanuTrace_mul_eigenprojection_negGeometric (s : Kˣ) (hs : (s : K) = q + ↑q⁻¹)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (-(c * ↑q⁻¹))
        (x * (↑s⁻¹ : K) • (T q n + algebraMap K _ (↑q⁻¹ : K))) =
      wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) * ocneanuTrace K q (-(c * ↑q⁻¹)) x := by
  have hqs : 1 + (q : K) ^ 2 = q * s := hs ▸ q.val_mul_val_add_val_inv.symm
  have hQ : 1 + (q : K) ^ 2 ≠ 0 := hqs ▸ mul_ne_zero q.ne_zero s.ne_zero
  exact (isMarkovTrace_ocneanuTrace _).map_mul_eigenprojection s hs
    (ocneanuTrace_param_negGeometric hQ hc) hx

/-- **The Wenzl projection parameter of a negative geometric atomic model.** Let `Q = q ^ 2`, let
`u = 1 + Q` be a unit, and `c * [r + 1]_Q = 1`. Appending Wenzl's projection
`(1 + Q)⁻¹ • (Q - q • T n)` to an element of the stage on `n + 1` strands multiplies the Ocneanu
trace with parameter `z = -(c * q⁻¹)` by `a_(r + 1)(Q) = 1 - a_(-(r + 1))(Q)`. -/
theorem ocneanuTrace_mul_wenzlProjection_negGeometric (u : Kˣ) (hu : (u : K) = 1 + (q : K) ^ 2)
    {r : ℕ} {c : K} (hc : c * ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a = 1) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra K q} (hx : x ∈ stage K q (n + 1)) :
    ocneanuTrace K q (-(c * ↑q⁻¹))
        (x * (↑u⁻¹ : K) • (algebraMap K _ ((q : K) ^ 2) - (q : K) • T q n)) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) * ocneanuTrace K q (-(c * ↑q⁻¹)) x := by
  have hden : (1 + (q : K) ^ 2) * ∑ a ∈ range ((r + 1 : ℕ) : ℤ).natAbs, ((q : K) ^ 2) ^ a ≠ 0 := by
    rw [Int.natAbs_natCast, ← hu]
    exact mul_ne_zero u.ne_zero (right_ne_zero_of_mul_eq_one hc)
  have hcomp : 1 - wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) := by
    linear_combination -(wenzlParam_add_wenzlParam_neg hden)
  rw [(isMarkovTrace_ocneanuTrace _).map_mul_wenzlProjection u hu
      (ocneanuTrace_param_negGeometric (hu ▸ u.ne_zero) hc) hx, hcomp]

/-! ### Positivity at the discrete parameters -/

section Positive

variable [StarRing K] [PartialOrder K] [StarOrderedRing K] [hq : Fact (IsSelfAdjoint (q : K))]

/-- **Positivity at the discrete Wenzl parameters.** Let `q` be self-adjoint in a star-ordered
field, for instance real in `ℝ`, or in `ℂ` with `ComplexOrder`, and let `Q = q ^ 2`. For every
integer `d`, the Ocneanu trace whose projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is `a_d(Q)`,
that is with `z = q * a_d(Q) - q⁻¹ * (1 - a_d(Q))`, is positive for the real-parameter involution.
For `d > 0` it is realized by the geometric atomic model on `d` positive letters, and for `d < 0`
by the one on `-d` negative letters. The junk value `a_0(Q) = 0 = a_(-1)(Q)` gives the sign
character. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_wenzlParam (d : ℤ) {z : K}
    (hz : z = q * wenzlParam d ((q : K) ^ 2) - ↑q⁻¹ * (1 - wenzlParam d ((q : K) ^ 2)))
    (x : InfiniteTypeAHeckeAlgebra K q) :
    0 ≤ ocneanuTrace K q z (star x * x) := by
  have hQ : 0 ≤ (q : K) ^ 2 := hq.out.sq_nonneg
  -- Both `1 + Q` and `[r + 1]_Q = 1 + Q * [r]_Q` are at least `1`, so they are nonzero.
  have hQ₁ : 1 + (q : K) ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hQ).ne'
  obtain ⟨r, hd | hd⟩ : ∃ r : ℕ, wenzlParam d ((q : K) ^ 2) =
      wenzlParam ((r + 1 : ℕ) : ℤ) ((q : K) ^ 2) ∨
      wenzlParam d ((q : K) ^ 2) = wenzlParam (-((r + 1 : ℕ) : ℤ)) ((q : K) ^ 2) := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
    · rcases m with _ | m
      · exact ⟨0, Or.inr (by simp [wenzlParam_neg_one])⟩
      · exact ⟨m, Or.inl rfl⟩
    · rcases m with _ | m
      · exact ⟨0, Or.inr (by simp [wenzlParam_neg_one])⟩
      · exact ⟨m, Or.inr rfl⟩
  all_goals
    rw [hd] at hz
    have hS : ∑ a ∈ range (r + 1), ((q : K) ^ 2) ^ a ≠ 0 := by
      rw [geom_sum_succ, add_comm]
      exact (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hQ (sum_nonneg fun a _ ↦ pow_nonneg hQ a))).ne'
    have hc := inv_mul_cancel₀ hS
  · rw [hz, ← ocneanuTrace_param_geometric hQ₁ hc]
    exact ocneanuTrace_star_mul_self_nonneg_geometric hc x
  · rw [hz, ← ocneanuTrace_param_negGeometric hQ₁ hc]
    exact ocneanuTrace_star_mul_self_nonneg_negGeometric hc x

end Positive

end InfiniteTypeAHeckeAlgebra

end TauCeti
