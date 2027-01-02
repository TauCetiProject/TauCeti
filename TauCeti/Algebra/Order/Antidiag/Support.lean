/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv

/-!
# Grouping weighted weak compositions by support size

The product weight of a tuple with exactly `r` positive coordinates contributes
the weight of a positive composition on its support and a constant factor on
the remaining coordinates. Expanding a power series around its constant term
makes the choice of the support explicit. In particular the empty support
contributes when the total is zero.
-/

public section

open Finset Finset.Nat PowerSeries

namespace TauCeti

variable {R : Type*} [CommSemiring R]

private theorem coeff_mk_pow (w : ℕ → R) (k b : ℕ) :
    coeff b ((PowerSeries.mk w) ^ k) =
      ∑ v ∈ antidiagonalTuple k b, ∏ i, w (v i) := by
  simpa only [prod_const, card_univ, Fintype.card_fin, coeff_mk,
    ← piAntidiag_univ_fin_eq_antidiagonalTuple, sum_piAntidiag_eq_sum_finsuppAntidiag]
    using coeff_prod (fun _ : Fin k ↦ PowerSeries.mk w) b univ

private theorem coeff_mk_pos_pow (w : ℕ → R) (r b : ℕ) :
    coeff b ((PowerSeries.mk fun n ↦ if 0 < n then w n else 0) ^ r) =
      ∑ v ∈ antidiagonalTuple r b with ∀ i, 0 < v i, ∏ i, w (v i) := by
  rw [coeff_mk_pow, sum_filter]
  refine sum_congr rfl fun v _ ↦ ?_
  split_ifs with hv
  · exact prod_congr rfl fun i _ ↦ ite_eq_left (hv i)
  obtain ⟨i, hi⟩ := not_forall.mp hv
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- Decompose the weighted sum over weak compositions by the size of the support.
The total `b` bounds the support size independently of the length `k`. -/
theorem sum_antidiagonalTuple_prod_eq_sum_choose (w : ℕ → R) (k b : ℕ) :
    ∑ v ∈ antidiagonalTuple k b, ∏ i, w (v i) =
      ∑ r ∈ range (b + 1), (k.choose r : R) * w 0 ^ (k - r) *
        ∑ v ∈ antidiagonalTuple r b with ∀ i, 0 < v i, ∏ i, w (v i) := by
  let F := PowerSeries.mk fun n ↦ if 0 < n then w n else 0
  have hF : PowerSeries.mk w = F + C (w 0) := by
    ext n
    cases n <;> simp [F]
  rw [← coeff_mk_pow, hF, add_pow, map_sum]
  have he (r : ℕ) :
      coeff b (F ^ r * C (w 0) ^ (k - r) * (k.choose r : PowerSeries R)) =
        (k.choose r : R) * w 0 ^ (k - r) *
          ∑ v ∈ antidiagonalTuple r b with ∀ i, 0 < v i, ∏ i, w (v i) := by
    rw [← map_natCast C, ← map_pow, coeff_mul_C, coeff_mul_C, coeff_mk_pos_pow]
    ac_rfl
  simp_rw [he]
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ ↦ rfl)
  · intro r _ hr
    have hh : b < r := by simpa [mem_range] using hr
    have empty : {v ∈ antidiagonalTuple r b | ∀ i, 0 < v i} = ∅ := by
      refine eq_empty_of_forall_notMem fun v hv ↦ ?_
      obtain ⟨hv, hpos⟩ := mem_filter.mp hv
      apply hh.not_ge
      rw [← mem_antidiagonalTuple.mp hv]
      simpa using sum_le_sum (s := univ) fun i _ ↦ Nat.succ_le_of_lt (hpos i)
    rw [empty, sum_empty, mul_zero]
  intro r _ hr
  have hh : k < r := by simpa [mem_range] using hr
  simp [Nat.choose_eq_zero_of_lt hh]

end TauCeti
