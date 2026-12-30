/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dobrushin.Basic
public import TauCeti.Probability.Gibbs.Ising.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic.Bounds
import TauCeti.Probability.Gibbs.Ising.HighTemperature
import TauCeti.Probability.Gibbs.Ising.SingleSite

/-!
# The Ising model without field: the sharp Dobrushin coefficient

For the Ising model on `ℤ^d` at inverse temperature `β`, of any sign, and field `0`, Dobrushin's
interdependence coefficient of two nearest neighbours is `c_{ij} = tanh (2 |β|) / 2`
(`TauCeti.dobrushinCoeff_isingKernel_zero_of_adj`). It is `0` for all other pairs of sites
(`TauCeti.dobrushinCoeff_isingKernel_eq_zero`), so every row sum is `d tanh (2 |β|)`. By Dobrushin's
theorem the Gibbs measure is unique if `d tanh (2 |β|) < 1`. For field `0` this improves the
condition `2 d tanh |β| < 1` of `TauCeti.existsUnique_isIsingGibbs_of_tanh`, which suffices for
every field, since `tanh (2 |β|) ≤ 2 tanh |β|` (`Real.tanh_two_mul_le`).

Changing the spin at a neighbour `j` of `i` moves the probability of the spin `+1` at `i` between
`(1 + tanh (β R - β)) / 2` and `(1 + tanh (β R + β)) / 2`, where `R` is the sum of the spins at the
other `2 d - 1` neighbours. This is an odd number, so `|R| ≥ 1`; the change is largest for
`|R| = 1`, where it is `tanh (2 |β|) / 2`. With the field `h = -β R` for some odd `R` the change is
`tanh |β|`, which is larger if `β ≠ 0`.

## Main results

* `TauCeti.dobrushinCoeff_isingKernel_zero_of_adj`: `c_{ij} = tanh (2 |β|) / 2` for nearest
  neighbours.
* `TauCeti.tsum_dobrushinCoeff_isingKernel_zero`: `∑_j c_{ij} = d tanh (2 |β|)`.
* `TauCeti.existsUnique_isIsingGibbs_zero_of_tanh`: if `d tanh (2 |β|) < 1`, there is exactly one
  Gibbs measure at field `0`.

The resulting lower bound for the critical inverse temperature is
`TauCeti.le_isingCriticalBeta_of_tanh_two_mul`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 6.5 and Example 6.36, p. 293 (the weaker condition `4 d β < 1`).
-/

public section

open Finset Function MeasureTheory

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- The sum of the spins at the neighbours of `i` other than the neighbour `j` is an odd integer,
so its absolute value is at least `1`. -/
private theorem one_le_abs_sum_spin_erase {i j : Site d} (hij : (latticeGraph d).Adj i j)
    (x : Site d → Bool) :
    1 ≤ |∑ k ∈ ((latticeGraph d).neighborFinset i).erase j, spin x k| := by
  have hcard := card_erase_add_one ((SimpleGraph.mem_neighborFinset (latticeGraph d) i j).2 hij)
  rw [SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree] at hcard
  rw [sum_spin_eq_card_sub_two_mul_card_filter]
  set n := #(((latticeGraph d).neighborFinset i).erase j)
  set m := #{k ∈ ((latticeGraph d).neighborFinset i).erase j | x k}
  have h : (1 : ℤ) ≤ |(n : ℤ) - 2 * m| := Int.one_le_abs (by omega)
  exact_mod_cast h

/-- Some configuration has spins summing to `1` over the neighbours of `i` other than the
neighbour `j`. -/
private theorem exists_sum_spin_erase_eq_one {i j : Site d} (hij : (latticeGraph d).Adj i j) :
    ∃ x : Site d → Bool, ∑ k ∈ ((latticeGraph d).neighborFinset i).erase j, spin x k = 1 := by
  have hcard := card_erase_add_one ((SimpleGraph.mem_neighborFinset (latticeGraph d) i j).2 hij)
  rw [SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree] at hcard
  obtain ⟨T, hT, hTcard⟩ := exists_subset_card_eq
    (s := ((latticeGraph d).neighborFinset i).erase j) (n := d - 1) (by omega)
  refine ⟨fun k ↦ decide (k ∈ T), ?_⟩
  simp only [sum_spin_eq_card_sub_two_mul_card_filter, decide_eq_true_eq]
  rw [filter_mem_eq_inter, inter_eq_right.2 hT, hTcard]
  have h : (#(((latticeGraph d).neighborFinset i).erase j) : ℤ) - 2 * (d - 1 : ℕ) = 1 := by omega
  exact_mod_cast h

/-- **Dobrushin's coefficient of the Ising model without field** is `c_{ij} = tanh (2 |β|) / 2` for
nearest neighbours `i` and `j`. It vanishes for all other pairs, by
`TauCeti.dobrushinCoeff_isingKernel_eq_zero`. -/
theorem dobrushinCoeff_isingKernel_zero_of_adj {i j : Site d} (hij : (latticeGraph d).Adj i j) :
    dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) i j =
      ENNReal.ofReal (Real.tanh (2 * |β|) / 2) := by
  set N := (latticeGraph d).neighborFinset i
  have hjN : j ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 hij
  have hS (ω : IsingConfig d) : (isingKernel d β 0 {i} ω).real (plusOn {i}) =
      (1 + Real.tanh (β * (spin ω.val j + ∑ k ∈ N.erase j, spin ω.val k))) / 2 := by
    rw [measureReal_isingKernel_singleton_plusOn, add_zero, ← add_sum_erase _ _ hjN]
  refine le_antisymm (dobrushinCoeff_le fun ω ω' hω A _ ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · refine (Measure.abs_real_setOf_apply_mem_sub_le_plusOn _ _ i A).trans ?_
    have hR : ∑ k ∈ N.erase j, spin ω'.val k = ∑ k ∈ N.erase j, spin ω.val k :=
      sum_congr rfl fun k hk ↦ by rw [spin_def, spin_def, hω k (ne_of_mem_erase hk)]
    rw [hS, hS, hR, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    gcongr
    set R := ∑ k ∈ N.erase j, spin ω.val k
    have key : |Real.tanh (β * R + β) - Real.tanh (β * R - β)| ≤ Real.tanh (2 * |β|) := by
      refine Real.abs_tanh_add_sub_tanh_sub_le ?_
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg β) (one_le_abs_sum_spin_erase hij ω.val)
    have hplus : β * (1 + R) = β * R + β := by ring
    have hminus : β * (-1 + R) = β * R - β := by ring
    have h0 : 0 ≤ Real.tanh (2 * |β|) := Real.tanh_nonneg_iff.2 (by positivity)
    cases hj : ω.val j <;> cases hj' : ω'.val j <;>
      simp only [spin_of_true, spin_of_false, hj, hj', hplus, hminus, sub_self, abs_zero, h0, key]
    rw [abs_sub_comm]
    exact key
  · obtain ⟨x, hx⟩ := exists_sum_spin_erase_eq_one hij
    let ω (s : Bool) : IsingConfig d := ⟨update x j s, Subshift.mem_top _⟩
    have hne (s : Bool) (k : Site d) (hk : k ≠ j) : (ω s).val k = x k := update_of_ne hk ..
    have hω (s : Bool) : (isingKernel d β 0 {i} (ω s)).real (plusOn {i}) =
        (1 + Real.tanh (β * (spin (ω s).val j + 1))) / 2 := by
      rw [hS, ← hx]
      congr 5
      exact sum_congr rfl fun k hk ↦ by
        rw [spin_def, spin_def, hne s k (ne_of_mem_erase hk)]
    have hset : (plusOn {i} : Set (IsingConfig d)) = {y | y.val i ∈ ({false} : Set Bool)} := by
      ext y
      simp
    have h := ofReal_abs_sub_le_dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) (i := i) (j := j)
      (ω := ω false) (ω' := ω true)
      (fun k hk ↦ (hne false k hk).trans (hne true k hk).symm) (MeasurableSet.singleton false)
    refine le_of_eq_of_le ?_ h
    rw [← hset, ← measureReal_def, ← measureReal_def, hω, hω, spin_of_false (update_self ..),
      spin_of_true (update_self ..), neg_add_cancel, mul_zero, Real.tanh_zero, add_zero, ← sub_div,
      add_sub_cancel_left, one_add_one_eq_two, abs_div, abs_two, Real.abs_tanh, abs_mul, abs_two,
      mul_comm]

variable (β) in
/-- **Dobrushin's row sums for the Ising model without field**: `∑_j c_{ij} = d tanh (2 |β|)`, since
each site has `2d` neighbours. -/
theorem tsum_dobrushinCoeff_isingKernel_zero (i : Site d) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) i j =
      ENNReal.ofReal (d * Real.tanh (2 * |β|)) := by
  rw [tsum_eq_sum (s := (latticeGraph d).neighborFinset i) fun j hj ↦
      dobrushinCoeff_isingKernel_eq_zero β 0 (by simpa using hj),
    sum_congr rfl fun j hj ↦
      dobrushinCoeff_isingKernel_zero_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).1 hj),
    sum_const, SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree,
    ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- **Uniqueness of the Ising Gibbs measure without field at high temperature.** If
`d tanh (2 |β|) < 1`, the Ising model on `ℤ^d` at inverse temperature `β` and field `0` has exactly
one Gibbs probability measure. -/
theorem existsUnique_isIsingGibbs_zero_of_tanh (hβ : d * Real.tanh (2 * |β|) < 1) :
    ∃! ν, IsIsingGibbs d β 0 ν := by
  simp only [isIsingGibbs_def]
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (Potential.isQuasilocal_gibbsSpecification _ (isAbsSummable_isingPotential d β 0)) ?_
  simp only [Potential.gibbsSpecification_kernel, ← isingKernel_def]
  exact (iSup_le fun i ↦ (tsum_dobrushinCoeff_isingKernel_zero β i).le).trans_lt
    (ENNReal.ofReal_lt_one.2 hβ)

end TauCeti
