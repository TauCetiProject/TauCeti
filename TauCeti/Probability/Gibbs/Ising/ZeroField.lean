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
(`SimpleGraph.Adj.dobrushinCoeff_isingKernel_zero`). It is `0` for all other pairs of sites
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

* `SimpleGraph.Adj.dobrushinCoeff_isingKernel_zero`: `c_{ij} = tanh (2 |β|) / 2` for nearest
  neighbours. `SimpleGraph.Adj.exists_isingKernel_zero_attaining` gives a witnessing pair.
* `Real.tsum_dobrushinCoeff_isingKernel_zero`: `∑_j c_{ij} = d tanh (2 |β|)`.
* `LT.lt.existsUnique_isIsingGibbs_zero_of_tanh`: if `d tanh (2 |β|) < 1`, there is exactly one
  Gibbs measure at field `0`.

The resulting lower bound for the critical inverse temperature is
`LE.le.le_isingCriticalBeta_of_tanh_two_mul`.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 6.5 and Example 6.36, p. 293 (the weaker condition `4 d β < 1`).
-/

public section

open Finset Function MeasureTheory

namespace TauCeti

variable {d : ℕ} {β : ℝ}

private theorem _root_.SimpleGraph.Adj.odd_card_erase_neighborFinset_latticeGraph
    {i j : Site d} (hij : (latticeGraph d).Adj i j) :
    Odd #(((latticeGraph d).neighborFinset i).erase j) := by
  have hcard := card_erase_add_one ((SimpleGraph.mem_neighborFinset (latticeGraph d) i j).2 hij)
  rw [SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree] at hcard
  exact ⟨d - 1, by omega⟩

/-- Two boundary conditions differing at `j` attain the sharp change in the probability of
spin `+1` at `i`. The remaining neighbours have spin sum one. -/
theorem _root_.SimpleGraph.Adj.exists_isingKernel_zero_attaining {i j : Site d}
    (hij : (latticeGraph d).Adj i j) (β : ℝ) :
    ∃ ω ω' : IsingConfig d, (∀ k, k ≠ j → ω.val k = ω'.val k) ∧ ω.val j ≠ ω'.val j ∧
      (∑ k ∈ ((latticeGraph d).neighborFinset i).erase j, spin ω.val k) = 1 ∧
      |(isingKernel d β 0 {i} ω).real (plusOn {i}) -
        (isingKernel d β 0 {i} ω').real (plusOn {i})| = Real.tanh (2 * |β|) / 2 := by
  obtain ⟨x, hx⟩ := hij.odd_card_erase_neighborFinset_latticeGraph.exists_sum_spin_eq_one
  let ω (s : Bool) : IsingConfig d := ⟨update x j s, Subshift.mem_top _⟩
  have hne (s : Bool) (k : Site d) (hk : k ≠ j) : (ω s).val k = x k := update_of_ne hk ..
  have hsum (s : Bool) :
      ∑ k ∈ ((latticeGraph d).neighborFinset i).erase j, spin (ω s).val k = 1 := by
    refine Eq.trans ?_ hx
    exact sum_congr rfl fun k hk ↦ by
      rw [spin_def, spin_def, hne s k (ne_of_mem_erase hk)]
  refine ⟨ω false, ω true, fun k hk ↦ (hne false k hk).trans (hne true k hk).symm,
    by simp [ω], hsum false, ?_⟩
  have hω (s : Bool) : (isingKernel d β 0 {i} (ω s)).real (plusOn {i}) =
      (1 + Real.tanh (β * (spin (ω s).val j + 1))) / 2 := by
    have hj := (SimpleGraph.mem_neighborFinset _ _ _).2 hij
    rw [measureReal_isingKernel_singleton_plusOn, add_zero, ← add_sum_erase _ _ hj, hsum]
  have hf : spin (ω false).val j = 1 := spin_of_false (update_self ..)
  have ht : spin (ω true).val j = -1 := spin_of_true (update_self ..)
  simp only [hω, hf, ht, neg_add_cancel, mul_zero, Real.tanh_zero, one_add_one_eq_two]
  rw [← sub_div, add_sub_add_left_eq_sub, sub_zero, mul_comm β 2]
  simp only [abs_div, abs_two, Real.abs_tanh, abs_mul]

/-- **Dobrushin's coefficient of the Ising model without field** is `c_{ij} = tanh (2 |β|) / 2` for
nearest neighbours `i` and `j`. It vanishes for all other pairs, by
`TauCeti.dobrushinCoeff_isingKernel_eq_zero`. -/
theorem _root_.SimpleGraph.Adj.dobrushinCoeff_isingKernel_zero {i j : Site d}
    (hij : (latticeGraph d).Adj i j) :
    dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) i j =
      ENNReal.ofReal (Real.tanh (2 * |β|) / 2) := by
  set N := (latticeGraph d).neighborFinset i
  have hjN : j ∈ N := (SimpleGraph.mem_neighborFinset _ _ _).2 hij
  have hS (ω : IsingConfig d) : (isingKernel d β 0 {i} ω).real (plusOn {i}) =
      (1 + Real.tanh (β * (spin ω.val j + ∑ k ∈ N.erase j, spin ω.val k))) / 2 := by
    rw [measureReal_isingKernel_singleton_plusOn, add_zero, ← add_sum_erase _ _ hjN]
  refine le_antisymm (dobrushinCoeff_le fun ω ω' hω A _ ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · refine (Measure.abs_real_setOf_apply_mem_sub_le_plusOn _ _ (by simp) i A).trans ?_
    have hR : ∑ k ∈ N.erase j, spin ω'.val k = ∑ k ∈ N.erase j, spin ω.val k :=
      sum_congr rfl fun k hk ↦ by rw [spin_def, spin_def, hω k (ne_of_mem_erase hk)]
    simp only [hS, hR]
    rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    gcongr
    set R := ∑ k ∈ N.erase j, spin ω.val k
    have key : |Real.tanh (β * R + β) - Real.tanh (β * R - β)| ≤ Real.tanh (2 * |β|) := by
      refine Real.abs_tanh_add_sub_tanh_sub_le ?_
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg β)
        (hij.odd_card_erase_neighborFinset_latticeGraph.one_le_abs_sum_spin ω.val)
    have hplus : β * (1 + R) = β * R + β := by ring
    have hminus : β * (-1 + R) = β * R - β := by ring
    have h0 : 0 ≤ Real.tanh (2 * |β|) := Real.tanh_nonneg_iff.2 (by positivity)
    cases hj : ω.val j <;> cases hj' : ω'.val j <;>
      simp only [spin_of_true, spin_of_false, hj, hj', hplus, hminus, sub_self, abs_zero, h0, key]
    rw [abs_sub_comm]
    exact key
  · obtain ⟨ω, ω', hω, _, _, heq⟩ := hij.exists_isingKernel_zero_attaining β
    have hset : (plusOn {i} : Set (IsingConfig d)) = {y | y.val i ∈ ({false} : Set Bool)} := by
      ext y
      simp
    rw [← heq, hset]
    exact ofReal_abs_sub_le_dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) (i := i)
      (ω := ω) (ω' := ω') hω (MeasurableSet.singleton false)

variable (β) in
/-- **Dobrushin's row sums for the Ising model without field**: `∑_j c_{ij} = d tanh (2 |β|)`, since
each site has `2d` neighbours. -/
theorem _root_.Real.tsum_dobrushinCoeff_isingKernel_zero (i : Site d) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β 0 Λ)) i j =
      ENNReal.ofReal (d * Real.tanh (2 * |β|)) := by
  rw [tsum_eq_sum (s := (latticeGraph d).neighborFinset i) fun j hj ↦
      dobrushinCoeff_isingKernel_eq_zero β 0 (by simpa using hj),
    sum_congr rfl fun j hj ↦
      ((SimpleGraph.mem_neighborFinset _ _ _).1 hj).dobrushinCoeff_isingKernel_zero,
    sum_const, SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree,
    ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- **Uniqueness of the Ising Gibbs measure without field at high temperature.** If
`d tanh (2 |β|) < 1`, the Ising model on `ℤ^d` at inverse temperature `β` and field `0` has exactly
one Gibbs probability measure. -/
theorem _root_.LT.lt.existsUnique_isIsingGibbs_zero_of_tanh (hβ : d * Real.tanh (2 * |β|) < 1) :
    ∃! ν, IsIsingGibbs d β 0 ν := by
  simp only [isIsingGibbs_def]
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (Potential.isQuasilocal_gibbsSpecification _ (isAbsSummable_isingPotential d β 0)) ?_
  simp only [Potential.gibbsSpecification_kernel, ← isingKernel_def]
  exact (iSup_le fun i ↦ (β.tsum_dobrushinCoeff_isingKernel_zero i).le).trans_lt
    (ENNReal.ofReal_lt_one.2 hβ)

end TauCeti
