/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Ising.Basic
public import TauCeti.Probability.Gibbs.Potential.Dobrushin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Gibbs.Dobrushin.GeneralSpin

/-!
# Uniqueness of the Ising Gibbs measure at high temperature

For the Ising model on `ℤ^d` at inverse temperature `β` and field `h`, the spin at a site `i`
under the single-site kernel takes the value `+1` with probability `(1 + tanh (β s + h)) / 2`,
where `s` is the sum of the spins at the `2d` neighbours of `i`. Changing the spin at one
neighbour `j` moves `β s` by at most `2 |β|`, and so moves this probability by at most `tanh |β|`;
spins at sites other than the neighbours do not enter at all. Hence Dobrushin's interdependence
coefficients of the Ising specification satisfy `c_{ij} ≤ tanh |β|` for neighbours and
`c_{ij} = 0` otherwise, and the row sums are at most `2d tanh |β|`. When `2d tanh |β| < 1`,
Dobrushin's uniqueness theorem gives exactly one Ising Gibbs measure, for every field `h`.

The general single-site estimate `TauCeti.Potential.dobrushinCoeff_gibbsKernel_le`, which goes
through the oscillations of the energies, gives only `c_{ij} ≤ |β|`, hence row sums at most
`2d |β|`, and the general theorem `TauCeti.Potential.existsUnique_isGibbs_of_highTemperature`
in `TauCeti.Probability.Gibbs.Potential.HighTemperature` needs `2d |β| < 1` for the Ising model.
The hyperbolic tangent comes from the sharp form
`TauCeti.Potential.dobrushinCoeff_gibbsKernel_le_tanh` of the single-site estimate.

## Main results

* `TauCeti.tsum_osc_isingPotential_le`: the energies of the sets containing two distinct sites
  `i` and `j` have total oscillation at most `2 |β|`, and `0` unless `i` and `j` are neighbours.
* `TauCeti.dobrushinCoeff_isingKernel_self`: `c_{ii} = 0`.
* `TauCeti.dobrushinCoeff_isingKernel_le_tanh`: `c_{ij} ≤ tanh |β|` for all sites `i`, `j`.
* `TauCeti.dobrushinCoeff_isingKernel_eq_zero`: `c_{ij} = 0` unless `i` and `j` are neighbours.
* `TauCeti.tsum_dobrushinCoeff_isingKernel_le`: `∑_j c_{ij} ≤ 2d tanh |β|`.
* `TauCeti.existsUnique_isIsingGibbs_of_tanh`: if `2d tanh |β| < 1`, then for every field `h`
  there is exactly one Ising Gibbs measure.

## References

* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 6.5 and Example 6.36, p. 293 (the weaker condition `4dβ < 1`).
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter, 2011,
  Section 8.1.
-/

public section

open Finset MeasureTheory

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The energies of the Ising potential on the sets containing two distinct sites `i` and `j`
have total oscillation at most `2 |β|`, and `0` unless `i` and `j` are neighbours. -/
theorem tsum_osc_isingPotential_le {i j : Site d} (hij : i ≠ j) :
    ∑' B : {B : Finset (Site d) // i ∈ B ∧ j ∈ B}, (isingPotential d β h).osc B ≤
      if (latticeGraph d).Adj i j then 2 * |β| else 0 := by
  have hzero (B : {B : Finset (Site d) // i ∈ B ∧ j ∈ B})
      (hB : ¬((latticeGraph d).Adj i j ∧ (B : Finset (Site d)) = {i, j})) :
      (isingPotential d β h).osc B = 0 := by
    by_cases h₀ : isingPotential d β h B = 0
    · refine le_antisymm ((isingPotential d β h).osc_le le_rfl fun ω η ↦ ?_)
        ((isingPotential d β h).osc_nonneg _)
      simp [h₀]
    · exact absurd (adj_and_eq_pair_of_isingPotential_ne_zero h₀ hij B.property.1 B.property.2) hB
  split_ifs with hadj
  · have hmem : i ∈ ({i, j} : Finset (Site d)) ∧ j ∈ ({i, j} : Finset (Site d)) := by simp
    rw [tsum_eq_single ⟨{i, j}, hmem⟩ fun B hB ↦ hzero B fun h' ↦ hB (Subtype.ext h'.2)]
    refine (isingPotential d β h).osc_le (by positivity) fun ω η ↦ ?_
    rw [isingPotential_pair hadj, isingPotential_pair hadj, ← mul_sub, abs_mul, abs_neg]
    have hsub : |spin ω i * spin ω j - spin η i * spin η j| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      simp only [abs_mul, abs_spin]
      norm_num
    nlinarith [abs_nonneg β]
  · exact ((tsum_congr fun B ↦ hzero B fun h' ↦ hadj h'.1).trans tsum_zero).le

variable (β h) in
/-- Dobrushin's coefficient `c_{ii}` of the Ising model vanishes. -/
@[simp]
theorem dobrushinCoeff_isingKernel_self (i : Site d) :
    dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β h Λ)) i i = 0 := by
  simpa only [Potential.gibbsSpecification_kernel, ← isingKernel_def] using
    Specification.dobrushinCoeff_self (Potential.gibbsSpecification
      (Multiplicative (Site d)) (isAbsSummable_isingPotential d β h)) i

variable (h) in
/-- **Dobrushin's coefficients of the Ising model.** Changing the spin at one site `j` moves the
law of the spin at `i` under the single-site Ising kernel by at most `tanh |β|`. -/
theorem dobrushinCoeff_isingKernel_le_tanh (i j : Site d) :
    dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β h Λ)) i j ≤ ENNReal.ofReal (Real.tanh |β|) := by
  obtain rfl | hij := eq_or_ne i j
  · simp only [dobrushinCoeff_isingKernel_self, zero_le]
  simp only [isingKernel_def]
  refine (Potential.dobrushinCoeff_gibbsKernel_le_tanh _ _ i j).trans
    (ENNReal.ofReal_le_ofReal (Real.tanh_strictMono.monotone ?_))
  have hle := tsum_osc_isingPotential_le (β := β) (h := h) hij
  split_ifs at hle <;> linarith [abs_nonneg β]

variable (β h) in
/-- Dobrushin's coefficient `c_{ij}` of the Ising model vanishes unless `i` and `j` are
neighbours: the single-site kernel at `i` depends only on the spins at the neighbours of `i`. -/
theorem dobrushinCoeff_isingKernel_eq_zero {i j : Site d} (hij : ¬(latticeGraph d).Adj i j) :
    dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β h Λ)) i j = 0 := by
  obtain rfl | hne := eq_or_ne i j
  · exact dobrushinCoeff_isingKernel_self β h i
  simp only [isingKernel_def]
  refine le_antisymm ((Potential.dobrushinCoeff_gibbsKernel_le_tanh _ _ i j).trans ?_) bot_le
  have hle := tsum_osc_isingPotential_le (β := β) (h := h) hne
  rw [ite_eq_right hij] at hle
  rw [le_antisymm hle (tsum_nonneg fun _ ↦ Potential.osc_nonneg _ _), mul_zero, Real.tanh_zero,
    ENNReal.ofReal_zero]

variable (h) in
/-- **Dobrushin's row sums for the Ising model**: `∑_j c_{ij} ≤ 2d tanh |β|`, since each site has
`2d` neighbours. -/
theorem tsum_dobrushinCoeff_isingKernel_le (i : Site d) :
    ∑' j, dobrushinCoeff (fun Λ ↦ ⇑(isingKernel d β h Λ)) i j ≤
      ENNReal.ofReal (2 * d * Real.tanh |β|) := by
  rw [tsum_eq_sum (s := (latticeGraph d).neighborFinset i) fun j hj ↦
    dobrushinCoeff_isingKernel_eq_zero β h (by simpa using hj)]
  refine (sum_le_sum fun j _ ↦ dobrushinCoeff_isingKernel_le_tanh h i j).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp [SimpleGraph.card_neighborFinset_eq_degree, latticeGraph_degree]

/-- **Uniqueness of the Ising Gibbs measure at high temperature.** If `2d tanh |β| < 1`, then for
every field `h` the Ising model on `ℤ^d` at inverse temperature `β` has exactly one Gibbs
probability measure. -/
theorem existsUnique_isIsingGibbs_of_tanh (h : ℝ) (hβ : 2 * d * Real.tanh |β| < 1) :
    ∃! ν, IsIsingGibbs d β h ν := by
  simp only [isIsingGibbs_def]
  refine Specification.existsUnique_isGibbs_of_dobrushin _
    (Potential.isQuasilocal_gibbsSpecification _ (isAbsSummable_isingPotential d β h)) ?_
  simp only [Potential.gibbsSpecification_kernel, ← isingKernel_def]
  exact (iSup_le (tsum_dobrushinCoeff_isingKernel_le h)).trans_lt (ENNReal.ofReal_lt_one.2 hβ)

end TauCeti
