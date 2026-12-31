/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EffectiveResistance
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Probability.Kernel.Lazy
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic

/-!
# The lazy network

Adding at every vertex `x` of a network a loop of conductance `c x` gives the *lazy network*
`N.lazy`. On a locally finite network (in particular on a finite one), its random walk is the
lazy version `(I + P) / 2` of the walk `P` of `N`: from `x` it stays put with probability `1 / 2`
and otherwise steps as `P` does. Loops are not edges, carry no current and cancel on the diagonal
of the Laplacian, so the lazy network has the same graph, the same Laplacian, the same harmonic
functions, the same voltages and the same effective resistances as `N`. Every weight doubles, and
so does the total weight `c_G`; the stationary law `c x / c_G` is unchanged. On a locally finite
network, holding in place doubles every mean hitting time, so the commute time identity
`E_a τ_b + E_b τ_a = c_G R(a ↔ b)` holds for the lazy walk with both sides doubled.

## Main definitions

* `TauCeti.ElectricalNetwork.lazy`: the network with a loop of conductance `c x` added at every
  vertex `x`.

## Main results

* `TauCeti.ElectricalNetwork.walk_lazy`: on a locally finite network, the walk of the lazy network
  is `ProbabilityTheory.Kernel.lazyKernel` of the walk; pointwise,
  `TauCeti.ElectricalNetwork.walkPMF_lazy_apply`.
* `TauCeti.ElectricalNetwork.weight_lazy` and `TauCeti.ElectricalNetwork.totalWeight_lazy`: the
  weights and the total weight double.
* `TauCeti.ElectricalNetwork.stationaryMeasure_lazy`: the stationary measure is unchanged.
* `TauCeti.ElectricalNetwork.laplacian_lazy`, `TauCeti.ElectricalNetwork.harmonicAt_lazy_iff`,
  `TauCeti.ElectricalNetwork.voltage_lazy` and `TauCeti.ElectricalNetwork.effResistance_lazy`: the
  Laplacian, the harmonic functions, the voltages and the effective resistances are unchanged.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_lazy`: the mean hitting times of the lazy walk
  are twice those of the walk.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society, 2017, §1.3 (the lazy chain), §9.1 (networks and their walks) and
  Proposition 10.7 (the commute time identity).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

open scoped Classical in
/-- The lazy network of `N`: a loop of conductance `c x` is added at every vertex `x`, so that the
conductance at `(x, x)` becomes `c x x + c x` and the other conductances are unchanged. On a locally
finite network its walk is the lazy version of the walk of `N`
(`TauCeti.ElectricalNetwork.walk_lazy`). -/
noncomputable def lazy : ElectricalNetwork V where
  cond x y := N.cond x y + if x = y then N.weight x else 0
  symm x y := by
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h, N.symm x y]
  nonneg x y := add_nonneg (N.nonneg x y) (by split_ifs <;> simp [N.weight_nonneg])

/-- The conductances of the lazy network: the weight of `x` is added to the conductance at
`(x, x)`. -/
theorem lazy_cond [DecidableEq V] (x y : V) :
    N.lazy.cond x y = N.cond x y + if x = y then N.weight x else 0 := by
  simp only [lazy]
  congr

/-- The lazy network has a loop of conductance `c x x + c x` at `x`. -/
@[simp]
theorem lazy_cond_self (x : V) : N.lazy.cond x x = N.cond x x + N.weight x := by
  classical
  simp [lazy_cond]

/-- Between distinct vertices the lazy network has the conductances of `N`. -/
@[simp]
theorem lazy_cond_of_ne {x y : V} (h : x ≠ y) : N.lazy.cond x y = N.cond x y := by
  classical
  simp [lazy_cond, h]

/-- Loops are not edges, so the lazy network has the graph of `N`. -/
@[simp]
theorem graph_lazy : N.lazy.graph = N.graph := by
  ext x y
  simp only [graph_adj]
  exact and_congr_right fun h => by rw [N.lazy_cond_of_ne h]

/-- Each conductance of `N` is at most the corresponding conductance of the lazy network. -/
theorem cond_le_lazy_cond (x y : V) : N.cond x y ≤ N.lazy.cond x y := by
  classical
  rw [lazy_cond]
  exact le_add_of_nonneg_right (by split_ifs <;> simp [N.weight_nonneg])

/-- A row of the lazy network has finite support exactly when the corresponding row of `N` has:
the lazy network adds at most one vertex, `x` itself, at positive conductance from `x`. -/
theorem finite_support_lazy_cond_iff (x : V) :
    (Function.support (N.lazy.cond x)).Finite ↔ (Function.support (N.cond x)).Finite := by
  refine ⟨fun h => h.subset fun y hy => ?_, fun h => ?_⟩
  · exact ((N.nonneg x y).lt_of_ne' hy).trans_le (N.cond_le_lazy_cond x y) |>.ne'
  · refine (h.union (Set.finite_singleton x)).subset fun y hy => ?_
    by_cases hxy : x = y
    · exact Or.inr hxy.symm
    · exact Or.inl (by simpa [Function.mem_support, N.lazy_cond_of_ne hxy] using hy)

/-- The lazy network is locally finite exactly when `N` is. -/
@[simp]
theorem isLocallyFiniteNetwork_lazy_iff :
    N.lazy.IsLocallyFiniteNetwork ↔ N.IsLocallyFiniteNetwork := by
  simp only [isLocallyFiniteNetwork_def, finite_support_lazy_cond_iff]

/-- Every weight doubles in the lazy network. This needs no finiteness: when `N.cond x` has
infinite support, both weights are the junk value `0`. -/
@[simp]
theorem weight_lazy (x : V) : N.lazy.weight x = 2 * N.weight x := by
  classical
  by_cases hfin : (Function.support (N.cond x)).Finite
  · have hs : (Function.support fun y => if x = y then N.weight x else 0).Finite :=
      (Set.finite_singleton x).subset fun y hy => by
        by_contra hne
        exact hy (by simp [Ne.symm hne])
    rw [N.lazy.weight_def x]
    simp only [lazy_cond]
    rw [finsum_add_distrib hfin hs, finsum_eq_single (fun y => if x = y then N.weight x else 0) x
        fun y hy => by simp [Ne.symm hy],
      ← N.weight_def x]
    simp [two_mul]
  · have h0 : N.weight x = 0 := by rw [weight_def, finsum_of_infinite_support hfin]
    have hrow : N.lazy.cond x = N.cond x := funext fun y => by simp [lazy_cond, h0]
    rw [weight_def, hrow, ← weight_def, h0, mul_zero]

/-- From a vertex with finitely many nonzero conductances (automatic on a finite vertex type), the
transition law of the lazy network holds with probability `1 / 2` and otherwise follows the
transition law of `N`. -/
theorem walkPMF_lazy_apply (x y : V)
    (hfin : (Function.support (N.cond x)).Finite := by exact Set.toFinite _) :
    N.lazy.walkPMF x y = 2⁻¹ * (PMF.pure x y + N.walkPMF x y) := by
  rcases (N.weight_nonneg x).eq_or_lt with hx | hx
  · rw [N.walkPMF_of_weight_eq_zero hx.symm hfin,
      N.lazy.walkPMF_of_weight_eq_zero (by rw [weight_lazy, ← hx, mul_zero])
        ((N.finite_support_lazy_cond_iff x).2 hfin),
      ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hx' : 0 < N.lazy.weight x := by rw [weight_lazy]; positivity
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [N.lazy.walkPMF_apply hx', N.walkPMF_apply hx, h2]
  have hcw : 0 ≤ N.cond x y / N.weight x := div_nonneg (N.nonneg x y) hx.le
  rcases eq_or_ne y x with rfl | hxy
  · rw [PMF.pure_apply_self, lazy_cond_self, weight_lazy, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one hcw, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    ring
  · rw [PMF.pure_apply_of_ne _ _ hxy, lazy_cond_of_ne _ (Ne.symm hxy), weight_lazy, zero_add,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp

section Fintype

variable [Fintype V]

/-- The lazy network has twice the total weight of `N`. -/
@[simp]
theorem totalWeight_lazy : N.lazy.totalWeight = 2 * N.totalWeight := by
  simp [totalWeight_def, Finset.mul_sum]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The lazy network has the stationary measure `c x / c_G` of `N`: weights and total weight both
double. -/
@[simp]
theorem stationaryMeasure_lazy : N.lazy.stationaryMeasure = N.stationaryMeasure :=
  Measure.ext_of_singleton fun x => by
    rw [stationaryMeasure_singleton, stationaryMeasure_singleton, weight_lazy, totalWeight_lazy,
      mul_div_mul_left _ _ two_ne_zero]

end Fintype

section Laplacian

variable [Fintype V] [DecidableEq V]

/-- The lazy network has the Laplacian of `N`: a loop at `x` adds the same amount to the weight
of `x` and to the conductance at `(x, x)`, and these cancel on the diagonal. -/
@[simp]
theorem laplacian_lazy : N.lazy.laplacian = N.laplacian := by
  ext x y
  rcases eq_or_ne x y with rfl | h
  · simp only [laplacian_apply_self, weight_lazy, lazy_cond_self]
    ring
  · simp [h]

omit [DecidableEq V] in
/-- A potential is harmonic at a vertex of the lazy network exactly when it is harmonic there for
`N`. -/
@[simp]
theorem harmonicAt_lazy_iff {f : V → ℝ} {x : V} : N.lazy.HarmonicAt f x ↔ N.HarmonicAt f x := by
  classical
  rw [harmonicAt_iff_laplacian_mulVec_apply_eq_zero, harmonicAt_iff_laplacian_mulVec_apply_eq_zero,
    laplacian_lazy]

/-- The lazy network has the grounded Laplacians of `N`. -/
@[simp]
theorem groundedLaplacian_lazy (z : V) : N.lazy.groundedLaplacian z = N.groundedLaplacian z := by
  rw [groundedLaplacian_def, groundedLaplacian_def, laplacian_lazy]

/-- The lazy network has the voltages of `N`. -/
@[simp]
theorem voltage_lazy (a z : V) : N.lazy.voltage a z = N.voltage a z := by
  ext x
  by_cases ha : a = z
  · subst ha
    simp
  by_cases hx : x = z
  · subst hx
    simp
  rw [voltage_apply_of_ne _ ha hx, voltage_apply_of_ne _ ha hx, groundedLaplacian_lazy]

/-- The lazy network has the effective resistances of `N`: loops carry no current. -/
@[simp]
theorem effResistance_lazy (a z : V) : N.lazy.effResistance a z = N.effResistance a z := by
  rw [effResistance_def, effResistance_def, voltage_lazy]

end Laplacian

section Walk

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- **The walk of the lazy network is the lazy walk.** On a locally finite network (in particular
on a finite one), adding a loop of conductance `c x` at every vertex `x` turns the walk `P` into
its lazy version `(I + P) / 2`. Local finiteness is needed: at a vertex with infinitely many
summable positive conductances the weight is the junk value `0`, no loop is added, and there the
walk of the lazy network is the walk of `N` rather than its lazy version. -/
theorem walk_lazy (hlf : N.IsLocallyFiniteNetwork := by
      exact isLocallyFiniteNetwork_of_finite _) :
    N.lazy.walk = Kernel.lazyKernel N.walk := by
  ext x s hs
  rw [Kernel.lazyKernel_apply, walk_apply, walk_apply, ← PMF.toMeasure_pure, smul_apply,
    add_apply, PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ hs, PMF.toMeasure_apply _ hs,
    smul_eq_mul, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ s
  · simp [hy, N.walkPMF_lazy_apply x y (N.isLocallyFiniteNetwork_def.1 hlf x)]
  · simp [hy]

/-- **Hitting times of the lazy walk.** On a locally finite network, the mean hitting
time of every set of vertices, from every initial law, is twice as long for the walk of the lazy
network as for the walk of `N`. In particular the commute time doubles, as the commute time
identity predicts: the effective resistance is unchanged while the total weight doubles. -/
theorem meanHittingTime_walk_lazy (ν : Measure V) (A : Set V)
    (hlf : N.IsLocallyFiniteNetwork := by exact isLocallyFiniteNetwork_of_finite _) :
    N.lazy.walk.meanHittingTime ν A = 2 * N.walk.meanHittingTime ν A := by
  simp only [N.walk_lazy hlf]
  exact Kernel.meanHittingTime_lazyKernel ν MeasurableSet.of_discrete

end Walk

end TauCeti.ElectricalNetwork
