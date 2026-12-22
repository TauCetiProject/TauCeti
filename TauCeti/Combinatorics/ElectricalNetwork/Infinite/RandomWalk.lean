/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Basic
public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk

/-!
# Random walks on infinite electrical networks

For an electrical network `N : ElectricalNetwork V` on a possibly infinite vertex type `V`, we
generalize `TauCeti.ElectricalNetwork.weight`, `TauCeti.ElectricalNetwork.walkPMF`, and
`TauCeti.ElectricalNetwork.walk` from `[Fintype V]` to arbitrary (locally summable) networks:
we define the vertex weight `N.vertexWeight x = ∑ᶠ y, N.cond x y`, the transition law
`N.randomWalkPMF x`, and (when `V` carries a discrete measurable structure) the Markov kernel
`N.randomWalk`. These live in the shared `TauCeti.ElectricalNetwork` namespace (preserving dot
notation on `N`) and agree with `weight`, `walkPMF`, and `walk` on `[Fintype V]`.

## Main definitions

* `TauCeti.ElectricalNetwork.vertexWeight`: the total conductance `∑ᶠ y, N.cond x y` at a
  vertex, generalizing `TauCeti.ElectricalNetwork.weight`.
* `TauCeti.ElectricalNetwork.randomWalkPMF`: the transition PMF of the random walk from a vertex,
  generalizing `TauCeti.ElectricalNetwork.walkPMF`.
* `TauCeti.ElectricalNetwork.randomWalk`: the Markov kernel of the random walk on a discrete
  measurable vertex type, generalizing `TauCeti.ElectricalNetwork.walk`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, §2.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} (N : ElectricalNetwork V)

/-! ### Vertex weight and the random walk kernel -/

/-- The weight `c(x) = ∑ᶠ y, N.cond x y` of a vertex in a possibly infinite electrical
network, generalizing `ElectricalNetwork.weight` from `[Fintype V]`. -/
noncomputable def vertexWeight (x : V) : ℝ :=
  ∑ᶠ y, N.cond x y

/-- Definitional characterization of `vertexWeight`. -/
theorem vertexWeight_def (x : V) : N.vertexWeight x = ∑ᶠ y, N.cond x y := (rfl)

/-- Every vertex has nonnegative weight. -/
theorem vertexWeight_nonneg (x : V) : 0 ≤ N.vertexWeight x :=
  finsum_nonneg fun y => N.nonneg x y

/-- On a finite vertex type, `vertexWeight` agrees with `weight`. -/
theorem vertexWeight_eq_weight [Fintype V] (x : V) : N.vertexWeight x = N.weight x := by
  rw [vertexWeight_def, weight_def, finsum_eq_sum_of_fintype]

/-- `vertexWeight x` equals the sum of `N.cond x y` over any finset containing the support of
`N.cond x`. -/
theorem vertexWeight_eq_sum {N : ElectricalNetwork V} {x : V} {S : Finset V}
    (hS : Function.support (N.cond x) ⊆ (S : Set V)) :
    N.vertexWeight x = ∑ y ∈ S, N.cond x y :=
  finsum_eq_sum_of_support_subset _ hS

/-- Whenever `N.cond x` has finite support, the `ℝ≥0∞`-sum of `N.cond x y` equals
`ENNReal.ofReal (N.vertexWeight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.vertexWeight x) := by
  classical
  have hsupp : Function.support (fun y => ENNReal.ofReal (N.cond x y)) ⊆ hfin.toFinset := by
    intro y hy
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hy
    exact hfin.mem_toFinset.2 hy.ne'
  rw [tsum_eq_sum (s := hfin.toFinset) fun y hy => by
        by_contra hne; exact hy (hsupp hne),
    ← ENNReal.ofReal_sum_of_nonneg fun y _ => N.nonneg x y,
    vertexWeight_eq_sum fun y hy => hfin.mem_toFinset.2 hy]

/-- On a locally finite network, the `ℝ≥0∞`-sum of `N.cond x y` equals
`ENNReal.ofReal (N.vertexWeight x)`. -/
theorem tsum_ofReal_cond_eq_ofReal_vertexWeight {N : ElectricalNetwork V}
    (hlf : N.IsLocallyFiniteNetwork) (x : V) :
    ∑' y, ENNReal.ofReal (N.cond x y) = ENNReal.ofReal (N.vertexWeight x) :=
  tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite (N.isLocallyFiniteNetwork_def.1 hlf x)

/-- The transition law of the random walk from `x`: the conductances `N.cond x ·` normalized when
their sum is nonzero and finite, and the point mass at `x` otherwise. This generalizes
`ElectricalNetwork.walkPMF` from `[Fintype V]` to arbitrary locally summable networks (see
`randomWalkPMF_eq_walkPMF`). -/
noncomputable def randomWalkPMF (x : V) : PMF V :=
  if h : (∑' y, ENNReal.ofReal (N.cond x y)) ≠ 0 ∧
      (∑' y, ENNReal.ofReal (N.cond x y)) ≠ ∞ then
    PMF.normalize (fun y => ENNReal.ofReal (N.cond x y)) h.1 h.2
  else PMF.pure x

/-- From a positive-weight vertex `x`, the transition PMF assigns mass
`N.cond x y / N.vertexWeight x` to `y`. -/
theorem randomWalkPMF_apply {N : ElectricalNetwork V} {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalkPMF x y = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  have hfin : (Function.support (N.cond x)).Finite := by
    by_contra hinf
    rw [vertexWeight_def] at hx
    exact hx.ne' (finsum_of_infinite_support hinf)
  have hsum := tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite hfin
  have h0 : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ 0 := by
    rw [hsum, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hx
  have htop : (∑' z, ENNReal.ofReal (N.cond x z)) ≠ ∞ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  rw [randomWalkPMF, dite_eq_left ⟨h0, htop⟩, PMF.normalize_apply, hsum,
    ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv]

/-- If `N.cond x` has finite support, the transition PMF from a zero-weight vertex `x` is the point
mass at `x`. -/
theorem randomWalkPMF_of_vertexWeight_eq_zero {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) (hx : N.vertexWeight x = 0) :
    N.randomWalkPMF x = PMF.pure x := by
  have hsum : ∑' z, ENNReal.ofReal (N.cond x z) = 0 := by
    rw [tsum_ofReal_cond_eq_ofReal_vertexWeight_of_finite hfin, hx, ENNReal.ofReal_zero]
  simp [randomWalkPMF, hsum]

/-- On a finite vertex type, `randomWalkPMF` agrees with `ElectricalNetwork.walkPMF`. -/
theorem randomWalkPMF_eq_walkPMF [Fintype V] (x : V) : N.randomWalkPMF x = N.walkPMF x := by
  rcases (N.vertexWeight_nonneg x).eq_or_lt with hx | hx
  · rw [randomWalkPMF_of_vertexWeight_eq_zero (Set.toFinite _) hx.symm,
      N.walkPMF_of_weight_eq_zero (by rw [← N.vertexWeight_eq_weight]; exact hx.symm)]
  · ext y
    have hxw : 0 < N.weight x := by rwa [← N.vertexWeight_eq_weight]
    rw [randomWalkPMF_apply hx, N.walkPMF_apply hxw, N.vertexWeight_eq_weight]

variable [MeasurableSpace V] [DiscreteMeasurableSpace V]

/-- The random walk of a possibly infinite network on a discrete measurable vertex type, the kernel
whose row at `x` is `N.randomWalkPMF x`. This generalizes `ElectricalNetwork.walk` from
`[Fintype V]` to arbitrary discrete measurable vertex types (see `randomWalk_eq_walk`). -/
noncomputable def randomWalk : Kernel V V :=
  Kernel.ofPMF N.randomWalkPMF

/-- The row of the random walk at `x` is the measure of `N.randomWalkPMF x`. -/
theorem randomWalk_apply (x : V) : N.randomWalk x = (N.randomWalkPMF x).toMeasure :=
  Kernel.ofPMF_apply N.randomWalkPMF x

instance : IsMarkovKernel N.randomWalk :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF N.randomWalkPMF))

/-- From a positive-weight vertex `x`, the walk steps to `y` with probability
`N.cond x y / N.vertexWeight x`. -/
theorem randomWalk_apply_singleton {N : ElectricalNetwork V} {x : V}
    (hx : 0 < N.vertexWeight x) (y : V) :
    N.randomWalk x {y} = ENNReal.ofReal (N.cond x y / N.vertexWeight x) := by
  rw [randomWalk, Kernel.ofPMF_apply_singleton, randomWalkPMF_apply hx]

/-- If `N.cond x` has finite support, from a zero-weight vertex `x` the walk stays put. -/
theorem randomWalk_apply_of_vertexWeight_eq_zero {N : ElectricalNetwork V} {x : V}
    (hfin : (Function.support (N.cond x)).Finite) (hx : N.vertexWeight x = 0) :
    N.randomWalk x = Measure.dirac x := by
  rw [randomWalk_apply, randomWalkPMF_of_vertexWeight_eq_zero hfin hx, PMF.toMeasure_pure]

/-- On a finite vertex type, `randomWalk` agrees with `ElectricalNetwork.walk`. -/
theorem randomWalk_eq_walk [Fintype V] : N.randomWalk = N.walk := by
  ext x : 1
  rw [randomWalk_apply, N.walk_apply, randomWalkPMF_eq_walkPMF]

end TauCeti.ElectricalNetwork
