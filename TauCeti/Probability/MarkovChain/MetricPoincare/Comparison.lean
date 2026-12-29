/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Comparison
public import TauCeti.Probability.MarkovChain.MetricPoincare.Basic
import TauCeti.Topology.MetricSpace.ConsecutivePairs

/-!
# Comparison of metric Poincaré constants by paths

Let `κ` and `κ'` be two kernels on a finite set `S`, with measures `π` and `π'`, and let a flow
route every charged transition of `κ'` along paths of `κ`. If the load of the flow on every edge
`(z, w)` of `κ` is at most `B` times its conductance `π z κ(z, w)`, then for every map `f` from `S`
into a pseudometric space the energy of `f` along `κ'` is at most `B` times its energy along `κ`.
For the exponent `2` the load is `ProbabilityTheory.Kernel.edgeLoad`, the one that compares
Dirichlet forms in `ProbabilityTheory.Kernel.dirichletForm_le_of_edgeLoad_le`. For an exponent
`p ≥ 1` a traversal by a path with `n` transitions counts with the weight `n ^ (p - 1)` in place of
`n`.

The Poincaré constants of the two chains are compared accordingly: if moreover
`π x π y ≤ C π' x π' y` for all `x` and `y`, then `γ_p(κ, π; X) ≤ B C γ_p(κ', π'; X)`: the pairwise
energies are compared term by term. When `π` and `π'` are probability measures, `p = 2` and
`π x ≤ r π' x` for all `x`, comparing with the distances to one point allows `4 r` in place of `C`
for every target, and `r` for maps into the real line, where the variance is the least mean square
distance to a constant. These two variants are not proved here.

No theorem below uses a Markov, stationarity, reversibility or probability hypothesis.

## Main results

* `ProbabilityTheory.Kernel.IsPathFlow.kernelEnergy_distPow_le` and
  `ProbabilityTheory.Kernel.IsPathFlow.kernelEnergy_distPow_two_le`: comparison of the energies.
* `ProbabilityTheory.Kernel.IsPathFlow.poincareConst_le` and
  `ProbabilityTheory.Kernel.IsPathFlow.poincareConst_two_le`: comparison of the Poincaré constants.

## References

* P. Diaconis and L. Saloff-Coste, *Comparison theorems for reversible Markov chains*,
  Annals of Applied Probability 3 (1993), 696–730, Theorem 2.3: the flow comparison theorem for
  Dirichlet forms, whose proof is followed here with distances in place of increments.
* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publications
  mathématiques de l'IHÉS 119 (2014), 1–95; arXiv:1207.4705, Lemma 2.1: a bound for the constant
  of a connected regular graph for every metric target.
* T. Kondo and T. Toyoda, *Uniform estimates of nonlinear spectral gaps*, arXiv:1308.4493,
  Theorem 1.3: a path method with edge weights and one path for each pair, for every metric target.
-/

public section

open MeasureTheory TauCeti

namespace ProbabilityTheory.Kernel

variable {S X : Type*} [MeasurableSpace S] [Fintype S] [PseudoMetricSpace X]
  {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}

/-- For the exponent `2` the length weight `n ^ (p - 1)` is `n`, and the weighted edge load is the
edge load. -/
theorem weightedEdgeLoad_rpow_two_sub_one (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) :
    weightedEdgeLoad (fun n => (n : ℝ) ^ ((2 : ℝ) - 1)) κ' π' ν z w = edgeLoad κ' π' ν z w := by
  simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- **Comparison of energies by paths.** If the load of a path flow, for the length weight
`n ^ (p - 1)`, is at most `B` times each positive source conductance between distinct states, then
for every map into a pseudometric space the target energy for `d ^ p` is at most `B` times the
source energy. -/
theorem IsPathFlow.kernelEnergy_distPow_le (hν : IsPathFlow κ π κ' π' ν) {p : ℝ}
    (hp : 1 ≤ p) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      weightedEdgeLoad (fun n => (n : ℝ) ^ (p - 1)) κ' π' ν z w ≤
        B * (π.real {z} * (κ z).real {w})) (f : S → X) :
    κ'.transitionMatrix.kernelEnergy (fun x => π'.real {x}) (distPow X p) f f ≤
      B * κ.transitionMatrix.kernelEnergy (fun x => π.real {x}) (distPow X p) f f := by
  simpa only [Matrix.kernelEnergy_def, transitionMatrix_apply] using
    hν.sum_conductance_mul_le_of_weightedEdgeLoad_le (F := fun x y => distPow X p (f x) (f y))
      (fun _ _ => distPow_nonneg _ _ _) (fun _ => distPow_self (by positivity) _)
      (fun x y l hx hy => by
        simpa only [distPow_apply] using
          l.dist_rpow_le_length_consecutivePairs_rpow_mul_sum f hx hy hp) hB

/-- **Comparison of energies by paths, for the squared distance.** If the edge load of a path flow
is at most `B` times each positive source conductance between distinct states, then for every map
into a pseudometric space the target energy for `d ^ 2` is at most `B` times the source energy. -/
theorem IsPathFlow.kernelEnergy_distPow_two_le (hν : IsPathFlow κ π κ' π' ν) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w})) (f : S → X) :
    κ'.transitionMatrix.kernelEnergy (fun x => π'.real {x}) (distPow X 2) f f ≤
      B * κ.transitionMatrix.kernelEnergy (fun x => π.real {x}) (distPow X 2) f f :=
  hν.kernelEnergy_distPow_le one_le_two
    (by simpa only [weightedEdgeLoad_rpow_two_sub_one] using hB) f

/-- **Comparison of metric Poincaré constants by paths.** If the load of a path flow, for the
length weight `n ^ (p - 1)`, is at most `B` times each positive source conductance between distinct
states, and `π x π y ≤ C π' x π' y` for all `x` and `y`, then `γ_p(κ, π; X) ≤ B C γ_p(κ', π'; X)`.
For positive `π'` the least such `C` is the largest of the ratios `π x π y / (π' x π' y)`. -/
theorem IsPathFlow.poincareConst_le (hν : IsPathFlow κ π κ' π' ν) {p : ℝ} (hp : 1 ≤ p) {B C : ℝ}
    (hB₀ : 0 < B)
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      weightedEdgeLoad (fun n => (n : ℝ) ^ (p - 1)) κ' π' ν z w ≤
        B * (π.real {z} * (κ z).real {w}))
    (hC : ∀ x y, π.real {x} * π.real {y} ≤ C * (π'.real {x} * π'.real {y})) :
    κ.transitionMatrix.poincareConst (fun x => π.real {x}) X p ≤
      ENNReal.ofReal (B * C) *
        κ'.transitionMatrix.poincareConst (fun x => π'.real {x}) X p := by
  have hC' : ENNReal.ofReal (B * C) = ENNReal.ofReal (B * max C 0) := by
    simp [ENNReal.ofReal_mul hB₀.le, ENNReal.ofReal_max]
  rw [hC', Matrix.poincareConst_def, Matrix.poincareConst_def]
  refine Matrix.poincareConstKernel_le_ofReal_mul hB₀ (le_max_right _ _)
    (hν.kernelEnergy_distPow_le hp hB) fun f =>
      pairEnergy_le_mul_pairEnergy (distPow_nonneg (X := X) p) (fun x y => (hC x y).trans ?_) f f
  gcongr
  exact le_max_left _ _

/-- **Comparison of metric Poincaré constants by paths, for the squared distance.** If the edge load
of a path flow is at most `B` times each positive source conductance between distinct states, and
`π x π y ≤ C π' x π' y` for all `x` and `y`, then `γ_2(κ, π; X) ≤ B C γ_2(κ', π'; X)`. -/
theorem IsPathFlow.poincareConst_two_le (hν : IsPathFlow κ π κ' π' ν) {B C : ℝ} (hB₀ : 0 < B)
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w}))
    (hC : ∀ x y, π.real {x} * π.real {y} ≤ C * (π'.real {x} * π'.real {y})) :
    κ.transitionMatrix.poincareConst (fun x => π.real {x}) X 2 ≤
      ENNReal.ofReal (B * C) *
        κ'.transitionMatrix.poincareConst (fun x => π'.real {x}) X 2 :=
  hν.poincareConst_le one_le_two hB₀ (by simpa only [weightedEdgeLoad_rpow_two_sub_one] using hB) hC

end ProbabilityTheory.Kernel
