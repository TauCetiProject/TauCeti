/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.Comparison
public import TauCeti.Probability.MarkovChain.Examples.LazyCycle
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Tactic.NormNum
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: comparison of Dirichlet forms by paths

Worked cases of the comparison of Dirichlet forms by paths,
`ProbabilityTheory.Kernel.dirichletForm_le_of_edgeLoad_le`, of its consequence for spectral gaps
through `ProbabilityTheory.Kernel.spectralGap_le_of_dirichletForm_le`, and of the canonical-path
bound `ProbabilityTheory.Kernel.inv_le_spectralGap_of_edgeLoad_le`.

* **Edge loads.** The path `[a, b, a, b]` passes three times along an edge, twice from `a` to `b`,
  so its contribution to the load of `(a, b)` is `6` times its weight; counting the edge once per
  path would give `3`. Routing the transitions from a state to itself through one-point paths adds
  nothing to any load. A list that steps from a state of mass `0` is not a path, even along a
  transition of positive probability.
* **Direct paths.** Routing every transition between distinct states along itself turns a bound
  `Q'(x, y) ≤ β Q(x, y)` on the edge weights into `E' ≤ β E`. For the lazy chain this gives both
  `E_lazy ≤ E / 2` and `E ≤ 2 E_lazy`, which are equalities.
* **Two states.** The chain `κ(a, b) = 3/10`, `κ(b, a) = 1/10` with its equilibrium law
  `(1/4, 3/4)` against the chain that redraws from the uniform law: the one-step paths have load
  `1/4 = (10/3) · (3/40)` on both edges, and `E' = (10/3) E`. The spectral gaps are `γ = 2/5` and
  `γ' = 1`, the largest ratio of the two laws is `3/2`, and the comparison of gaps reads
  `1 ≤ (3/2) · (10/3) · (2/5) = 2`.
* **A negative constant.** A load bound with `B < 0` forces both Dirichlet forms to vanish, and
  a single edge between distinct states forces `B ≥ 0`.
* **Stationarity is needed for the comparison of gaps.** With `π` the point mass at `false`, the
  chain that jumps to `true`, the uniform law `π'` and the chain that redraws uniformly from
  `false` and stays at `true`, the one-step paths have load `1/4` times the edge weight, but
  `γ' = 1/2` while `γ = 0`.
* **The lazy walk on the triangle.** One-step paths give the constant `B = 4/3` in the
  canonical-path bound, and the resulting bound `γ ≥ 3/4` is an equality.
* **Two charged states are needed for canonical paths.** For a point mass every `B > 0`
  satisfies the load hypothesis while `γ` is the junk value `0`. The identity kernel on two
  states admits no flow, and its gap is `0`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Theorem 13.20, Corollary 13.21 and
  Corollary 13.23.
* M. Dyer, L. A. Goldberg, M. Jerrum and R. Martin, *Markov chain comparison*, Probability
  Surveys 3 (2006), 89–111, Section 2.1 and Theorem 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability unitInterval

namespace TauCeti.Examples.MarkovChainComparison

variable {S : Type*} [MeasurableSpace S]

/-! ### Edge loads count every passage -/

/-- If only the transition `(a, b)` is routed, through `[a, b, a, b]` with weight `r`, the load of
`(a, b)` is `6 r` times its target weight: the path passes twice along `(a, b)` and has three
steps. -/
example [Fintype S] [DecidableEq S] (κ' : Kernel S S) (π' : Measure S)
    {a b : S} (hab : a ≠ b) (r : ℝ) :
    edgeLoad κ' π' (fun x y => if x = a ∧ y = b then Finsupp.single [a, b, a, b] r else 0) a b =
      π'.real {a} * (κ' a).real {b} * (6 * r) := by
  rw [edgeLoad_def, Finset.sum_eq_single a, Finset.sum_eq_single b,
    show (6 : ℝ) * r = r * 2 * 3 by ring]
  · simp [List.consecutivePairs, hab, hab.symm]
  · intro y _ hy
    simp [hy]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

/-- Counting the edge `(a, b)` once per path, rather than once per passage, would give `3 r`
instead of `6 r`. -/
example [DecidableEq S] (a b : S) (r : ℝ) :
    r * (if (a, b) ∈ [a, b, a, b].consecutivePairs then 1 else 0) *
      ([a, b, a, b].consecutivePairs.length : ℝ) = 3 * r := by
  simp [List.consecutivePairs_cons_cons]
  ring

/-- Routing every transition from a state to itself through the one-point path adds nothing to
any load. -/
example [Fintype S] [DecidableEq S] (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) :
    edgeLoad κ' π' (fun x y => if x = y then Finsupp.single [x] 1 else ν x y) z w =
      edgeLoad κ' π' (fun x y => if x = y then 0 else ν x y) z w := by
  simp only [edgeLoad_def]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- Under the point mass at `false`, the step from `true` to `false` of the chain that always
switches has probability `1` but weight `0`, so `[true, false]` is not a path. -/
example : 0 < (twoStateChain 1 1 true).real {false} ∧
    ¬ IsChainPath (twoStateChain 1 1) (Measure.dirac false) true false [true, false] := by
  simp

/-! ### Direct paths -/

/-- For the lazy chain, direct paths give `E_lazy ≤ E / 2` and `E ≤ 2 E_lazy`; both are
equalities. -/
example [Fintype S] [DecidableEq S] [MeasurableSingletonClass S] (κ : Kernel S S)
    (π : Measure S) (f : S → ℝ) :
    (lazyKernel κ).dirichletForm π f ≤ 2⁻¹ * κ.dirichletForm π f ∧
      κ.dirichletForm π f ≤ 2 * (lazyKernel κ).dirichletForm π f ∧
      (lazyKernel κ).dirichletForm π f = 2⁻¹ * κ.dirichletForm π f := by
  refine ⟨dirichletForm_le_of_conductance_le (fun x y hxy => ?_) f,
    dirichletForm_le_of_conductance_le (fun x y hxy => ?_) f, ?_⟩
  · rw [lazyKernel_real_apply_of_notMem κ (measurableSet_singleton y)
      (Set.notMem_singleton_iff.2 hxy)]
    exact le_of_eq (by ring)
  · rw [lazyKernel_real_apply_of_notMem κ (measurableSet_singleton y)
      (Set.notMem_singleton_iff.2 hxy)]
    exact le_of_eq (by ring)
  · rw [dirichletForm_lazyKernel, inv_mul_eq_div]

/-! ### A negative constant -/

/-- A load bound with a negative constant forces both Dirichlet forms to vanish. -/
example [Fintype S] {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hν : IsPathFlow κ π κ' π' ν) {B : ℝ} (hB0 : B < 0)
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w})) :
    (∀ f, κ.dirichletForm π f = 0) ∧ ∀ f, κ'.dirichletForm π' f = 0 :=
  dirichletForms_eq_zero_of_neg hB0 (dirichletForm_le_of_edgeLoad_le hν hB)

/-- An edge between distinct states forces the constant of a load bound to be nonnegative. -/
example [Fintype S] {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hν : IsPathFlow κ π κ' π' ν) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w}))
    {z w : S} (hzw : z ≠ w) (hpos : 0 < π.real {z} * (κ z).real {w}) : 0 ≤ B :=
  nonneg_of_mul_nonneg_left ((hν.edgeLoad_nonneg z w).trans (hB z w hzw hpos)) hpos

/-! ### Two states against the chain that redraws from the uniform law -/

/-- The switching probability `3/10`. -/
def threeTenths : I := ⟨3 / 10, by norm_num, by norm_num⟩

/-- The switching probability `1/10`. -/
def oneTenth : I := ⟨1 / 10, by norm_num, by norm_num⟩

@[simp] theorem coe_threeTenths : (threeTenths : ℝ) = 3 / 10 := (rfl)

@[simp] theorem coe_oneTenth : (oneTenth : ℝ) = 1 / 10 := (rfl)

/-- The equilibrium law of the chain `κ(false, true) = 3/10`, `κ(true, false) = 1/10` is
`(1/4, 3/4)`. -/
theorem twoStateEquilibrium_threeTenths_oneTenth :
    (twoStateEquilibrium threeTenths oneTenth).real {false} = 1 / 4 ∧
      (twoStateEquilibrium threeTenths oneTenth).real {true} = 3 / 4 := by
  simp only [twoStateEquilibrium_real_false, twoStateEquilibrium_real_true, coe_threeTenths,
    coe_oneTenth]
  norm_num

/-- With equal switching probabilities `1/2`, the two-state chain redraws from the uniform law,
which is its equilibrium law. -/
theorem twoStateEquilibrium_half_half :
    (twoStateEquilibrium half half).real {false} = 1 / 2 ∧
      (twoStateEquilibrium half half).real {true} = 1 / 2 := by
  simp only [twoStateEquilibrium_real_false, twoStateEquilibrium_real_true, coe_half]
  norm_num

/-- Both edges of the chain `(3/10, 1/10)` under its equilibrium law have weight `3/40`, and both
edges of the uniform redrawing chain have weight `1/4`. -/
theorem conductances_threeTenths_oneTenth_half :
    (twoStateEquilibrium threeTenths oneTenth).real {false} *
        (twoStateChain threeTenths oneTenth false).real {true} = 3 / 40 ∧
      (twoStateEquilibrium threeTenths oneTenth).real {true} *
        (twoStateChain threeTenths oneTenth true).real {false} = 3 / 40 ∧
      (twoStateEquilibrium half half).real {false} * (twoStateChain half half false).real {true} =
        1 / 4 ∧
      (twoStateEquilibrium half half).real {true} * (twoStateChain half half true).real {false} =
        1 / 4 := by
  obtain ⟨h₀, h₁⟩ := twoStateEquilibrium_threeTenths_oneTenth
  obtain ⟨h₀', h₁'⟩ := twoStateEquilibrium_half_half
  simp only [h₀, h₁, h₀', h₁', twoStateChain_false_real_true, twoStateChain_true_real_false,
    coe_threeTenths, coe_oneTenth, coe_half]
  norm_num

/-- The one-step paths have load `1/4 = (10/3) · (3/40)` on both edges. -/
example :
    edgeLoad (twoStateChain half half) (twoStateEquilibrium half half) directPaths false true =
        10 / 3 * ((twoStateEquilibrium threeTenths oneTenth).real {false} *
          (twoStateChain threeTenths oneTenth false).real {true}) ∧
      edgeLoad (twoStateChain half half) (twoStateEquilibrium half half) directPaths true false =
        10 / 3 * ((twoStateEquilibrium threeTenths oneTenth).real {true} *
          (twoStateChain threeTenths oneTenth true).real {false}) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := conductances_threeTenths_oneTenth_half
  rw [edgeLoad_directPaths _ _ Bool.false_ne_true,
    edgeLoad_directPaths _ _ (by decide : true ≠ false), h₁, h₂, h₃, h₄]
  norm_num

/-- The comparison by one-step paths with `B = 10/3`. -/
theorem dirichletForm_half_le_threeTenths_oneTenth (f : Bool → ℝ) :
    (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f ≤
      10 / 3 * (twoStateChain threeTenths oneTenth).dirichletForm
        (twoStateEquilibrium threeTenths oneTenth) f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := conductances_threeTenths_oneTenth_half
  refine dirichletForm_le_of_conductance_le (fun x y hxy => ?_) f
  cases x <;> cases y <;> simp only [ne_eq, not_true_eq_false] at hxy <;>
    norm_num [h₁, h₂, h₃, h₄]

/-- The comparison by one-step paths is an equality: `E(f) = (3/40) (f a - f b)²` and
`E'(f) = (1/4) (f a - f b)² = (10/3) E(f)`. -/
example (f : Bool → ℝ) :
    (twoStateChain threeTenths oneTenth).dirichletForm
        (twoStateEquilibrium threeTenths oneTenth) f = 3 / 40 * (f false - f true) ^ 2 ∧
      (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f =
        1 / 4 * (f false - f true) ^ 2 ∧
      (twoStateChain half half).dirichletForm (twoStateEquilibrium half half) f =
        10 / 3 * (twoStateChain threeTenths oneTenth).dirichletForm
          (twoStateEquilibrium threeTenths oneTenth) f := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := conductances_threeTenths_oneTenth_half
  simp only [dirichletForm_bool, h₁, h₂, h₃, h₄]
  refine ⟨by ring, by ring, by ring⟩

/-- The spectral gap of the chain `(3/10, 1/10)` under its equilibrium law is `2/5`. -/
theorem spectralGap_threeTenths_oneTenth :
    (twoStateChain threeTenths oneTenth).spectralGap
      (twoStateEquilibrium threeTenths oneTenth) = 2 / 5 := by
  obtain ⟨h₁, h₂, -, -⟩ := conductances_threeTenths_oneTenth_half
  obtain ⟨h₀, h₁'⟩ := twoStateEquilibrium_threeTenths_oneTenth
  rw [spectralGap_bool, h₁, h₂, h₀, h₁']
  norm_num

/-- The spectral gap of the uniform redrawing chain is `1`. -/
theorem spectralGap_half_half :
    (twoStateChain half half).spectralGap (twoStateEquilibrium half half) = 1 := by
  obtain ⟨-, -, h₃, h₄⟩ := conductances_threeTenths_oneTenth_half
  obtain ⟨h₀, h₁⟩ := twoStateEquilibrium_half_half
  rw [spectralGap_bool, h₃, h₄, h₀, h₁]
  norm_num

/-- The largest ratio `π(x) / π'(x)` of the law `(1/4, 3/4)` to the uniform law is `3/2`. -/
theorem iSup_div_threeTenths_oneTenth_half :
    (⨆ x, (twoStateEquilibrium threeTenths oneTenth).real {x} /
      (twoStateEquilibrium half half).real {x}) = 3 / 2 := by
  obtain ⟨h₀, h₁⟩ := twoStateEquilibrium_threeTenths_oneTenth
  obtain ⟨h₀', h₁'⟩ := twoStateEquilibrium_half_half
  refine le_antisymm (ciSup_le fun x => ?_) ?_
  · cases x <;> norm_num [h₀, h₁, h₀', h₁']
  · refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) true)
    norm_num [h₁, h₁']

/-- **The comparison of gaps for two states.** Combining the comparison by one-step paths with the
comparison of spectral gaps gives `γ' ≤ (3/2) · (10/3) · γ`. -/
example :
    (twoStateChain half half).spectralGap (twoStateEquilibrium half half) ≤
      3 / 2 * (10 / 3) * (twoStateChain threeTenths oneTenth).spectralGap
        (twoStateEquilibrium threeTenths oneTenth) := by
  obtain ⟨h₀', h₁'⟩ := twoStateEquilibrium_half_half
  have h := spectralGap_le_of_dirichletForm_le
    (twoStateChain_invariant_twoStateEquilibrium threeTenths oneTenth)
    (absolutelyContinuous_of_forall_singleton_ne_zero fun x => by
      cases x <;> simp [← ofReal_measureReal, h₀', h₁'])
    dirichletForm_half_le_threeTenths_oneTenth
  rwa [iSup_div_threeTenths_oneTenth_half] at h

/-- With `γ' = 1` and `γ = 2/5`, the comparison of gaps for two states reads `1 ≤ 2`. -/
example :
    (twoStateChain half half).spectralGap (twoStateEquilibrium half half) = 1 ∧
      3 / 2 * (10 / 3) * (twoStateChain threeTenths oneTenth).spectralGap
        (twoStateEquilibrium threeTenths oneTenth) = 2 := by
  rw [spectralGap_half_half, spectralGap_threeTenths_oneTenth]
  norm_num

/-! ### Stationarity is needed for the comparison of gaps -/

/-- The point mass at `false` is not stationary for the chain that jumps to `true`. -/
example :
    ¬ (twoStateChain 1 0).Invariant (Measure.dirac false) := by
  intro h
  have h1 := congrArg (fun μ : Measure Bool => μ.real {true}) h
  simp [Measure.dirac_bind (twoStateChain 1 0).measurable] at h1

/-- The weights of the two chains of the counterexample: the only edge of the chain that jumps to
`true` under the point mass at `false` is `(false, true)`, of weight `1`, and the chain that
redraws uniformly from `false` and stays at `true` has weight `1/4` on `(false, true)` and `0` on
`(true, false)`. -/
theorem conductances_one_zero_half_zero :
    (Measure.dirac false).real {false} * (twoStateChain 1 0 false).real {true} = 1 ∧
      (Measure.dirac false).real {true} * (twoStateChain 1 0 true).real {false} = 0 ∧
      (twoStateEquilibrium half half).real {false} * (twoStateChain half 0 false).real {true} =
        1 / 4 ∧
      (twoStateEquilibrium half half).real {true} * (twoStateChain half 0 true).real {false} =
        0 := by
  obtain ⟨h₀', h₁'⟩ := twoStateEquilibrium_half_half
  simp [h₀', h₁', coe_half]
  norm_num

/-- The one-step paths have load at most `1/4` times the edge weight, so the comparison
`E' ≤ (1/4) E` holds; but `γ' = 1/2` while `γ = 0`, so the comparison of gaps
`γ' ≤ max_x (π(x)/π'(x)) · (1/4) · γ` fails. -/
example :
    (∀ f, (twoStateChain half 0).dirichletForm (twoStateEquilibrium half half) f ≤
        1 / 4 * (twoStateChain 1 0).dirichletForm (Measure.dirac false) f) ∧
      (twoStateChain half 0).spectralGap (twoStateEquilibrium half half) = 1 / 2 ∧
      (twoStateChain 1 0).spectralGap (Measure.dirac false) = 0 ∧
      ¬ (twoStateChain half 0).spectralGap (twoStateEquilibrium half half) ≤
        (⨆ x, (Measure.dirac false).real {x} / (twoStateEquilibrium half half).real {x}) *
          (1 / 4) * (twoStateChain 1 0).spectralGap (Measure.dirac false) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := conductances_one_zero_half_zero
  obtain ⟨h₀', h₁'⟩ := twoStateEquilibrium_half_half
  have hγ' : (twoStateChain half 0).spectralGap (twoStateEquilibrium half half) = 1 / 2 := by
    rw [spectralGap_bool, h₃, h₄, h₀', h₁']
    norm_num
  have hγ : (twoStateChain 1 0).spectralGap (Measure.dirac false) = 0 := by
    rw [spectralGap_bool]
    simp
  refine ⟨fun f => dirichletForm_le_of_conductance_le (fun x y hxy => ?_) f, hγ', hγ, ?_⟩
  · cases x <;> cases y <;> simp only [ne_eq, not_true_eq_false] at hxy <;>
      norm_num [h₁, h₂, h₃, h₄]
  · rw [hγ', hγ, mul_zero]
    norm_num

/-! ### Canonical paths on the lazy walk on the triangle -/

/-- On the triangle `ZMod 3`, the lazy walk moves to each other state with probability `1/4`. -/
private theorem cycleWalk_three_half_real_singleton_of_ne {x y : ZMod 3} (hxy : x ≠ y) :
    (cycleWalk 3 half x).real {y} = 1 / 4 := by
  -- Exactly one of the two neighbours of `x` is `y`.
  have key : ∀ x y : ZMod 3, x ≠ y → (x + 1 = y ∧ x - 1 ≠ y) ∨ (x - 1 = y ∧ x + 1 ≠ y) := by
    decide
  rw [measureReal_def, cycleWalk_apply_singleton, symm_half, toNNReal_half]
  rcases key x y hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [hxy, h₁, h₂] <;> norm_num

/-- The edge weights of the lazy walk on the triangle are `3/4` of those of the chain that
redraws from the uniform law. -/
private theorem conductance_cycleWalk_three_half {x y : ZMod 3} (hxy : x ≠ y) :
    (uniformOn Set.univ : Measure (ZMod 3)).real {x} * (cycleWalk 3 half x).real {y} =
      3 / 4 * ((uniformOn Set.univ : Measure (ZMod 3)).real {x} *
        (Kernel.const (ZMod 3) (uniformOn Set.univ) x).real {y}) := by
  rw [cycleWalk_three_half_real_singleton_of_ne hxy, Kernel.const_apply,
    uniformOn_univ_real_singleton, uniformOn_univ_real_singleton, ZMod.card]
  norm_num

/-- **Canonical paths on the triangle.** Routing every pair along the one-step path gives the
constant `B = 4/3`, so the spectral gap of the lazy walk on `ZMod 3` is at least `3/4`. -/
theorem three_div_four_le_spectralGap_cycleWalk_three :
    3 / 4 ≤ (cycleWalk 3 half).spectralGap (uniformOn Set.univ) := by
  refine (by norm_num : (3 / 4 : ℝ) = (4 / 3)⁻¹).trans_le
    (inv_le_spectralGap_of_edgeLoad_le _ _ ⟨0, 1, by decide, ?_, ?_⟩
      (isPathFlow_directPaths fun x y hxy _ => ?_) fun z w hzw _ => ?_)
  · exact pos_iff_ne_zero.2 (uniformOn_univ_singleton_ne_zero 0)
  · exact pos_iff_ne_zero.2 (uniformOn_univ_singleton_ne_zero 1)
  · rw [conductance_cycleWalk_three_half hxy, Kernel.const_apply, uniformOn_univ_real_singleton,
      uniformOn_univ_real_singleton, ZMod.card]
    norm_num
  · rw [edgeLoad_directPaths _ _ hzw, conductance_cycleWalk_three_half hzw]
    exact le_of_eq (by ring)

/-- The canonical-path bound on the triangle is an equality: the spectral gap is `3/4`. -/
theorem spectralGap_cycleWalk_three :
    (cycleWalk 3 half).spectralGap (uniformOn Set.univ) = 3 / 4 := by
  refine spectralGap_eq_of_dirichletForm_eq_mul_variance ?_ fun f => ?_
  · -- Otherwise the gap would be the junk value `0`, below the canonical-path bound.
    by_contra h
    push Not at h
    have h0 := (cycleWalk 3 half).spectralGap_eq_zero_of_forall_variance_eq_zero h
    have := three_div_four_le_spectralGap_cycleWalk_three
    rw [h0] at this
    norm_num at this
  · rw [← dirichletForm_const_kernel]
    refine le_antisymm (dirichletForm_le_of_conductance_le (fun x y hxy => ?_) f) ?_
    · rw [conductance_cycleWalk_three_half hxy]
    · have h := dirichletForm_le_of_conductance_le (κ := cycleWalk 3 half)
        (κ' := Kernel.const (ZMod 3) (uniformOn Set.univ)) (π := uniformOn Set.univ)
        (π' := uniformOn Set.univ) (β := 4 / 3) (fun x y hxy => ?_) f
      · linarith
      · rw [conductance_cycleWalk_three_half hxy]
        exact le_of_eq (by ring)

/-! ### Two charged states are needed for canonical paths -/

/-- For a point mass, routing every pair through a one-point path satisfies the load hypothesis
of the canonical-path bound for every `B > 0`, while the spectral gap is the junk value `0`. -/
example [Fintype S] [MeasurableSingletonClass S] (κ : Kernel S S) (u : S) {B : ℝ} (hB : 0 < B) :
    IsPathFlow κ (Measure.dirac u) (Kernel.const S (Measure.dirac u)) (Measure.dirac u)
        (fun x _ => Finsupp.single [x] 1) ∧
      (∀ z w, z ≠ w → 0 < (Measure.dirac u).real {z} * (κ z).real {w} →
        edgeLoad (Kernel.const S (Measure.dirac u)) (Measure.dirac u)
          (fun x _ => Finsupp.single [x] 1) z w ≤
            B * ((Measure.dirac u).real {z} * (κ z).real {w})) ∧
      ¬ B⁻¹ ≤ κ.spectralGap (Measure.dirac u) := by
  classical
  refine ⟨IsPathFlow.single _ fun x y hxy => ?_, fun z w _ hpos => ?_, ?_⟩
  · have hx : x = u ∧ y = u := by
      by_contra h
      simp only [Kernel.const_apply, Measure.dirac_real_apply, Set.indicator_apply,
        Set.mem_singleton_iff, Pi.one_apply] at hxy
      split_ifs at hxy <;> simp_all
    rw [hx.1, hx.2]
    exact IsChainPath.singleton κ _ u
  · rw [edgeLoad_single]
    simp only [List.consecutivePairs, List.tail_cons, List.zip_nil_right, List.count_nil,
      Nat.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero]
    exact (mul_pos hB hpos).le
  · rw [spectralGap_eq_zero_of_forall_variance_eq_zero fun f => ?_]
    · simpa using hB
    · exact variance_dirac u

/-- A path of the identity kernel stays at its starting state. -/
private theorem eq_of_isChainPath_id {π : Measure S} [MeasurableSingletonClass S] :
    ∀ {x y : S} {l : List S}, IsChainPath Kernel.id π x y l → x = y
  | x, y, [], h => absurd h (not_isChainPath_nil _ _ _ _)
  | x, y, [z], h => by
    rw [isChainPath_singleton] at h
    exact h.1.symm.trans h.2
  | x, y, z :: v :: t, h => by
    obtain ⟨rfl, hpos, ht⟩ := (isChainPath_cons_cons _ _ _ _ _ _ _).1 h
    have hzv : z = v := by
      by_contra hne
      simp [Kernel.id_apply, hne] at hpos
    exact hzv.trans (eq_of_isChainPath_id ht)

/-- The identity kernel on two states admits no flow for the chain that redraws from the uniform
law, and its spectral gap is `0`. -/
example :
    (∀ ν, ¬ IsPathFlow Kernel.id (twoStateEquilibrium half half)
      (Kernel.const Bool (twoStateEquilibrium half half)) (twoStateEquilibrium half half) ν) ∧
      (Kernel.id : Kernel Bool Bool).spectralGap (twoStateEquilibrium half half) = 0 := by
  obtain ⟨h₀, h₁⟩ := twoStateEquilibrium_half_half
  refine ⟨fun ν hν => ?_, ?_⟩
  · have hpos : 0 < (twoStateEquilibrium half half).real {false} *
        (Kernel.const Bool (twoStateEquilibrium half half) false).real {true} := by
      rw [Kernel.const_apply, h₀, h₁]
      norm_num
    have hsum := hν.sum_eq_one hpos
    obtain ⟨l, hl⟩ : (ν false true).support.Nonempty :=
      Finset.nonempty_of_ne_empty fun h => by simp [Finsupp.sum, h] at hsum
    exact Bool.false_ne_true (eq_of_isChainPath_id (hν.isChainPath hpos hl))
  · rw [spectralGap_bool]
    simp [Kernel.id_apply]

end TauCeti.Examples.MarkovChainComparison
