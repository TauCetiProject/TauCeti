/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Kernel.Invariance

/-!
# Glauber dynamics

Let `V` be a finite type of sites, `A` a countable type of values and `π` a measure on the
configurations `V → A`, which carry any σ-algebra with measurable singletons (for instance the
product σ-algebra of one on `A` with measurable singletons). The Glauber dynamics of `π` (also
called the heat-bath dynamics or the Gibbs sampler) moves from a configuration `x` by choosing a
site `v` uniformly at random and redrawing the configuration from `π` conditioned on the set
`({v}ᶜ : Set V).pi fun w ↦ {x w}` of configurations that agree with `x` off `v`. Only the value
at `v` can change. When that set is `π`-null the conditional law is the zero measure, and the
chain stays at `x` instead.

The rows of `MeasureTheory.Measure.glauber π` are probability measures as soon as there is a site
and `π` is finite. Off the diagonal, the transition mass from `x` to `y` is the average over the
sites of the conditional probability of `{y}` given agreement with `x` off the site. For a finite
`π`, this mass is positive exactly when `y` has positive mass and agrees with `x` off some site.
Since `y` agrees with `x` off `v` exactly when `x` agrees with `y` off `v`, and the two
conditioning sets are then equal, this gives detailed balance with respect to `π` for every
measure `π`. For a finite `π` and at least one site, the Glauber dynamics therefore leaves `π`
invariant, which is what makes it a Markov chain Monte Carlo sampler for `π`.

## Main definitions

* `MeasureTheory.Measure.glauber`: the Glauber dynamics of a measure on configurations.

## Main statements

* `MeasureTheory.Measure.glauber_apply_of_singleton_ne_zero`: at a configuration of nonzero mass
  no conditioning event is null, and the row is the average of the conditional laws.
* `MeasureTheory.Measure.glauber_apply_singleton_of_ne`: the transition mass between two
  distinct configurations is the average of the single-site conditional probabilities.
* `MeasureTheory.Measure.glauber_apply_singleton_pos_iff`: for a finite measure, the dynamics
  moves from `x` to a distinct `y` with positive probability exactly when `y` has positive mass
  and agrees with `x` off a single site.
* `MeasureTheory.Measure.glauber_apply_eq_zero`: the dynamics gives no mass from `x` to a set
  containing no configuration that agrees with `x` off a single site.
* `MeasureTheory.Measure.isMarkovKernel_glauber`: for a finite measure and at least one site,
  the Glauber dynamics is a Markov kernel.
* `MeasureTheory.Measure.isReversible_glauber`: the Glauber dynamics satisfies detailed balance
  with respect to `π`.
* `MeasureTheory.Measure.invariant_glauber`: for a finite measure and at least one site, `π` is
  invariant under the Glauber dynamics.
* `MeasureTheory.Measure.glauber_apply_of_subsingleton`: with a single site, every row of the
  Glauber dynamics of a probability measure `π` is `π`.
* `MeasureTheory.Measure.glauber_apply_eq_dirac_iff`: for a finite measure and at least one site, a
  configuration is fixed exactly when every other configuration agreeing with it off a single site
  is `π`-null.

## References

* D. A. Levin and Y. Peres, *Markov chains and mixing times*, second edition, American
  Mathematical Society (2017), Section 3.3.2 and Exercise 3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {V A : Type*} [Fintype V] [Countable A] [MeasurableSpace (V → A)]
  [MeasurableSingletonClass (V → A)]

/-- The **Glauber dynamics** of a measure `π` on configurations `V → A`. From `x`, a site `v` is
chosen uniformly, and the next configuration is drawn from `π` conditioned on the set
`({v}ᶜ : Set V).pi fun w ↦ {x w}` of configurations that agree with `x` off `v`. When that set is
`π`-null, the point mass at `x` replaces the conditional law. -/
noncomputable def glauber (π : Measure (V → A)) : Kernel (V → A) (V → A) :=
  Kernel.ofFunOfCountable fun x ↦ (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v,
    if π (({v}ᶜ : Set V).pi fun w ↦ {x w}) = 0 then dirac x
    else π[|({v}ᶜ : Set V).pi fun w ↦ {x w}]

/-- The row of the Glauber dynamics at `x` is the average over the sites `v` of the law of `π`
conditioned on agreement with `x` off `v`, with the point mass at `x` for a `π`-null event. -/
theorem glauber_apply (π : Measure (V → A)) (x : V → A) :
    π.glauber x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v,
      if π (({v}ᶜ : Set V).pi fun w ↦ {x w}) = 0 then dirac x
      else π[|({v}ᶜ : Set V).pi fun w ↦ {x w}] := (rfl)

/-- At a configuration `x` of nonzero mass no conditioning event is `π`-null, and the row of the
Glauber dynamics is the average over the sites `v` of the law of `π` conditioned on agreement with
`x` off `v`. -/
theorem glauber_apply_of_singleton_ne_zero (π : Measure (V → A)) {x : V → A} (hx : π {x} ≠ 0) :
    π.glauber x =
      (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v, π[|({v}ᶜ : Set V).pi fun w ↦ {x w}] := by
  have h (v : V) : π (({v}ᶜ : Set V).pi fun w ↦ {x w}) ≠ 0 := fun h0 ↦
    hx (measure_mono_null (singleton_subset_iff.2 (mem_pi.2 fun w _ ↦ mem_singleton _)) h0)
  simp only [glauber_apply, h, ite_false]

/-- Off the diagonal, the Glauber dynamics moves from `x` to `y` with the average over the sites
`v` of the conditional probability of `{y}` given agreement with `x` off `v`. A `π`-null
conditioning event contributes `0` on both sides. -/
theorem glauber_apply_singleton_of_ne (π : Measure (V → A)) {x y : V → A} (hxy : x ≠ y) :
    π.glauber x {y} =
      (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ v, π[{y} | ({v}ᶜ : Set V).pi fun w ↦ {x w}] := by
  rw [glauber_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with h
  · simp [cond_eq_zero_of_meas_eq_zero h, hxy]
  · rfl

/-- For a finite measure `π`, the Glauber dynamics moves from `x` to a distinct configuration `y`
with positive probability exactly when `y` has positive mass and agrees with `x` off some site. -/
theorem glauber_apply_singleton_pos_iff (π : Measure (V → A)) [IsFiniteMeasure π] {x y : V → A}
    (hxy : x ≠ y) :
    0 < π.glauber x {y} ↔ 0 < π {y} ∧ ∃ v, y ∈ ({v}ᶜ : Set V).pi fun w ↦ {x w} := by
  classical
  -- The mass of `{y}` given agreement with `x` off `v` is positive exactly in this case.
  have hterm (v : V) : 0 < π[{y} | ({v}ᶜ : Set V).pi fun w ↦ {x w}] ↔
      0 < π {y} ∧ y ∈ ({v}ᶜ : Set V).pi fun w ↦ {x w} := by
    by_cases hy : y ∈ ({v}ᶜ : Set V).pi fun w ↦ {x w} <;>
      simp [cond_apply_singleton, hy, CanonicallyOrderedAdd.mul_pos]
  rw [glauber_apply_singleton_of_ne π hxy, CanonicallyOrderedAdd.mul_pos, Finset.sum_pos_iff]
  simp only [ENNReal.inv_pos, ne_eq, ENNReal.natCast_ne_top, not_false_eq_true, true_and,
    Finset.mem_univ, hterm, exists_and_left]

/-- The Glauber dynamics moves from `x` into a set `s` with probability zero when no
configuration of `s` agrees with `x` off a single site: one step changes the value at one site
only. -/
theorem glauber_apply_eq_zero (π : Measure (V → A)) {x : V → A} {s : Set (V → A)}
    (hs : ∀ y ∈ s, ∀ v, y ∉ ({v}ᶜ : Set V).pi fun w ↦ {x w}) : π.glauber x s = 0 := by
  classical
  rw [← biUnion_of_singleton s, measure_biUnion_null_iff (to_countable _)]
  intro y hy
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [glauber_apply]
  have hxy : x ≠ y := by
    rintro rfl
    exact hs x hy (Classical.arbitrary V) fun w _ ↦ rfl
  rw [glauber_apply_singleton_of_ne π hxy]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ ↦ ?_)
  simp [cond_apply_singleton, hs y hy v]

/-- For a finite measure `π` and at least one site, the Glauber dynamics is a Markov kernel. -/
instance isMarkovKernel_glauber [Nonempty V] {π : Measure (V → A)} [IsFiniteMeasure π] :
    IsMarkovKernel π.glauber := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hrow (v : V) : (if π (({v}ᶜ : Set V).pi fun w ↦ {x w}) = 0 then dirac x
      else π[|({v}ᶜ : Set V).pi fun w ↦ {x w}]) univ = 1 := by
    split_ifs with h
    · exact measure_univ
    · exact (cond_isProbabilityMeasure h).measure_univ
  rw [glauber_apply, smul_apply, _root_.sum_apply]
  simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The Glauber dynamics satisfies detailed balance with respect to `π`. No finiteness of `π` is
needed. -/
theorem isReversible_glauber (π : Measure (V → A)) : π.glauber.IsReversible π := by
  classical
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rw [glauber_apply_singleton_of_ne π hxy, glauber_apply_singleton_of_ne π hxy.symm,
    mul_left_comm, mul_left_comm (π {y})]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ π.mul_cond_apply_singleton_pi {v}ᶜ x y

/-- For a finite measure `π` and at least one site, `π` is invariant under its Glauber
dynamics. -/
theorem invariant_glauber [Nonempty V] (π : Measure (V → A)) [IsFiniteMeasure π] :
    π.glauber.Invariant π :=
  (isReversible_glauber π).invariant

/-- With a single site, every configuration is redrawn from `π`: each row of the Glauber
dynamics of a probability measure `π` is `π` itself. -/
@[simp]
theorem glauber_apply_of_subsingleton [Subsingleton V] [Nonempty V] (π : Measure (V → A))
    [IsProbabilityMeasure π] (x : V → A) : π.glauber x = π := by
  have : Unique V := uniqueOfSubsingleton (Classical.arbitrary V)
  -- The only site has no other site, so the conditioning event is the whole space.
  have hB (v : V) : (({v}ᶜ : Set V).pi fun w ↦ {x w}) = univ :=
    eq_univ_of_forall fun y ↦ mem_pi.2 fun w hw ↦ absurd (Subsingleton.elim w v) hw
  simp [glauber_apply, hB]

/-- For a finite measure `π` and at least one site, a configuration `x` is fixed by the Glauber
dynamics exactly when every other configuration that agrees with `x` off a single site is
`π`-null. In particular `x` is fixed when, at every site `v`, the configurations that agree with
`x` off `v` form a `π`-null set. -/
theorem glauber_apply_eq_dirac_iff [Nonempty V] (π : Measure (V → A)) [IsFiniteMeasure π]
    (x : V → A) : π.glauber x = dirac x ↔
      ∀ v, ∀ y ∈ ({v}ᶜ : Set V).pi (fun w ↦ {x w}), y ≠ x → π {y} = 0 := by
  classical
  constructor
  · intro h v y hy hyx
    have hzero : ∑ v, π[{y} | ({v}ᶜ : Set V).pi fun w ↦ {x w}] = 0 := by
      simpa [h, hyx.symm] using (glauber_apply_singleton_of_ne π hyx.symm).symm
    simpa [cond_apply_singleton, hy] using Finset.sum_eq_zero_iff.1 hzero v (Finset.mem_univ v)
  · intro h
    -- Every configuration other than `x` receives no mass from `x`.
    have hcompl : π.glauber x {x}ᶜ = 0 := by
      rw [← biUnion_of_singleton {x}ᶜ, measure_biUnion_null_iff (to_countable _)]
      intro y hy
      rw [glauber_apply_singleton_of_ne π (Ne.symm hy)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun v _ ↦ ?_)
      rw [cond_apply_singleton]
      split_ifs with hyv
      · rw [h v y hyv hy, mul_zero]
      · rfl
    exact eq_dirac_of_measure_singleton_eq_one
      ((prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hcompl)

end MeasureTheory.Measure
