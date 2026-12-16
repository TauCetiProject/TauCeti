/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Kernel.Glauber
import TauCeti.Data.Set.Pi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# The finite Gibbs sampler

Let `S` be a set of sites, `E i` the state space at the site `i`, and `π` a measure on the
configurations `∀ i, E i`, a countable space with measurable singletons (for instance, finitely
many sites with countable state spaces and the product σ-algebra). The single-site Gibbs update
`π.gibbsUpdate i` (`MeasureTheory.Measure.gibbsUpdate`) has row `π` conditioned on the
configurations that agree with the current one off `i` (Winkler's local characteristics), with a
point mass at the current configuration where that event is `π`-null. For finite `π`, it
redraws the value at `i` from this conditional law, staying put on null events. A sweep
`π.gibbsSweep l` applies the updates at the sites of a list `l`, the first entry first, and a
random scan `π.gibbsRandomScan q` applies the update at `i` with weight `q i`. For finite `π`
and weights summing to `1`, these weights are the site-selection probabilities.

Off the diagonal the update's mass from `x` to `y` is the conditional mass of `{y}`
given agreement with `x` off `i`. Since `y` agrees with `x` off `i` exactly when `x` agrees with
`y` off `i`, and the two conditioning events then coincide, every update, and hence every
random scan, satisfies detailed balance with respect to `π`, for every measure `π`. For a finite
`π` the updates are Markov kernels; so every sweep is a Markov kernel leaving `π` invariant,
although a sweep is in general not reversible.

## Main definitions

All in the namespace `MeasureTheory.Measure`:

* `gibbsUpdate`: the single-site Gibbs update.
* `gibbsSweep`: the systematic sweep along a list of sites.
* `gibbsRandomScan`: the random scan with site weights `q`.

## Main results

* `isMarkovKernel_gibbsUpdate`, `isReversible_gibbsUpdate`: every update of a finite measure is
  a Markov kernel, and every update is reversible.
* `gibbsUpdate_apply_of_subsingleton`: with one site and a probability measure `π`, every row
  is `π`.
* `gibbsSweep_cons`, `gibbsSweep_append`: the order of a sweep.
* `isMarkovKernel_gibbsSweep`, `invariant_gibbsSweep`: every sweep of a finite measure is a
  Markov kernel and leaves `π` invariant.
* `isMarkovKernel_gibbsRandomScan`, `isReversible_gibbsRandomScan`: a random scan of a finite
  measure with weights summing to `1` is a Markov kernel, and every random scan is reversible.
* `gibbsRandomScan_uniform_eq_glauber`: the uniform random scan is the Glauber dynamics
  `MeasureTheory.Measure.glauber`.

## References

* G. Winkler, *Image Analysis, Random Fields and Markov Chain Monte Carlo Methods*, 2nd ed.,
  Springer, 2003, Section 5.1, (5.1)–(5.3), pp. 113–116, Lemma 5.1.1 and Theorem 5.1.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {S : Type*} {E : S → Type*} [MeasurableSpace (∀ i, E i)]
  [MeasurableSingletonClass (∀ i, E i)]

section Update

variable [Countable (∀ i, E i)]

/-- The **single-site Gibbs update** at the site `i`: the row at `x` is `π` conditioned on the
configurations that agree with `x` off `i`, and the point mass `δ_x` where that event is
`π`-null. -/
def gibbsUpdate (π : Measure (∀ i, E i)) (i : S) : Kernel (∀ i, E i) (∀ i, E i) :=
  Kernel.ofFunOfCountable fun x ↦
    if π {y | ∀ j, j ≠ i → y j = x j} = 0 then Measure.dirac x
    else π[|{y | ∀ j, j ≠ i → y j = x j}]

/-- The row of the Gibbs update at `x`. -/
theorem gibbsUpdate_apply (π : Measure (∀ i, E i)) (i : S) (x : ∀ i, E i) :
    gibbsUpdate π i x = if π {y | ∀ j, j ≠ i → y j = x j} = 0 then Measure.dirac x
      else π[|{y | ∀ j, j ≠ i → y j = x j}] := (rfl)

/-- The row of the Gibbs update, with the conditioning event expressed as a box. -/
theorem gibbsUpdate_apply_pi (π : Measure (∀ i, E i)) (i : S) (x : ∀ i, E i) :
    gibbsUpdate π i x = if π (({i}ᶜ : Set S).pi fun j ↦ {x j}) = 0 then Measure.dirac x
      else π[|({i}ᶜ : Set S).pi fun j ↦ {x j}] := by
  rw [gibbsUpdate_apply, Set.setOf_forall_ne_eq_pi_compl_singleton]

/-- Off the diagonal, the Gibbs update at `i` assigns the conditional mass of `{y}` given
agreement with `x` off `i`; a `π`-null event gives `0` on both sides. -/
theorem gibbsUpdate_apply_singleton_of_ne (π : Measure (∀ i, E i)) (i : S) {x y : ∀ i, E i}
    (hxy : x ≠ y) : gibbsUpdate π i x {y} = π[{y} | {z | ∀ j, j ≠ i → z j = x j}] := by
  rw [gibbsUpdate_apply]
  split_ifs with h
  · simp [cond_eq_zero_of_meas_eq_zero h, hxy]
  · rfl

/-- **The Markov property of the Gibbs update**: every single-site update of a finite measure is
a Markov kernel. -/
instance isMarkovKernel_gibbsUpdate (π : Measure (∀ i, E i)) [IsFiniteMeasure π] (i : S) :
    IsMarkovKernel (gibbsUpdate π i) := by
  refine ⟨fun x ↦ ?_⟩
  rw [gibbsUpdate_apply]
  split_ifs with h
  · infer_instance
  · exact cond_isProbabilityMeasure h

/-- **Reversibility of the Gibbs update** (Winkler, Lemma 5.1.1 and Theorem 5.1.1): every
single-site update satisfies detailed balance with respect to `π`. No finiteness of `π` is
needed. -/
theorem isReversible_gibbsUpdate (π : Measure (∀ i, E i)) (i : S) :
    (gibbsUpdate π i).IsReversible π := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  rcases eq_or_ne x y with rfl | hxy
  · rfl
  rw [gibbsUpdate_apply_singleton_of_ne π i hxy, gibbsUpdate_apply_singleton_of_ne π i hxy.symm,
    Set.setOf_forall_ne_eq_pi_compl_singleton, Set.setOf_forall_ne_eq_pi_compl_singleton]
  exact π.mul_cond_apply_singleton_pi {i}ᶜ x y

/-- For a finite measure `π`, every single-site update leaves `π` invariant. -/
theorem invariant_gibbsUpdate (π : Measure (∀ i, E i)) [IsFiniteMeasure π] (i : S) :
    (gibbsUpdate π i).Invariant π :=
  (isReversible_gibbsUpdate π i).invariant

/-- With a single site, the Gibbs update of a probability measure redraws the whole
configuration from `π`: every row is `π`. -/
@[simp]
theorem gibbsUpdate_apply_of_subsingleton [Subsingleton S] (π : Measure (∀ i, E i))
    [IsProbabilityMeasure π] (i : S) (x : ∀ i, E i) : gibbsUpdate π i x = π := by
  have hB : {y : ∀ i, E i | ∀ j, j ≠ i → y j = x j} = univ :=
    eq_univ_of_forall fun y j hj ↦ absurd (Subsingleton.elim j i) hj
  simp [gibbsUpdate_apply, hB]

/-! ### Sweeps -/

/-- The **systematic sweep** that updates the sites in the order of the list `l`, the first
entry first: the product of the updates in the monoid of kernels, in reverse order. -/
def gibbsSweep (π : Measure (∀ i, E i)) (l : List S) : Kernel (∀ i, E i) (∀ i, E i) :=
  ((l.map (gibbsUpdate π)).reverse).prod

/-- The empty sweep is the identity kernel. -/
@[simp]
theorem gibbsSweep_nil (π : Measure (∀ i, E i)) : gibbsSweep π [] = Kernel.id := by
  simp only [gibbsSweep, List.map_nil, List.reverse_nil, List.prod_nil, Kernel.one_def]

/-- A sweep starting at `i` first updates `i`, then sweeps the rest of the list. -/
theorem gibbsSweep_cons (π : Measure (∀ i, E i)) (i : S) (l : List S) :
    gibbsSweep π (i :: l) = gibbsSweep π l ∘ₖ gibbsUpdate π i := by
  simp only [gibbsSweep, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
    Kernel.mul_def]

/-- The sweep along a single site is the update at that site. -/
@[simp]
theorem gibbsSweep_singleton (π : Measure (∀ i, E i)) (i : S) :
    gibbsSweep π [i] = gibbsUpdate π i := by
  rw [gibbsSweep_cons, gibbsSweep_nil, Kernel.id_comp]

/-- The sweep along `l₁ ++ l₂` is the sweep along `l₁` followed by the sweep along `l₂`. -/
theorem gibbsSweep_append (π : Measure (∀ i, E i)) (l₁ l₂ : List S) :
    gibbsSweep π (l₁ ++ l₂) = gibbsSweep π l₂ ∘ₖ gibbsSweep π l₁ := by
  simp only [gibbsSweep, List.map_append, List.reverse_append, List.prod_append, Kernel.mul_def]

/-- **The Markov property of sweeps**: every sweep of a finite measure is a Markov kernel. -/
instance isMarkovKernel_gibbsSweep (π : Measure (∀ i, E i)) [IsFiniteMeasure π] (l : List S) :
    IsMarkovKernel (gibbsSweep π l) := by
  induction l with
  | nil => rw [gibbsSweep_nil]; infer_instance
  | cons i l ih => rw [gibbsSweep_cons]; infer_instance

/-- **Invariance of sweeps** (Winkler, p. 115): every sweep of a finite measure `π` leaves `π`
invariant. -/
theorem invariant_gibbsSweep (π : Measure (∀ i, E i)) [IsFiniteMeasure π] (l : List S) :
    (gibbsSweep π l).Invariant π := by
  induction l with
  | nil => exact Kernel.Invariant.id π
  | cons i l ih => exact gibbsSweep_cons π i l ▸ ih.comp (invariant_gibbsUpdate π i)

end Update

/-! ### Random scans -/

section RandomScan

variable [Fintype S] [Countable (∀ i, E i)]

/-- The **random scan** that updates the site `i` with weight `q i`: its row at `x` is
`∑ i, q i • gibbsUpdate π i x`. -/
def gibbsRandomScan (π : Measure (∀ i, E i)) (q : S → ℝ≥0∞) : Kernel (∀ i, E i) (∀ i, E i) :=
  Kernel.ofFunOfCountable fun x ↦ ∑ i, q i • gibbsUpdate π i x

/-- The row of the random scan at `x`. -/
theorem gibbsRandomScan_apply (π : Measure (∀ i, E i)) (q : S → ℝ≥0∞) (x : ∀ i, E i) :
    gibbsRandomScan π q x = ∑ i, q i • gibbsUpdate π i x := (rfl)

/-- **The Markov property of random scans**: for a finite measure `π`, a random scan whose
weights sum to `1` is a Markov kernel. -/
theorem isMarkovKernel_gibbsRandomScan (π : Measure (∀ i, E i)) [IsFiniteMeasure π]
    {q : S → ℝ≥0∞} (hq₁ : ∑ i, q i = 1) : IsMarkovKernel (gibbsRandomScan π q) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp [gibbsRandomScan_apply, _root_.sum_apply, hq₁]

/-- **Reversibility of random scans** (Winkler, proof of Theorem 5.1.3): every random scan
satisfies detailed balance with respect to `π`, whatever the weights `q` and the measure `π`. -/
theorem isReversible_gibbsRandomScan (π : Measure (∀ i, E i)) (q : S → ℝ≥0∞) :
    (gibbsRandomScan π q).IsReversible π := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  simp only [gibbsRandomScan_apply, _root_.sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, Kernel.isReversible_iff_singleton.1 (isReversible_gibbsUpdate π i) x y,
    mul_left_comm]

/-- **The uniform random scan is the Glauber dynamics**: for a constant state space `A`, the
random scan with weights `1 / |S|` is `MeasureTheory.Measure.glauber π`. -/
theorem gibbsRandomScan_uniform_eq_glauber {A : Type*} [Countable A] [MeasurableSpace (S → A)]
    [MeasurableSingletonClass (S → A)] (π : Measure (S → A)) :
    gibbsRandomScan (E := fun _ ↦ A) π (fun _ ↦ (Fintype.card S : ℝ≥0∞)⁻¹) = π.glauber := by
  ext1 x
  rw [gibbsRandomScan_apply, glauber_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gibbsUpdate_apply_pi]

end RandomScan

end MeasureTheory.Measure
