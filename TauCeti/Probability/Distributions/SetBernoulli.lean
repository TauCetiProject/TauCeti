/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.StochasticOrder.UpperSets
import Mathlib.Probability.Independence.InfinitePi

/-!
# Bernoulli random sets

Under Mathlib's `setBer(u, p)`, each element of `u` belongs to the random set with probability
`p`, independently of the others. Pulling back along an embedding preserves this law on the
pulled-back eligible set. For a finite set `F ⊆ u` this file computes the probability that every
element of `F` belongs to the random set, `p ^ #F`, and the probability that none of them does,
`(1 - p) ^ #F`. More generally, for disjoint finite `A, B ⊆ u`, all of `A` and none of `B`
belong to it with probability `p ^ #A * (1 - p) ^ #B`. These are the cylinder events read off
finitely many coordinates of the product measure behind `setBer(u, p)`.

The random sets `setBer(u, p)` for all parameters `p` are coupled monotonically: if `U` is a family
of independent uniform random variables on `[0, 1]` indexed by `ι`, then `{i ∈ u | U i < p}` has law
`setBer(u, p)`, and these sets grow with `p`. Consequently `setBer(u, p)` is nondecreasing in `p`
for the stochastic order `TauCeti.StochasticLE`: the probability of every measurable increasing
event, an upper set of `Set ι`, is nondecreasing in `p`.

## Main results

* `ProbabilityTheory.map_preimage_setBernoulli` — preimages under embeddings preserve the
  Bernoulli law on the pulled-back eligible set;
* `ProbabilityTheory.setBernoulli_setOf_subset` — every element of `F` belongs to the random set
  with probability `p ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_disjoint` — no element of `F` belongs to the random set
  with probability `(1 - p) ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_subset_and_disjoint` — for disjoint `A, B ⊆ u`, every
  element of `A` and no element of `B` belongs to the random set with probability
  `p ^ #A * (1 - p) ^ #B`;
* `ProbabilityTheory.map_infinitePi_volume_eq_setBernoulli` — the monotone coupling: the image of
  the product of uniform laws on `[0, 1]` under `U ↦ {i | i ∈ u ∧ U i < p}` is `setBer(u, p)`;
* `ProbabilityTheory.stochasticLE_setBernoulli` — for `p ≤ q`, `setBer(u, p)` is stochastically
  dominated by `setBer(u, q)`: a measurable upper set of `Set ι` has probability nondecreasing in
  `p`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 3.4,
  Theorem 3.27.
* H. Duminil-Copin, *Introduction to Bernoulli percolation*, lecture notes, IHÉS, 2018,
  Proposition 2.1 and Corollary 2.2.
-/

public section

open MeasureTheory Measure unitInterval
open scoped ENNReal Finset

namespace ProbabilityTheory

variable {ι : Type*} {u : Set ι} {F : Finset ι}

/-- Pulling a Bernoulli random set back along an embedding pulls back its set of eligible
coordinates, without changing the parameter `p`. -/
theorem map_preimage_setBernoulli {κ : Type*} (e : κ ↪ ι) (p : I) :
    setBer(u, p).map (fun s => e ⁻¹' s) = setBer(e ⁻¹' u, p) := by
  have hprod :
      (infinitePi fun i : ι => Ber(i ∈ u, False, p)).map
        (fun f : ι → Prop => fun i : κ => f (e i)) =
      infinitePi (fun i : κ => Ber(e i ∈ u, False, p)) :=
    map_infinitePi_infinitePi_of_inj e.injective
  have hpre : Measurable (fun s : Set ι => e ⁻¹' s) :=
    measurable_set_iff.2 fun i => measurable_set_mem (e i)
  have hcoordMeas : Measurable (fun f : ι → Prop => fun i : κ => f (e i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have hcomp : (fun s : Set ι => e ⁻¹' s) ∘ (fun f : ι → Prop => {i | f i}) =
      (fun f : κ → Prop => {i | f i}) ∘ (fun (f : ι → Prop) (i : κ) => f (e i)) := by
    funext f
    ext i
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [setBernoulli_eq_map, setBernoulli_eq_map]
  simp only [Set.mem_preimage]
  rw [map_map (f := fun f : ι → Prop => {i | f i}) hpre
    MeasurableEquiv.setOfPred.measurable, hcomp,
    ← map_map (g := fun f : κ → Prop => {i | f i}) MeasurableEquiv.setOfPred.measurable
      hcoordMeas, hprod]

/-- The elements `i` of a finite set `F ⊆ u` have the prescribed memberships `b i` in the random
set of `setBer(u, p)` with probability `∏ i ∈ F, Ber(True, False, p) {b i}`: the event is the
cylinder over `F` of the product measure, and each of its factors is a Bernoulli mass. -/
private theorem setBernoulli_setOf_forall_mem_iff (p : I) (hF : (F : Set ι) ⊆ u) (b : ι → Prop) :
    setBer(u, p) {s | ∀ i ∈ F, (i ∈ s ↔ b i)} = ∏ i ∈ F, Ber(True, False, p) {b i} := by
  have : (fun P : ι → Prop ↦ {i | P i}) ⁻¹' {s | ∀ i ∈ F, (i ∈ s ↔ b i)} =
      Set.pi F fun i ↦ {b i} := by
    ext P
    simp
  rw [setBernoulli_apply', this]
  refine (infinitePi_pi _ fun _ _ ↦ MeasurableSet.singleton _).trans <|
    Finset.prod_congr rfl fun i hi ↦ ?_
  rw [eq_true (hF hi)]

/-- Every element of a finite set `F ⊆ u` belongs to the random set of `setBer(u, p)` with
probability `p ^ #F`. -/
theorem setBernoulli_setOf_subset (p : I) (hF : (F : Set ι) ⊆ u) :
    setBer(u, p) {s | (F : Set ι) ⊆ s} = (toNNReal p : ℝ≥0∞) ^ #F := by
  simpa [Set.subset_def] using setBernoulli_setOf_forall_mem_iff p hF fun _ ↦ True

/-- Every element of a finite set `F ⊆ u` belongs to the random set of `setBer(u, p)` with
probability `p ^ #F`. -/
theorem setBernoulli_real_setOf_subset (p : I) (hF : (F : Set ι) ⊆ u) :
    setBer(u, p).real {s | (F : Set ι) ⊆ s} = (p : ℝ) ^ #F := by
  simp [measureReal_def, setBernoulli_setOf_subset p hF]

/-- No element of a finite set `F ⊆ u` belongs to the random set of `setBer(u, p)` with
probability `(1 - p) ^ #F`. -/
theorem setBernoulli_setOf_disjoint (p : I) (hF : (F : Set ι) ⊆ u) :
    setBer(u, p) {s | Disjoint (F : Set ι) s} = (toNNReal (σ p) : ℝ≥0∞) ^ #F := by
  simpa [Set.disjoint_left] using setBernoulli_setOf_forall_mem_iff p hF fun _ ↦ False

/-- No element of a finite set `F ⊆ u` belongs to the random set of `setBer(u, p)` with
probability `(1 - p) ^ #F`. -/
theorem setBernoulli_real_setOf_disjoint (p : I) (hF : (F : Set ι) ⊆ u) :
    setBer(u, p).real {s | Disjoint (F : Set ι) s} = (1 - p : ℝ) ^ #F := by
  simp [measureReal_def, setBernoulli_setOf_disjoint p hF]

/-- For disjoint finite sets `A, B ⊆ u`, every element of `A` and no element of `B` belongs to
the random set of `setBer(u, p)` with probability `p ^ #A * (1 - p) ^ #B`. -/
theorem setBernoulli_setOf_subset_and_disjoint (p : I) {A B : Finset ι} (hA : (A : Set ι) ⊆ u)
    (hB : (B : Set ι) ⊆ u) (hAB : Disjoint A B) :
    setBer(u, p) {s | (A : Set ι) ⊆ s ∧ Disjoint (B : Set ι) s} =
      (toNNReal p : ℝ≥0∞) ^ #A * (toNNReal (σ p) : ℝ≥0∞) ^ #B := by
  classical
  have hev : {s : Set ι | (A : Set ι) ⊆ s ∧ Disjoint (B : Set ι) s} =
      {s | ∀ i ∈ A ∪ B, (i ∈ s ↔ i ∈ A)} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.subset_def, Set.disjoint_left, Finset.mem_coe,
      Finset.mem_union]
    constructor
    · rintro ⟨hAs, hBs⟩ i (hi | hi)
      · exact iff_of_true (hAs i hi) hi
      · exact iff_of_false (hBs hi) (Finset.disjoint_right.mp hAB hi)
    · intro h
      exact ⟨fun i hi ↦ (h i (.inl hi)).mpr hi,
        fun i hi his ↦ Finset.disjoint_right.mp hAB hi ((h i (.inr hi)).mp his)⟩
  have hA' : ∏ i ∈ A, Ber(True, False, p) {i ∈ A} = (toNNReal p : ℝ≥0∞) ^ #A := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [eq_true hi]
    simp
  have hB' : ∏ i ∈ B, Ber(True, False, p) {i ∈ A} = (toNNReal (σ p) : ℝ≥0∞) ^ #B := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [eq_false (Finset.disjoint_right.mp hAB hi)]
    simp
  rw [hev, setBernoulli_setOf_forall_mem_iff p (by simpa using And.intro hA hB),
    Finset.prod_union hAB, hA', hB']

/-- For disjoint finite sets `A, B ⊆ u`, every element of `A` and no element of `B` belongs to
the random set of `setBer(u, p)` with probability `p ^ #A * (1 - p) ^ #B`. -/
theorem setBernoulli_real_setOf_subset_and_disjoint (p : I) {A B : Finset ι}
    (hA : (A : Set ι) ⊆ u) (hB : (B : Set ι) ⊆ u) (hAB : Disjoint A B) :
    setBer(u, p).real {s | (A : Set ι) ⊆ s ∧ Disjoint (B : Set ι) s} =
      (p : ℝ) ^ #A * (1 - p : ℝ) ^ #B := by
  simp [measureReal_def, setBernoulli_setOf_subset_and_disjoint p hA hB hAB]

/-! ### The monotone coupling -/

/-- The indicator of the event `U < p`, for `U` uniform on `[0, 1]`, is a Bernoulli variable
with parameter `p`. -/
theorem map_volume_lt_eq_bernoulliMeasure (p : I) :
    (volume : Measure I).map (· < p) = Ber(True, False, p) := by
  have hm : Measurable fun x : I => x < p := measurableSet_setOfPred.1 measurableSet_Iio
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_ <;> intro s hs hT hF <;> rw [map_apply hm hs]
  · have : (· < p) ⁻¹' s = Set.univ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]
  · have : (· < p) ⁻¹' s = Set.Iio p := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    rw [this, volume_Iio, ENNReal.ofReal_eq_coe_nnreal (nonneg p)]
    rfl
  · have : (· < p) ⁻¹' s = Set.Ici p := by
      ext x
      by_cases hx : x < p
      · simp [hx, hT, hx.not_ge]
      · simp [hx, hF, not_lt.1 hx]
    rw [this, volume_Ici, ← coe_symm_eq, ENNReal.ofReal_eq_coe_nnreal (nonneg (σ p))]
    rfl
  · have : (· < p) ⁻¹' s = ∅ := by
      ext x; by_cases hx : x < p <;> simp [hx, hT, hF]
    simp [this]

/-- The set of indices `i ∈ u` whose coordinate lies below `p` depends measurably on the family of
coordinates. -/
private theorem measurable_setOf_mem_and_lt (u : Set ι) (p : I) :
    Measurable fun U : ι → I => {i | i ∈ u ∧ U i < p} :=
  measurable_set_iff.2 fun i =>
    measurable_const.and ((measurableSet_setOfPred.1 measurableSet_Iio).comp
      (measurable_pi_apply i))

variable (u) in
/-- **The monotone coupling.** If `U` is a family of independent uniform random variables on
`[0, 1]`, then the random set `{i | i ∈ u ∧ U i < p}` has law `setBer(u, p)`. As these sets grow
with `p`, this realises all the measures `setBer(u, p)` on one probability space, monotonically
in `p`. -/
theorem map_infinitePi_volume_eq_setBernoulli (p : I) :
    (infinitePi fun _ : ι => (volume : Measure I)).map (fun U => {i | i ∈ u ∧ U i < p}) =
      setBer(u, p) := by
  have hf (i : ι) : Measurable fun x : I => i ∈ u ∧ x < p :=
    measurable_const.and (measurableSet_setOfPred.1 measurableSet_Iio)
  have hU : Measurable fun (U : ι → I) (i : ι) => i ∈ u ∧ U i < p :=
    .of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hP : Measurable fun P : ι → Prop => {i | P i} := MeasurableEquiv.setOfPred.measurable
  have hcomp : (fun U : ι → I => {i | i ∈ u ∧ U i < p}) =
      (fun P : ι → Prop => {i | P i}) ∘ fun U i => i ∈ u ∧ U i < p := rfl
  rw [hcomp, ← map_map hP hU, infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I)) hf,
    setBernoulli_eq_map]
  congr 2
  funext i
  by_cases hi : i ∈ u
  · simp [hi, map_volume_lt_eq_bernoulliMeasure]
  · simp [hi]

/-- **Increasing events are monotone in the parameter.** For `p ≤ q`, the Bernoulli random set
with parameter `p` is stochastically dominated by the one with parameter `q`: every measurable
upper set `S` of `Set ι` has `setBer(u, p) S ≤ setBer(u, q) S`. -/
theorem stochasticLE_setBernoulli {p q : I} (hpq : p ≤ q) :
    TauCeti.StochasticLE setBer(u, p) setBer(u, q) := by
  rw [← map_infinitePi_volume_eq_setBernoulli u p, ← map_infinitePi_volume_eq_setBernoulli u q]
  exact TauCeti.stochasticLE_map_of_ae_le (measurable_setOf_mem_and_lt u p).aemeasurable
    (measurable_setOf_mem_and_lt u q).aemeasurable
    (.of_forall fun _ _ hi => ⟨hi.1, hi.2.trans_le hpq⟩)

end ProbabilityTheory
