/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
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

## Main results

* `ProbabilityTheory.map_preimage_setBernoulli` — preimages under embeddings preserve the
  Bernoulli law on the pulled-back eligible set;
* `ProbabilityTheory.setBernoulli_setOf_subset` — every element of `F` belongs to the random set
  with probability `p ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_disjoint` — no element of `F` belongs to the random set
  with probability `(1 - p) ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_subset_and_disjoint` — for disjoint `A, B ⊆ u`, every
  element of `A` and no element of `B` belongs to the random set with probability
  `p ^ #A * (1 - p) ^ #B`.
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

end ProbabilityTheory
