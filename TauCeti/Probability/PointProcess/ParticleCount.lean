/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple

/-!
# Particle counts of finite labelled configurations

A labelled configuration of finitely many particles in `E` is a map `x : ι → E`. The count of
a window `B` is the number of labels whose particle lies in `B`, so coincident particles are
counted with multiplicity. Counts are sums of indicators, are additive on disjoint windows
(also over finite families, `particleCount_biUnion`), are subadditive over finite covers
(`particleCount_le_sum`), ignore relabelling, and turn powers into products of one-particle
factors.

Counts are measurable for measurable windows. For a null-measurable window they are almost
everywhere measurable under any product of sigma-finite measures, so finite point processes
given by densities on labelled configurations need no measurable representative of a window.

On a measurable window the count is the count of the point measure `∑ᵢ δ_{xᵢ}` of the configuration
(`TauCeti.PointMeasure.count_ofTuple_eq_particleCount`).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

variable {ι E : Type*} [Fintype ι]

/-- The number of labelled particles in a window, counting multiplicity. -/
def particleCount (x : ι → E) (B : Set E) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ x i ∈ B).card

/-- The defining cardinality of the particles whose coordinates belong to a window. -/
theorem particleCount_def (x : ι → E) (B : Set E) [DecidablePred (· ∈ B)] :
    particleCount x B = (Finset.univ.filter fun i ↦ x i ∈ B).card := by
  rw [particleCount]
  congr

/-- A count is the sum over the particles of the indicator of the window. -/
theorem particleCount_eq_sum_indicator (x : ι → E) (B : Set E) :
    particleCount x B = ∑ i, B.indicator 1 (x i) := by
  classical
  simp [particleCount_def, Set.indicator_apply, Finset.sum_boole]

/-- A count is the sum of the indicator of the window over the choices of one label. This is the
one-point case of the sums over injective choices of labels that define correlation functions. -/
theorem sum_embedding_fin_one_indicator (R : Type*) [AddCommMonoidWithOne R] (x : ι → E)
    (B : Set E) : ∑ a : Fin 1 ↪ ι, B.indicator (1 : E → R) (x (a 0)) = particleCount x B := by
  classical
  -- Mathlib has no lemma for the values of `Equiv.embeddingUnique`: by definition it evaluates
  -- at the default element of `Fin 1`, which is `0`.
  have ha (a : Fin 1 ↪ ι) : Equiv.embeddingUnique a = a 0 :=
    congrArg a (Subsingleton.elim default 0)
  simp only [← ha]
  rw [(Equiv.embeddingUnique (α := Fin 1) (β := ι)).sum_comp
    fun i ↦ B.indicator (1 : E → R) (x i), particleCount_def]
  simp [Set.indicator_apply]

/-- A count never exceeds the number of particles. -/
theorem particleCount_le (x : ι → E) (B : Set E) : particleCount x B ≤ Fintype.card ι := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- Counting all particles gives their number, including the empty family. -/
@[simp]
theorem particleCount_univ (x : ι → E) : particleCount x Set.univ = Fintype.card ι := by
  simp [particleCount]

/-- The empty window contains no particle. -/
@[simp]
theorem particleCount_empty (x : ι → E) : particleCount x ∅ = 0 := by
  simp [particleCount]

/-- The empty configuration has no particle in any window. -/
@[simp]
theorem particleCount_of_isEmpty [IsEmpty ι] (x : ι → E) (B : Set E) :
    particleCount x B = 0 := by
  simp [particleCount_eq_sum_indicator]

/-- A gap means that every particle avoids the window. -/
@[simp]
theorem particleCount_eq_zero_iff (x : ι → E) (B : Set E) :
    particleCount x B = 0 ↔ ∀ i, x i ∉ B := by
  classical
  simp [particleCount, Finset.filter_eq_empty_iff]

/-- Counts do not depend on how the particles are labelled. -/
@[simp]
theorem particleCount_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : ι → E)
    (B : Set E) : particleCount (x ∘ e) B = particleCount x B := by
  simp only [particleCount_eq_sum_indicator, Function.comp_apply]
  exact e.sum_comp fun i ↦ B.indicator 1 (x i)

/-- Counting the images of the particles in a window counts the particles in its preimage. -/
theorem particleCount_preimage {F : Type*} (f : E → F) (x : ι → E) (B : Set F) :
    particleCount (f ∘ x) B = particleCount x (f ⁻¹' B) := by
  simp only [particleCount_eq_sum_indicator, Function.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (Set.indicator_comp_right (g := 1) _).symm

/-- Counts are additive on disjoint windows. -/
theorem particleCount_union (x : ι → E) {B C : Set E} (h : Disjoint B C) :
    particleCount x (B ∪ C) = particleCount x B + particleCount x C := by
  simp only [particleCount_eq_sum_indicator, Set.indicator_union_of_disjoint h,
    Finset.sum_add_distrib]

/-- Windows that contain the same particles have the same count. -/
theorem particleCount_congr (x : ι → E) {B C : Set E} (h : ∀ i, x i ∈ B ↔ x i ∈ C) :
    particleCount x B = particleCount x C := by
  classical
  simp only [particleCount_def, h]

/-- Counts are additive over a finite family of pairwise disjoint windows. -/
theorem particleCount_biUnion (x : ι → E) {κ : Type*} {I : Finset κ} {B : κ → Set E}
    (h : (I : Set κ).PairwiseDisjoint B) :
    particleCount x (⋃ k ∈ I, B k) = ∑ k ∈ I, particleCount x (B k) := by
  classical
  simp only [particleCount_def, Set.mem_iUnion, exists_prop]
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp
  · intro k hk l hl hkl
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    exact fun i _ hik hil ↦ Set.disjoint_left.1 (h hk hl hkl) hik hil

/-- The count of a window covered by a finite family of windows is at most the sum of their
counts. -/
theorem particleCount_le_sum (x : ι → E) {κ : Type*} (I : Finset κ) (B : κ → Set E) {C : Set E}
    (hC : C ⊆ ⋃ k ∈ I, B k) :
    particleCount x C ≤ ∑ k ∈ I, particleCount x (B k) := by
  classical
  simp only [particleCount_def]
  refine le_trans ?_ (Finset.card_biUnion_le (s := I)
    (t := fun k ↦ Finset.univ.filter fun i ↦ x i ∈ B k))
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨k, hk, hik⟩ := Set.mem_iUnion₂.1 (hC (Finset.mem_filter.1 hi).2)
  exact Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_filter.2 ⟨Finset.mem_univ _, hik⟩⟩

/-- Raising `z` to a particle count gives the product of the one-particle generating factors. -/
theorem pow_particleCount {M : Type*} [CommMonoid M] (x : ι → E) (B : Set E) (z : M) :
    z ^ particleCount x B = ∏ i, B.mulIndicator (fun _ ↦ z) (x i) := by
  classical
  simp [particleCount, Set.mulIndicator, Finset.prod_ite]

/-- A product of powers of window counts is the product over the particles of the products
of their one-window factors. The windows may overlap. -/
theorem prod_pow_particleCount {κ M : Type*} [Fintype κ] [CommMonoid M] (x : ι → E)
    (B : κ → Set E) (z : κ → M) :
    ∏ k, z k ^ particleCount x (B k) = ∏ i, ∏ k, (B k).mulIndicator (fun _ ↦ z k) (x i) := by
  simp_rw [pow_particleCount]
  exact Finset.prod_comm

section Measurable

variable [MeasurableSpace E]

/-- Particle counts are measurable for measurable windows. -/
theorem measurable_particleCount {B : Set E} (hB : MeasurableSet B) :
    Measurable (fun x : ι → E ↦ particleCount x B) := by
  simp_rw [particleCount_eq_sum_indicator]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_one.indicator hB).comp (measurable_pi_apply i)

/-- Particle counts are almost everywhere measurable for null-measurable windows, for every
product of a sigma-finite reference measure. -/
theorem aemeasurable_particleCount {μ : Measure E} [SigmaFinite μ] {B : Set E}
    (hB : NullMeasurableSet B μ) :
    AEMeasurable (fun x : ι → E ↦ particleCount x B) (Measure.pi fun _ ↦ μ) := by
  simp_rw [particleCount_eq_sum_indicator]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦
    (aemeasurable_one.indicator₀ hB).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval _ i)

/-- On a measurable window the point measure of a tuple counts the particles of the tuple. -/
theorem PointMeasure.count_ofTuple_eq_particleCount [TopologicalSpace E] {n : ℕ} (x : Fin n → E)
    {B : Set E} (hB : MeasurableSet B) :
    (PointMeasure.ofTuple x).count B = particleCount x B := by
  classical
  rw [PointMeasure.count_ofTuple x hB, particleCount_def]

end Measurable

end TauCeti
