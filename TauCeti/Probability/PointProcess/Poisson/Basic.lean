/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Poisson.Basic

import TauCeti.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Poisson random measures

A Poisson random measure is a measurable measure-valued map whose counts on finite families of
disjoint measurable sets of finite intensity are independent Poisson variables, and whose counts
on measurable sets of infinite intensity are almost surely infinite. The sample space and its
probability measure remain explicit, and the state space needs only a measurable structure.
In particular, atomic intensities and multiple occurrences at one location are permitted.

This file provides the defining count API, transfer through equality in distribution and Markov
sample-space extensions, and preservation by measurable mapping and restriction. These operations
are the elementary ingredients of thinning and displacement constructions.

The definition and the mapping and restriction results follow Chapters 3 and 5 of G. Last and
M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018.
-/

public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure Ω} {P' : Measure Ω'}
  {N : Ω → Measure X} {N' : Ω' → Measure X} {Λ : Measure X}

/-- A measurable random measure with independent Poisson counts on disjoint measurable sets of
finite intensity and almost surely infinite counts on measurable sets of infinite intensity.
No topology or simplicity assumption is imposed. -/
def IsPoissonRandomMeasure (P : Measure Ω) (N : Ω → Measure X) (Λ : Measure X) : Prop :=
  Measurable N ∧
    (∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i) ∧ Λ (A i) < ∞) →
      Pairwise (Disjoint on A) →
        iIndepFun (fun i ω => N ω (A i)) P ∧
          ∀ i, HasLaw (fun ω => N ω (A i))
            ((poissonMeasure (Λ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    ∧ ∀ A, MeasurableSet A → Λ A = ∞ → ∀ᵐ ω ∂P, N ω A = ∞

/-- The defining independent-count criterion, usable without unfolding the predicate. -/
theorem isPoissonRandomMeasure_iff :
    IsPoissonRandomMeasure P N Λ ↔
      Measurable N ∧
        (∀ (n : ℕ) (A : Fin n → Set X), (∀ i, MeasurableSet (A i) ∧ Λ (A i) < ∞) →
          Pairwise (Disjoint on A) →
            iIndepFun (fun i ω => N ω (A i)) P ∧
              ∀ i, HasLaw (fun ω => N ω (A i))
                ((poissonMeasure (Λ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P)
        ∧ ∀ A, MeasurableSet A → Λ A = ∞ → ∀ᵐ ω ∂P, N ω A = ∞ :=
  (Iff.rfl)

/-- A Poisson random measure is measurable for the evaluation measurable structure. -/
@[fun_prop]
theorem IsPoissonRandomMeasure.measurable (h : IsPoissonRandomMeasure P N Λ) : Measurable N :=
  (isPoissonRandomMeasure_iff.mp h).1

/-- Counts on a finite disjoint measurable family of finite intensity are independent. -/
theorem IsPoissonRandomMeasure.iIndepFun (h : IsPoissonRandomMeasure P N Λ)
    {n : ℕ} {A : Fin n → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, Λ (A i) < ∞) (hdisj : Pairwise (Disjoint on A)) :
    iIndepFun (fun i ω => N ω (A i)) P :=
  ((isPoissonRandomMeasure_iff.mp h).2.1 n A (fun i => ⟨hA i, hfin i⟩) hdisj).1

/-- A count on a measurable set of finite intensity has the corresponding Poisson law. -/
theorem IsPoissonRandomMeasure.hasLaw (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    HasLaw (fun ω => N ω A)
      ((poissonMeasure (Λ A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P := by
  exact ((isPoissonRandomMeasure_iff.mp h).2.1 1 (fun _ => A) (fun _ => ⟨hA, hfin⟩)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))).2 0

/-- A Poisson count on a measurable set of finite intensity is almost surely a natural
number, including when the intensity of the set is zero. -/
theorem IsPoissonRandomMeasure.ae_exists_eq_natCast (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, N ω A = n := by
  have hm : MeasurableSet (Set.range (Nat.cast : ℕ → ℝ≥0∞)) :=
    (Set.countable_range _).measurableSet
  have hlaw := h.hasLaw hA hfin
  have hmem : ∀ᵐ ω ∂P, N ω A ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) := by
    apply (ae_map_iff hlaw.aemeasurable hm).1
    rw [hlaw.map_eq]
    exact ae_map_mem_range hm Measurable.of_discrete.aemeasurable
  simpa only [Set.mem_range, eq_comm] using hmem

/-- A count on a measurable set of finite intensity is almost surely finite. -/
theorem IsPoissonRandomMeasure.ae_lt_top (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∀ᵐ ω ∂P, N ω A < ∞ := by
  filter_upwards [h.ae_exists_eq_natCast hA hfin] with ω hω
  obtain ⟨k, hk⟩ := hω
  simp [hk]

/-- A count on any set of zero intensity vanishes almost surely. -/
theorem IsPoissonRandomMeasure.ae_eq_zero (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hΛ : Λ A = 0) :
    ∀ᵐ ω ∂P, N ω A = 0 := by
  obtain ⟨B, hAB, hB, hΛB⟩ := exists_measurable_superset_of_null hΛ
  have hz := h.hasLaw hB (by simp [hΛB])
  have hz' : HasLaw (fun ω ↦ N ω B) (Measure.dirac 0) P := by
    simpa [hΛB, poissonMeasure_zero] using hz
  filter_upwards [hz'.ae_eq_of_dirac] with ω hω
  exact measure_mono_null hAB hω

/-- A property that holds `Λ`-almost everywhere holds `N ω`-almost everywhere for almost every
`ω`: the set where it fails has intensity zero, so it almost surely receives no point. -/
theorem IsPoissonRandomMeasure.ae_ae_of_ae (h : IsPoissonRandomMeasure P N Λ) {p : X → Prop}
    (hp : ∀ᵐ x ∂Λ, p x) : ∀ᵐ ω ∂P, ∀ᵐ x ∂N ω, p x := by
  filter_upwards [h.ae_eq_zero (ae_iff.mp hp)] with ω hω using ae_iff.mpr hω

/-- A Poisson random measure with zero intensity is almost surely the zero measure. -/
theorem IsPoissonRandomMeasure.ae_eq_zero_measure (h : IsPoissonRandomMeasure P N (0 : Measure X)) :
    ∀ᵐ ω ∂P, N ω = 0 := by
  filter_upwards [h.ae_eq_zero (A := Set.univ) (by simp)] with ω hω
  exact Measure.measure_univ_eq_zero.mp hω

/-- A random measure on a probability space has zero Poisson intensity if and only if it is
measurable and almost surely the zero measure, on an arbitrary measurable state space. -/
theorem isPoissonRandomMeasure_zero_iff [IsProbabilityMeasure P] :
    IsPoissonRandomMeasure P N (0 : Measure X) ↔ Measurable N ∧ ∀ᵐ ω ∂P, N ω = 0 := by
  refine ⟨fun h => ⟨h.measurable, h.ae_eq_zero_measure⟩, ?_⟩
  rintro ⟨hN, h0⟩
  refine isPoissonRandomMeasure_iff.mpr ⟨hN, ?_, ?_⟩
  · intro n A _ _
    have hzero (i : Fin n) : (fun ω => N ω (A i)) =ᵐ[P] fun _ => (0 : ℝ≥0∞) :=
      h0.mono fun ω hω => by simp [hω]
    refine ⟨iIndepFun_of_ae_eq_const_outside_subsingleton (s := ∅) Set.subsingleton_empty
      (fun i _ => ⟨0, hzero i⟩), fun i => ?_⟩
    simpa only [FunLike.coe_zero, Pi.zero_apply, ENNReal.toNNReal_zero, poissonMeasure_zero,
      Measure.map_dirac, Nat.cast_zero] using hasLaw_dirac_of_ae_eq (hzero i)
  · intro A _ hΛ
    simp at hΛ

/-- Flooring a finite-intensity count and casting back recovers the count almost surely. -/
theorem IsPoissonRandomMeasure.ae_natCast_natFloor_eq (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    ∀ᵐ ω ∂P, (⌊(N ω A).toNNReal⌋₊ : ℝ≥0∞) = N ω A := by
  filter_upwards [h.ae_exists_eq_natCast hA hfin] with ω ⟨n, hn⟩
  simp [hn]

/-- A measurable function `g` of the count on a measurable set of finite intensity has as law the
Poisson law pushed forward by `g ∘ Nat.cast`. -/
theorem IsPoissonRandomMeasure.hasLaw_comp (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) {g : ℝ≥0∞ → Y} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (N ω A)) ((poissonMeasure (Λ A).toNNReal).map (g ∘ Nat.cast)) P := by
  have hp := (hasLaw_map (P := (poissonMeasure (Λ A).toNNReal).map
    (Nat.cast : ℕ → ℝ≥0∞)) hg.aemeasurable).comp (h.hasLaw hA hfin)
  rwa [Measure.map_map hg Measurable.of_discrete] at hp

/-- The natural-valued count on any measurable set of finite intensity has Poisson law. -/
theorem IsPoissonRandomMeasure.hasLaw_natFloor (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    HasLaw (fun ω ↦ ⌊(N ω A).toNNReal⌋₊) (poissonMeasure (Λ A).toNNReal) P := by
  simpa [Function.comp_def] using h.hasLaw_comp hA hfin (by fun_prop : Measurable
    fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊)

/-- The real count of a Poisson random measure on a measurable set of finite intensity has the
real-valued Poisson law of mean the intensity of the set. -/
theorem IsPoissonRandomMeasure.hasLaw_toReal (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hfin : Λ A < ∞) :
    HasLaw (fun ω ↦ (N ω A).toReal) Po(ℝ, (Λ A).toNNReal) P := by
  simpa [Function.comp_def] using h.hasLaw_comp hA hfin ENNReal.measurable_toReal

/-- A count on a measurable set of infinite intensity is almost surely infinite. -/
theorem IsPoissonRandomMeasure.ae_eq_top (h : IsPoissonRandomMeasure P N Λ)
    {A : Set X} (hA : MeasurableSet A) (hΛ : Λ A = ∞) :
    ∀ᵐ ω ∂P, N ω A = ∞ :=
  (isPoissonRandomMeasure_iff.mp h).2.2 A hA hΛ

/-- Counts of a Poisson random measure on any disjoint measurable family are independent.
Sets of infinite intensity are allowed; their counts are almost surely infinite. -/
theorem IsPoissonRandomMeasure.iIndepFun_eval (h : IsPoissonRandomMeasure P N Λ)
    {ι : Type*} {A : ι → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Disjoint on A)) : ProbabilityTheory.iIndepFun (fun i ω ↦ N ω (A i)) P := by
  classical
  apply iIndepFun_iff_finset.mpr
  intro I
  let e := Fintype.equivFin I
  let B (j : Fin (Fintype.card I)) := if Λ (A (e.symm j)) < ∞ then A (e.symm j) else ∅
  have hB j : MeasurableSet (B j) := by dsimp [B]; split_ifs <;> simp_all
  have hfin j : Λ (B j) < ∞ := by dsimp [B]; split_ifs <;> simp_all
  have hsub j : B j ⊆ A (e.symm j) := by dsimp [B]; split_ifs <;> simp
  have hdB : Pairwise (Disjoint on B) := by
    intro i j hij
    exact (hd (by exact_mod_cast e.symm.injective.ne hij)).mono (hsub i) (hsub j)
  let φ (j : Fin (Fintype.card I)) (x : ℝ≥0∞) :=
    if Λ (A (e.symm j)) < ∞ then x else ∞
  have hind := (h.iIndepFun hB hfin hdB).comp φ (fun j ↦ by
    dsimp [φ]; split_ifs <;> fun_prop)
  have heq j : (φ j ∘ fun ω ↦ N ω (B j)) =ᵐ[P] fun ω ↦ N ω (A (e.symm j)) := by
    by_cases hj : Λ (A (e.symm j)) < ∞
    · simp [φ, B, hj, Function.comp_def]
    · filter_upwards [h.ae_eq_top (hA _) (not_lt_top_iff.mp hj)] with ω hω
      simp [φ, hj, hω]
  exact (hind.congr heq).of_precomp (g := e.symm) e.symm.surjective

/-- The independent-count criterion forces the sample measure to be a probability measure. -/
theorem IsPoissonRandomMeasure.isProbabilityMeasure (h : IsPoissonRandomMeasure P N Λ) :
    IsProbabilityMeasure P :=
  (h.iIndepFun (n := 0) (A := fun _ => ∅) (fun _ => .empty)
    (by simp) (by simp)).isProbabilityMeasure

/-- The Poisson property depends only on the law of a measurable random measure. -/
theorem IsPoissonRandomMeasure.of_identDistrib (h : IsPoissonRandomMeasure P N Λ)
    (hN' : Measurable N') (hLaw : IdentDistrib N N' P P') :
    IsPoissonRandomMeasure P' N' Λ := by
  let := h.isProbabilityMeasure
  let : IsProbabilityMeasure P' :=
    (hLaw.hasLaw (hasLaw_map h.measurable.aemeasurable)).isProbabilityMeasure
  refine isPoissonRandomMeasure_iff.mpr ⟨hN', ?_, ?_⟩
  · intro n A hA hd
    have hcounts := (isPoissonRandomMeasure_iff.mp h).2.1 n A hA hd
    have hvec := hLaw.comp (measurable_pi_iff.mpr fun i => Measure.measurable_coe (hA i).1)
    have hpi := hvec.hasLaw (iIndepFun.hasLaw_pi hcounts.2 hcounts.1)
    have hlaw : ∀ i, HasLaw (fun ω => N' ω (A i))
        ((poissonMeasure (Λ (A i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P' :=
      fun i => (hLaw.comp (Measure.measurable_coe (hA i).1)).hasLaw (hcounts.2 i)
    exact ⟨(iIndepFun_iff_hasLaw_pi_pi hlaw).mpr hpi, hlaw⟩
  · intro A hA hΛ
    exact (hLaw.comp (Measure.measurable_coe hA)).ae_snd
      (measurableSet_singleton ∞) (h.ae_eq_top hA hΛ)

/-- Changing a measurable random measure on a null set preserves its Poisson property. -/
theorem IsPoissonRandomMeasure.congr (h : IsPoissonRandomMeasure P N Λ)
    {M : Ω → Measure X} (hM : Measurable M) (hNM : N =ᵐ[P] M) :
    IsPoissonRandomMeasure P M Λ :=
  h.of_identDistrib hM (.of_ae_eq h.measurable.aemeasurable hNM)

/-- Extending the sample space along a Markov kernel `η : Kernel Ω β` preserves the Poisson
random-measure property of the ground realization `z ↦ N z.1` with the same intensity `Λ`. -/
theorem IsPoissonRandomMeasure.compProd_fst {β : Type*} [MeasurableSpace β]
    (h : IsPoissonRandomMeasure P N Λ) (η : Kernel Ω β) [IsMarkovKernel η] :
    IsPoissonRandomMeasure (P ⊗ₘ η) (fun z ↦ N z.1) Λ := by
  let := h.isProbabilityMeasure
  refine h.of_identDistrib (h.measurable.comp measurable_fst)
    ⟨h.measurable.aemeasurable, (h.measurable.comp measurable_fst).aemeasurable, ?_⟩
  rw [← Function.comp_def N Prod.fst, ← Measure.map_map h.measurable measurable_fst,
    ← Measure.fst, Measure.fst_compProd]

/-- Measurable maps send Poisson random measures to Poisson random measures with pushed-forward
intensity. No finiteness assumption on the preimages beyond the tested count sets is needed. -/
theorem IsPoissonRandomMeasure.map (h : IsPoissonRandomMeasure P N Λ)
    {f : X → Y} (hf : Measurable f) :
    IsPoissonRandomMeasure P (fun ω => (N ω).map f) (Λ.map f) := by
  refine isPoissonRandomMeasure_iff.mpr
    ⟨(Measure.measurable_map f hf).comp h.measurable, ?_, ?_⟩
  · intro n A hA hd
    have hc := (isPoissonRandomMeasure_iff.mp h).2.1 n (fun i => f ⁻¹' A i)
      (fun i => ⟨hf (hA i).1, by simpa [Measure.map_apply hf (hA i).1] using (hA i).2⟩)
      (fun i j hij => (hd hij).preimage f)
    simpa only [Measure.map_apply hf, (hA _).1] using hc
  · intro A hA hΛ
    have hc := h.ae_eq_top (hf hA) (by simpa [Measure.map_apply hf hA] using hΛ)
    simpa only [Measure.map_apply hf hA] using hc

/-- Restricting a Poisson random measure to a measurable set restricts its intensity. -/
theorem IsPoissonRandomMeasure.restrict (h : IsPoissonRandomMeasure P N Λ)
    {s : Set X} (hs : MeasurableSet s) :
    IsPoissonRandomMeasure P (fun ω => (N ω).restrict s) (Λ.restrict s) := by
  have hm : Measurable fun ω => (N ω).restrict s := by
    refine Measure.measurable_measure.mpr fun A hA => ?_
    simpa only [Measure.restrict_apply hA, Function.comp_def] using
      (Measure.measurable_coe (hA.inter hs)).comp h.measurable
  refine isPoissonRandomMeasure_iff.mpr ⟨hm, ?_, ?_⟩
  · intro n A hA hd
    have hc := (isPoissonRandomMeasure_iff.mp h).2.1 n (fun i => A i ∩ s)
      (fun i => ⟨(hA i).1.inter hs, by simpa [Measure.restrict_apply (hA i).1] using (hA i).2⟩)
      (fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    simpa only [Measure.restrict_apply, (hA _).1] using hc
  · intro A hA hΛ
    have hc := h.ae_eq_top (hA.inter hs)
      (by simpa [Measure.restrict_apply hA] using hΛ)
    simpa only [Measure.restrict_apply hA] using hc

/-- A Poisson number of occurrences placed at a fixed location is a Poisson random measure.
This permits arbitrary measurable state spaces, positive atomic intensities, and multiplicities. -/
theorem isPoissonRandomMeasure_smul_dirac (r : ℝ≥0) (x : X) :
    IsPoissonRandomMeasure (poissonMeasure r)
      (fun k : ℕ => (k : ℝ≥0∞) • Measure.dirac x) ((r : ℝ≥0∞) • Measure.dirac x) := by
  classical
  refine isPoissonRandomMeasure_iff.mpr ⟨Measurable.of_discrete, ?_, ?_⟩
  swap
  · intro A _ hΛ
    let : IsFiniteMeasure ((r : ℝ≥0∞) • Measure.dirac x) :=
      (Measure.dirac x).smul_finite ENNReal.coe_ne_top
    exact False.elim (measure_ne_top _ A hΛ)
  intro n A hA hd
  have heval (i : Fin n) (k : ℕ) :
      ((k : ℝ≥0∞) • Measure.dirac x) (A i) = if x ∈ A i then (k : ℝ≥0∞) else 0 := by
    by_cases hx : x ∈ A i <;> simp [Measure.dirac_apply' _ (hA i).1, hx]
  have hrate (i : Fin n) :
      (((r : ℝ≥0∞) • Measure.dirac x) (A i)).toNNReal = if x ∈ A i then r else 0 := by
    by_cases hx : x ∈ A i <;> simp [Measure.dirac_apply' _ (hA i).1, hx]
  constructor
  · apply iIndepFun_of_ae_eq_const_outside_subsingleton (s := {i | x ∈ A i})
    · intro i hi j hj
      by_contra hij
      exact Set.disjoint_left.mp (hd hij) hi hj
    · intro i hi
      simp only [Set.mem_ofPred_eq] at hi
      exact ⟨0, Filter.Eventually.of_forall fun k => by simp [heval, hi]⟩
  · intro i
    by_cases hx : x ∈ A i
    · simpa only [heval, hrate, hx, ↓reduceIte] using
        (hasLaw_map (P := poissonMeasure r) (X := (Nat.cast : ℕ → ℝ≥0∞))
          Measurable.of_discrete.aemeasurable)
    · simpa only [heval, hrate, hx, ↓reduceIte, poissonMeasure_zero,
        Measure.map_dirac, Nat.cast_zero] using
        (hasLaw_dirac_of_ae_eq (P := poissonMeasure r)
          (X := fun _ : ℕ => (0 : ℝ≥0∞)) Filter.EventuallyEq.rfl)

end TauCeti.Probability
