/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Bernoulli.Uniform
public import TauCeti.Probability.StochasticOrder.UpperSets
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Process.Tail.InfinitePi

/-!
# Bernoulli random sets

Under Mathlib's `setBer(u, p)`, each element of `u` belongs to the random set with probability
`p`, independently of the others. Pulling back along an embedding preserves this law on the
pulled-back eligible set, and the pullbacks along embeddings with pairwise disjoint images are
independent. The trace `s ∩ D` of the random set on a set `D` is again a Bernoulli
random set, with eligible set `u ∩ D`; traces on disjoint sets are independent. For a finite set
`F ⊆ u` this file computes the probability that every element of `F` belongs to the random set,
`p ^ #F`, and the probability that none of them does, `(1 - p) ^ #F`. More generally, for disjoint
finite `A, B ⊆ u`, all of `A` and none of `B` belong to it with probability
`p ^ #A * (1 - p) ^ #B`, so the random set meets a finite `S ⊆ u` in exactly a given `A ⊆ S` with
probability `p ^ #A * (1 - p) ^ (#S - #A)`. For a finite `F` the number of elements of the random
set in `F` has the binomial law `Bin(#(u ∩ F), p)`. These are the cylinder events read off
finitely many coordinates of the product measure behind `setBer(u, p)`.

The random sets `setBer(u, p)` for all parameters `p` are coupled monotonically: if `U` is a family
of independent uniform random variables on `[0, 1]` indexed by `ι`, then `{i ∈ u | U i < p}` has law
`setBer(u, p)`, and these sets grow with `p`. Consequently `setBer(u, p)` is nondecreasing in `p`
for the stochastic order `TauCeti.StochasticLE`: the probability of every measurable increasing
event, an upper set of `Set ι`, is nondecreasing in `p`.

The membership events of distinct elements are independent, so Kolmogorov's zero–one law applies:
a measurable event that does not change when the random set is modified at finitely many elements
has probability `0` or `1`.

## Main results

* `ProbabilityTheory.hasLaw_setBernoulli` — a random set with independent memberships, of
  probability `p` for the elements of `u` and `0` for the others, has law `setBer(u, p)`;
* `ProbabilityTheory.map_preimage_setBernoulli` — preimages under embeddings preserve the
  Bernoulli law on the pulled-back eligible set;
* `ProbabilityTheory.map_pi_preimage_setBernoulli` — preimages under embeddings with pairwise
  disjoint images are independent Bernoulli random sets;
* `ProbabilityTheory.iIndepFun_inter_setBernoulli` — the traces on pairwise disjoint sets are
  independent;
* `ProbabilityTheory.setBernoulli_setOf_subset` — every element of `F` belongs to the random set
  with probability `p ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_disjoint` — no element of `F` belongs to the random set
  with probability `(1 - p) ^ #F`;
* `ProbabilityTheory.setBernoulli_setOf_subset_and_disjoint` — for disjoint `A, B ⊆ u`, every
  element of `A` and no element of `B` belongs to the random set with probability
  `p ^ #A * (1 - p) ^ #B`;
* `ProbabilityTheory.setBernoulli_setOf_inter_eq` — for finite `S ⊆ u` and `A ⊆ S`, the random set
  meets `S` in exactly `A` with probability `p ^ #A * (1 - p) ^ (#S - #A)`;
* `ProbabilityTheory.map_infinitePi_volume_eq_setBernoulli` — the monotone coupling: the image of
  the product of uniform laws on `[0, 1]` under `U ↦ {i | i ∈ u ∧ U i < p}` is `setBer(u, p)`;
* `ProbabilityTheory.setBernoulli_eq_zero_or_one` — Kolmogorov's zero–one law: an event
  insensitive to finitely many elements has probability `0` or `1`;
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

/-- **Independent memberships characterise Bernoulli random sets.** If the events `i ∈ X` are
independent, with probability `p` for `i ∈ u` and probability `0` for `i ∉ u`, then the random set
`X` has law `setBer(u, p)`. -/
theorem hasLaw_setBernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Set ι} {p : I}
    (hX : AEMeasurable X P) (hind : iIndepFun (fun i ω ↦ i ∈ X ω) P)
    (hp : ∀ i ∈ u, P {ω | i ∈ X ω} = toNNReal p) (h0 : ∀ i ∉ u, P {ω | i ∈ X ω} = 0) :
    HasLaw X setBer(u, p) P := by
  classical
  have := hind.isProbabilityMeasure
  have hmem (i : ι) : AEMeasurable (fun ω ↦ i ∈ X ω) P :=
    (measurable_set_mem i).comp_aemeasurable hX
  -- The law of a random proposition is determined by the probability that it is true.
  have htrue (i : ι) : P.map (fun ω ↦ i ∈ X ω) {True} = Ber(i ∈ u, False, p) {True} := by
    rw [map_apply_of_aemeasurable (hmem i) (measurableSet_singleton _),
      bernoulliMeasure_apply p (measurableSet_singleton _)]
    by_cases hi : i ∈ u
    · simpa [Set.preimage, hi] using hp i hi
    · simpa [Set.preimage, hi] using h0 i hi
  have hlaw (i : ι) : HasLaw (fun ω ↦ i ∈ X ω) Ber(i ∈ u, False, p) P := by
    refine ⟨hmem i, Measure.ext_of_singleton fun a ↦ ?_⟩
    have := (Measure.isProbabilityMeasure_map_iff (hmem i)).2 ‹_›
    by_cases ha : a
    · simpa only [eq_true ha] using htrue i
    · have hcompl : ({False} : Set Prop) = {True}ᶜ := by
        ext b
        simp
      rw [eq_false ha, hcompl, prob_compl_eq_one_sub (measurableSet_singleton _),
        prob_compl_eq_one_sub (measurableSet_singleton _), htrue i]
  have hmeas : Measurable fun q : ι → Prop ↦ {i | q i} := MeasurableEquiv.setOfPred.measurable
  have hpi := hind.hasLaw_infinitePi hlaw
    (MeasurableEquiv.setOfPred.symm.measurable.comp_aemeasurable hX)
  refine ⟨hX, ?_⟩
  -- The set of the `i` with `i ∈ X ω` is `X ω` by definition.
  rw [setBernoulli_eq_map, ← hpi.map_eq, AEMeasurable.map_map_of_aemeasurable
    hmeas.aemeasurable hpi.aemeasurable]
  exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)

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

/-- **Pulling back along disjoint embeddings.** An embedding `e` of a disjoint union `Σ k, α k`
into `ι` is a family of embeddings of the types `α k` with pairwise disjoint images. The pullbacks
of a Bernoulli random set along these embeddings are independent Bernoulli random sets, whose
eligible sets are the pullbacks of `u`. -/
theorem map_pi_preimage_setBernoulli {κ : Type*} {α : κ → Type*} (e : (Σ k, α k) ↪ ι) (p : I) :
    setBer(u, p).map (fun s k ↦ (fun a : α k ↦ e ⟨k, a⟩) ⁻¹' s) =
      infinitePi fun k ↦ setBer((fun a : α k ↦ e ⟨k, a⟩) ⁻¹' u, p) := by
  have hset (k : κ) : Measurable fun P : α k → Prop ↦ {a | P a} :=
    MeasurableEquiv.setOfPred.measurable
  have hsets : Measurable fun (P : ∀ k, α k → Prop) (k : κ) ↦ {a | P k a} :=
    .of_eval fun k ↦ (hset k).comp (measurable_pi_apply k)
  have hpre : Measurable fun s : Set ι ↦ e ⁻¹' s :=
    measurable_set_iff.2 fun i ↦ measurable_set_mem (e i)
  have hsplit : Measurable fun (s : Set (Σ k, α k)) (k : κ) ↦ (Sigma.mk k : α k → _) ⁻¹' s :=
    .of_eval fun k ↦ measurable_set_iff.2 fun a ↦ measurable_set_mem (⟨k, a⟩ : Σ k, α k)
  have hcurry : (fun (s : Set (Σ k, α k)) (k : κ) ↦ (Sigma.mk k : α k → _) ⁻¹' s) ∘
        (fun P : (Σ k, α k) → Prop ↦ {i | P i}) =
      (fun (P : ∀ k, α k → Prop) (k : κ) ↦ {a | P k a}) ∘
        MeasurableEquiv.piCurry fun _ _ ↦ Prop := by
    funext P k
    ext a
    simp [MeasurableEquiv.coe_piCurry, Sigma.curry]
  calc setBer(u, p).map (fun s k ↦ (fun a : α k ↦ e ⟨k, a⟩) ⁻¹' s)
      -- pull back to the disjoint union, and then to each of its parts
      _ = setBer(e ⁻¹' u, p).map fun s k ↦ (Sigma.mk k : α k → _) ⁻¹' s := by
        rw [← map_preimage_setBernoulli e p, map_map hsplit hpre]
        simp only [Function.comp_def, Set.preimage_preimage]
      -- on indicators, the second step is currying
      _ = ((infinitePi fun i : Σ k, α k ↦ Ber(i ∈ e ⁻¹' u, False, p)).map
            (MeasurableEquiv.piCurry fun _ _ ↦ Prop)).map fun P k ↦ {a | P k a} := by
        rw [setBernoulli_eq_map, map_map (f := fun P : (Σ k, α k) → Prop ↦ {i | P i}) hsplit
          MeasurableEquiv.setOfPred.measurable, map_map hsets (MeasurableEquiv.measurable _),
          hcurry]
      _ = _ := by
        rw [infinitePi_map_piCurry fun k (a : α k) ↦ Ber((⟨k, a⟩ : Σ k, α k) ∈ e ⁻¹' u, False, p),
          infinitePi_map_pi _ hset]
        simp only [setBernoulli_eq_map, Set.mem_preimage]

variable (u) in
/-- The trace `s ∩ D` on a set `D` of a Bernoulli random set of `setBer(u, p)` is a Bernoulli random
set of `setBer(u ∩ D, p)`. -/
theorem map_inter_setBernoulli (D : Set ι) (p : I) :
    setBer(u, p).map (· ∩ D) = setBer(u ∩ D, p) := by
  have hf : ∀ i, Measurable fun x : Prop => x ∧ i ∈ D := fun i =>
    measurable_id.and measurable_const
  have hcomp : (fun s : Set ι => s ∩ D) ∘ (fun P : ι → Prop => {i | P i}) =
      (fun P : ι → Prop => {i | P i}) ∘ fun P i => P i ∧ i ∈ D := by
    funext P
    ext i
    simp only [Function.comp_apply, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [setBernoulli_eq_map, setBernoulli_eq_map,
    map_map (f := fun P : ι → Prop => {i | P i}) (measurable_id'.inter measurable_const)
      MeasurableEquiv.setOfPred.measurable, hcomp,
    ← map_map (g := fun P : ι → Prop => {i | P i}) MeasurableEquiv.setOfPred.measurable
      (measurable_pi_iff.2 fun i => (measurable_pi_apply i).and measurable_const),
    infinitePi_map_pi (μ := fun i : ι => Ber(i ∈ u, False, p)) hf]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ (hf i)]
  simp [Set.mem_inter_iff]

/-- The traces `s ∩ D` and `s ∩ D'` of a Bernoulli random set on two disjoint sets are
independent. -/
theorem indepFun_inter_setBernoulli {D D' : Set ι} (hD : Disjoint D D') (p : I) :
    IndepFun (· ∩ D) (· ∩ D') setBer(u, p) := by
  -- The trace on `E` of the set `{i | P i}` is a function of the restriction of `P` to `E`.
  have hφ : ∀ E : Set ι, Measurable fun x : E → Prop => {i | ∃ h : i ∈ E, x ⟨i, h⟩} := fun E =>
    measurable_set_iff.2 fun i => by
      by_cases hi : i ∈ E
      · simpa [hi] using measurable_pi_apply (⟨i, hi⟩ : E)
      · simp [hi]
  have hcomp : ∀ E : Set ι, ((· ∩ E) ∘ fun P : ι → Prop => {i | P i}) =
      (fun x : E → Prop => {i | ∃ h : i ∈ E, x ⟨i, h⟩}) ∘ fun P => E.domRestrict P := by
    intro E
    funext P
    ext i
    simp [and_comm]
  have hset : Measurable fun P : ι → Prop => {i | P i} := MeasurableEquiv.setOfPred.measurable
  rw [setBernoulli_eq_map, indepFun_map_iff_comp hset.aemeasurable
    (measurable_id'.inter measurable_const).aemeasurable
    (measurable_id'.inter measurable_const).aemeasurable, hcomp, hcomp]
  exact (TauCeti.Probability.indepFun_domRestrict_infinitePi _ hD).comp (hφ D) (hφ D')

/-- The traces `s ∩ D k` of a Bernoulli random set on pairwise disjoint sets are independent. -/
theorem iIndepFun_inter_setBernoulli {κ : Type*} {D : κ → Set ι}
    (hD : Pairwise (Function.onFun Disjoint D)) (p : I) :
    iIndepFun (fun k s ↦ s ∩ D k) setBer(u, p) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S A hA ↦ ?_
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    have hA' : ∀ i ∈ S, MeasurableSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    -- The events of the sets `D i`, `i ∈ S`, only read the trace on their union.
    have hread : ⋂ i ∈ S, (· ∩ D i) ⁻¹' A i =
        (· ∩ ⋃ i ∈ S, D i) ⁻¹' ⋂ i ∈ S, (· ∩ D i) ⁻¹' A i := by
      ext s
      simp only [Set.mem_iInter, Set.mem_preimage]
      refine forall₂_congr fun i hi ↦ ?_
      rw [Set.inter_assoc, Set.inter_eq_self_of_subset_right
        (Set.subset_iUnion₂ (s := fun i _ ↦ D i) i hi)]
    have hdisj : Disjoint (D k) (⋃ i ∈ S, D i) :=
      Set.disjoint_iUnion₂_right.2 fun i hi ↦ hD (ne_of_mem_of_not_mem hi hk).symm
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih hA', hread]
    exact (indepFun_inter_setBernoulli hdisj p).measure_inter_preimage_eq_mul _ _
      (hA k (Finset.mem_insert_self k S)) <| S.measurableSet_biInter fun i hi ↦
        (measurable_id'.inter measurable_const) (hA' i hi)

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

/-- For a finite set `S ⊆ u` and a subset `A` of `S`, the random set of `setBer(u, p)` meets `S`
in exactly `A` with probability `p ^ #A * (1 - p) ^ (#S - #A)`. -/
theorem setBernoulli_setOf_inter_eq (p : I) {S A : Finset ι} (hS : (S : Set ι) ⊆ u)
    (hAS : A ⊆ S) :
    setBer(u, p) {s | s ∩ S = A} =
      (toNNReal p : ℝ≥0∞) ^ #A * (toNNReal (σ p) : ℝ≥0∞) ^ (#S - #A) := by
  classical
  have hev : {s : Set ι | s ∩ S = A} =
      {s | (A : Set ι) ⊆ s ∧ Disjoint ((S \ A : Finset ι) : Set ι) s} := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.coe_sdiff, Set.disjoint_left, Set.ext_iff,
      Set.mem_inter_iff, Finset.mem_coe, Set.mem_sdiff, Set.subset_def]
    constructor
    · intro h
      exact ⟨fun i hi ↦ ((h i).2 hi).1, fun i ⟨hiS, hiA⟩ his ↦ hiA ((h i).1 ⟨his, hiS⟩)⟩
    · rintro ⟨hA, hB⟩ i
      exact ⟨fun ⟨his, hiS⟩ ↦ by_contra fun hiA ↦ hB ⟨hiS, hiA⟩ his,
        fun hi ↦ ⟨hA i hi, hAS hi⟩⟩
  rw [hev, setBernoulli_setOf_subset_and_disjoint p ((Finset.coe_subset.2 hAS).trans hS)
    ((Finset.coe_subset.2 Finset.sdiff_subset).trans hS) Finset.disjoint_sdiff,
    Finset.card_sdiff_of_subset hAS]

/-- For a finite set `S ⊆ u` and a subset `A` of `S`, the random set of `setBer(u, p)` meets `S`
in exactly `A` with probability `p ^ #A * (1 - p) ^ (#S - #A)`. -/
theorem setBernoulli_real_setOf_inter_eq (p : I) {S A : Finset ι} (hS : (S : Set ι) ⊆ u)
    (hAS : A ⊆ S) :
    setBer(u, p).real {s | s ∩ S = A} = (p : ℝ) ^ #A * (1 - p : ℝ) ^ (#S - #A) := by
  simp [measureReal_def, setBernoulli_setOf_inter_eq p hS hAS]

/-- For a finite eligible set `u`, the number of elements of a Bernoulli random set of
`setBer(u, p)` has the binomial law `Bin(#u, p)`. -/
theorem map_ncard_setBernoulli [Countable ι] (hu : u.Finite) (p : I) :
    setBer(u, p).map Set.ncard = Bin(u.ncard, p) :=
  Measure.ext_of_singleton fun k => by
    rw [map_ncard_setBernoulli_singleton hu, binomial_singleton]

/-- The number of elements in a finite set `F` of a Bernoulli random set of `setBer(u, p)` has the
binomial law `Bin(#(u ∩ F), p)`. -/
theorem setBernoulli_setOf_ncard_inter {F : Set ι} (hF : F.Finite) (p : I) (k : ℕ) :
    setBer(u, p) {s | (s ∩ F).ncard = k} = Bin((u ∩ F).ncard, p) {k} := by
  have : Finite F := hF
  -- Both sides only see the trace on `F`, which we read on the finite type `F`.
  let e := Function.Embedding.subtype (· ∈ F)
  have hncard : ∀ s : Set ι, (e ⁻¹' s).ncard = (s ∩ F).ncard := fun s ↦ by
    simp [e, Set.preimage, Set.ncard_subtype]
  have hpre : Measurable fun s : Set ι => e ⁻¹' s :=
    measurable_set_iff.2 fun i => measurable_set_mem (e i)
  have hset : {s : Set ι | (s ∩ F).ncard = k} = (fun s => e ⁻¹' s) ⁻¹' (Set.ncard ⁻¹' {k}) := by
    ext s
    simp [hncard]
  rw [hset, ← map_apply hpre (measurable_ncard (measurableSet_singleton k)),
    map_preimage_setBernoulli, ← map_apply measurable_ncard (measurableSet_singleton k),
    map_ncard_setBernoulli (Set.toFinite _), hncard]

/-! ### The monotone coupling -/

/-- Whether an index `i` lies in `u` with coordinate `x` below `p` depends measurably on `x`. -/
private theorem measurable_mem_and_lt (u : Set ι) (p : I) (i : ι) :
    Measurable fun x : I => i ∈ u ∧ x < p :=
  measurable_const.and (measurableSet_setOfPred.1 measurableSet_Iio)

/-- The family of indicators of `i ∈ u ∧ U i < p` depends measurably on the family of
coordinates `U`. -/
private theorem measurable_pi_mem_and_lt (u : Set ι) (p : I) :
    Measurable fun (U : ι → I) (i : ι) => i ∈ u ∧ U i < p :=
  .of_eval fun i => (measurable_mem_and_lt u p i).comp (measurable_pi_apply i)

/-- The set of indices `i ∈ u` whose coordinate lies below `p` depends measurably on the family of
coordinates. -/
private theorem measurable_setOf_mem_and_lt (u : Set ι) (p : I) :
    Measurable fun U : ι → I => {i | i ∈ u ∧ U i < p} :=
  MeasurableEquiv.setOfPred.measurable.comp (measurable_pi_mem_and_lt u p)

variable (u) in
/-- **The monotone coupling.** If `U` is a family of independent uniform random variables on
`[0, 1]`, then the random set `{i | i ∈ u ∧ U i < p}` has law `setBer(u, p)`. As these sets grow
with `p`, this realises all the measures `setBer(u, p)` on one probability space, monotonically
in `p`. -/
theorem map_infinitePi_volume_eq_setBernoulli (p : I) :
    (infinitePi fun _ : ι => (volume : Measure I)).map (fun U => {i | i ∈ u ∧ U i < p}) =
      setBer(u, p) := by
  have hcomp : (fun U : ι → I => {i | i ∈ u ∧ U i < p}) =
      (fun P : ι → Prop => {i | P i}) ∘ fun U i => i ∈ u ∧ U i < p := rfl
  rw [hcomp, ← map_map (g := fun P : ι → Prop => {i | P i}) MeasurableEquiv.setOfPred.measurable
    (measurable_pi_mem_and_lt u p),
    infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I)) (measurable_mem_and_lt u p),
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

/-- **Kolmogorov's zero–one law for Bernoulli random sets.** A measurable event `S` that is
insensitive to finitely many elements, so that `t ∈ S` whenever `s ∈ S` and `s` and `t` differ
only at finitely many elements, has probability `0` or `1` under `setBer(u, p)`. -/
theorem setBernoulli_eq_zero_or_one {S : Set (Set ι)} (hS : MeasurableSet S)
    (hfin : ∀ s t, (symmDiff s t).Finite → s ∈ S → t ∈ S) (p : I) :
    setBer(u, p) S = 0 ∨ setBer(u, p) S = 1 := by
  rw [setBernoulli_apply']
  refine TauCeti.Probability.infinitePi_eq_zero_or_one_of_measurableSet_tailEvents <|
    TauCeti.Probability.measurableSet_tailEvents_iff_dependsOn.2
      ⟨MeasurableEquiv.setOfPred.measurable hS, fun Λ P Q hPQ => ?_⟩
  -- The sets `{i | P i}` and `{i | Q i}` differ only inside the finite set `Λ`.
  have h : (symmDiff {i | P i} {i | Q i}).Finite := Λ.finite_toSet.subset fun i hi => by
    by_contra hiΛ
    simp [Set.mem_symmDiff, hPQ i hiΛ] at hi
  exact propext ⟨hfin _ _ h, hfin _ _ (symmDiff_comm (α := Set ι) _ _ ▸ h)⟩

end ProbabilityTheory
