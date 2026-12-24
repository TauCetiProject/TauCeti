/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Bernoulli.Uniform
public import TauCeti.Probability.StochasticOrder.UpperSets
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Process.Tail.InfinitePi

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

The membership events of distinct elements are independent, so Kolmogorov's zero–one law applies:
a measurable event that does not change when the random set is modified at finitely many elements
has probability `0` or `1`.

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

/-! ### Restrictions to disjoint sets and the number of elements -/

/-- The parts of the random set of `setBer(u, p)` in two disjoint sets `D` and `F` are
independent. -/
theorem indepFun_inter_setBernoulli (p : I) {D F : Set ι} (hDF : Disjoint D F) :
    IndepFun (· ∩ D) (· ∩ F) setBer(u, p) := by
  -- On the product of Bernoulli laws, `{i | x i} ∩ D` is read off the restriction of `x` to `D`.
  have hψ (D : Set ι) : Measurable fun y : D → Prop ↦ {i | ∃ h : i ∈ D, y ⟨i, h⟩} := by
    refine Measurable.of_mem fun a ↦ ?_
    by_cases ha : a ∈ D
    · simpa [ha] using measurable_pi_apply (⟨a, ha⟩ : D)
    · simp [ha]
  have hcomp (D : Set ι) : (fun y : D → Prop ↦ {i | ∃ h : i ∈ D, y ⟨i, h⟩}) ∘ D.domRestrict =
      fun x : ι → Prop ↦ {i | x i} ∩ D := by
    funext x
    ext i
    simp [and_comm]
  have h := (TauCeti.Probability.indepFun_domRestrict_infinitePi
    (fun i : ι ↦ Ber(i ∈ u, False, p)) hDF).comp (hψ D) (hψ F)
  rw [hcomp, hcomp] at h
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro A B hA hB
  have hmeas (D : Set ι) {A : Set (Set ι)} (hA : MeasurableSet A) :
      MeasurableSet ((· ∩ D) ⁻¹' A) :=
    (measurable_id.inter measurable_const) hA
  rw [setBernoulli_eq_map, map_apply measurable_setOfPred ((hmeas D hA).inter (hmeas F hB)),
    map_apply measurable_setOfPred (hmeas D hA), map_apply measurable_setOfPred (hmeas F hB)]
  exact h A B hA hB

section Countable

variable [Countable ι]

/-- An event that depends only on the part of a set in a finite set `F` is measurable. -/
theorem _root_.Set.Finite.measurableSet_setOf_inter {F : Set ι} (hF : F.Finite)
    {P : Set ι → Prop} (hP : ∀ s, P (s ∩ F) ↔ P s) : MeasurableSet {s : Set ι | P s} := by
  have heq : {s : Set ι | P s} = (· ∩ F) ⁻¹' {t | t ⊆ F ∧ P t} := by
    ext s
    simp [hP]
  rw [heq]
  exact (measurable_id.inter measurable_const)
    (hF.finite_subsets.subset (t := {t | t ⊆ F ∧ P t}) fun _ ht ↦ ht.1).measurableSet

/-- The number of elements of the random set of `setBer(u, p)`, for a finite set `u`, has the
binomial law `Bin(u.ncard, p)`. -/
theorem map_ncard_setBernoulli {u : Set ι} (hu : u.Finite) (p : I) :
    setBer(u, p).map Set.ncard = Bin(u.ncard, p) :=
  Measure.ext_of_singleton fun k ↦ by
    rw [map_ncard_setBernoulli_singleton hu, binomial_singleton]

/-- The number of elements of the random set of `setBer(u, p)` in a finite set `F` has the binomial
law `Bin((u ∩ F).ncard, p)`. -/
theorem map_ncard_inter_setBernoulli {F : Set ι} (hF : F.Finite) (p : I) :
    setBer(u, p).map (fun s ↦ (s ∩ F).ncard) = Bin((u ∩ F).ncard, p) := by
  have : Finite F := hF
  have hval (s : Set ι) : (Subtype.val ⁻¹' s : Set F).ncard = (s ∩ F).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe,
      Set.inter_comm]
  have hpre : Measurable fun s : Set ι ↦ (Subtype.val ⁻¹' s : Set F) :=
    measurable_set_iff.2 fun i ↦ measurable_set_mem (i : ι)
  have hcomp : (fun s : Set ι ↦ (s ∩ F).ncard) =
      Set.ncard ∘ fun s : Set ι ↦ (Subtype.val ⁻¹' s : Set F) := by
    funext s
    simp [hval]
  have hlaw := map_preimage_setBernoulli (u := u) (Function.Embedding.subtype (· ∈ F)) p
  rw [Function.Embedding.coe_subtype] at hlaw
  rw [hcomp, ← map_map (measurable_of_countable _) hpre, hlaw,
    map_ncard_setBernoulli (Set.toFinite _)]
  simp [hval]

end Countable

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
