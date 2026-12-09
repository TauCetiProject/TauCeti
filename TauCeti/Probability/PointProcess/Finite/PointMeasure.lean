/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
public import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw

/-!
# Finite configurations as point measures

A finite configuration `x : Finset S` is the point measure `∑_{ξ ∈ x} δ_ξ`,
`TauCeti.PointMeasure.ofFinset x`. Conversely, the finite configuration of the atoms of a measure
`μ` in a set `Δ` is `MeasureTheory.Measure.localConfig μ Δ`, the points of `Δ` of positive mass
with their masses forgotten, and `∅` when there are infinitely many; in the whole space it is the
finite set of atoms `TauCeti.PointMeasure.toFinset ξ` of a point measure. These are the
conversions between the finite configurations of the finite-volume Gibbs theory and the point
measures of the general theory of point processes; `localConfig` is stated for measures, not
point measures, so that it applies to differences and translates of point measures as well.

The atoms of `ofFinset x` in `Δ` are the points of `x` in `Δ`, and `ofFinset` is measurable for
the σ-algebra `TauCeti.configMeasurableSpace` of finite configurations: the count of `ofFinset x`
in a set `A` is the number of points of `x` in `A`, which on tuples depends only on which entries
coincide and which lie in `A`. Conversely, on a standard Borel space, a simple point measure of
finite total mass is the point measure of its atoms, by the atomic decomposition of
integer-valued measures. Both hypotheses are needed: `n • δ_a` has the single atom `a`
(`TauCeti.PointMeasure.toFinset_nsmul_dirac`), and a point measure with infinitely many atoms has
`toFinset = ∅` (`TauCeti.PointMeasure.toFinset_of_infinite`). A measure with null singletons,
such as Lebesgue measure, has empty local configurations whatever its mass.

On a σ-compact standard Borel space, a point measure has finitely many atoms in a measurable set
exactly when it has finite mass there, and the local configuration in a measurable window is a
measurable function of the point measure: where the mass is finite, the atoms are the entries
of the measurable enumeration of occurrences
(`Measurable.exists_finite_occurrence_enumeration`) of the restriction to the window.

## Main definitions

* `MeasureTheory.Measure.localConfig`: the finite configuration of the atoms of a measure in a
  set.
* `TauCeti.PointMeasure.ofFinset`: the point measure of a finite configuration.
* `TauCeti.PointMeasure.toFinset`: the finite set of atoms of a point measure.

## Main statements

* `MeasureTheory.Measure.IsIntegerValued.finite_inter_positiveSingletons`: an integer-valued
  measure has finitely many atoms in a set of finite mass.
* `TauCeti.measurable_card_filter_mem`: the number of points of a configuration in a measurable
  set is measurable.
* `TauCeti.PointMeasure.ofFinset_apply`: `(ofFinset x) A` is the number of points of `x` in `A`.
* `TauCeti.PointMeasure.isSimple_ofFinset`: the point measure of a configuration is simple.
* `TauCeti.PointMeasure.localConfig_ofFinset`, `TauCeti.PointMeasure.toFinset_ofFinset`: the
  atoms of `ofFinset x` in `Δ` are the points of `x` in `Δ`.
* `TauCeti.PointMeasure.measurable_ofFinset`: `ofFinset` is measurable for the σ-algebra of
  finite configurations.
* `TauCeti.PointMeasure.ofFinset_toFinset`: a simple point measure of finite total mass on a
  standard Borel space is the point measure of its atoms.
* `TauCeti.PointMeasure.finite_inter_positiveSingletons_iff`: finitely many atoms in a measurable
  set iff finite mass there.
* `TauCeti.PointMeasure.measurable_localConfig`: the local configuration in a measurable window
  is a measurable function of the point measure.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 6 (simple point processes and the atoms of point measures).
* David Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic Geometry*,
  Lecture Notes in Mathematics 2237, Springer, 2019, Section 5.2 (finite configurations of a
  configuration in a bounded set).
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal TauCeti.FiniteConfiguration

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {Δ : Set S} {a : S}

open Classical in
/-- The finite configuration of the atoms of a measure `μ` in a set `Δ`: the points of `Δ` of
positive mass, with their masses forgotten. It is `∅` when there are infinitely many. -/
def localConfig (μ : Measure S) (Δ : Set S) : Finset S :=
  if h : (Δ ∩ μ.positiveSingletons).Finite then h.toFinset else ∅

/-- With finitely many atoms in `Δ`, `localConfig μ Δ` consists of the points of `Δ` of positive
mass. -/
theorem mem_localConfig (h : (Δ ∩ μ.positiveSingletons).Finite) :
    a ∈ μ.localConfig Δ ↔ a ∈ Δ ∧ μ {a} ≠ 0 := by
  simp [localConfig, h]

/-- With finitely many atoms in `Δ`, `localConfig μ Δ` is the set of atoms in `Δ`. -/
theorem coe_localConfig (h : (Δ ∩ μ.positiveSingletons).Finite) :
    (μ.localConfig Δ : Set S) = Δ ∩ μ.positiveSingletons := by
  ext a
  simp [mem_localConfig h]

/-- With infinitely many atoms in `Δ`, `localConfig μ Δ` is empty. -/
theorem localConfig_of_infinite (h : (Δ ∩ μ.positiveSingletons).Infinite) :
    μ.localConfig Δ = ∅ := by
  simp only [Set.Infinite] at h
  simp [localConfig, h]

/-- An integer-valued measure has finitely many atoms in a set of finite mass: each atom carries
mass at least one. -/
theorem IsIntegerValued.finite_inter_positiveSingletons [MeasurableSingletonClass S]
    (hμ : μ.IsIntegerValued) (hΔ : μ Δ ≠ ∞) : (Δ ∩ μ.positiveSingletons).Finite := by
  by_contra h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hΔ
  obtain ⟨t, ht, rfl⟩ := Set.Infinite.exists_subset_card_eq h n
  have hle : (t.card : ℝ≥0∞) ≤ μ Δ := calc
    (t.card : ℝ≥0∞) = ∑ _ ∈ t, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ a ∈ t, μ {a} :=
      Finset.sum_le_sum fun a ha ↦ hμ.one_le_apply ((mem_positiveSingletons_iff _ _).1 (ht ha).2)
    _ = μ t := sum_measure_singleton
    _ ≤ μ Δ := measure_mono fun a ha ↦ (ht ha).1
  exact (hn.trans_le hle).false

/-- For an integer-valued measure and a set of finite mass, `localConfig μ Δ` consists of the
points of `Δ` of positive mass. -/
theorem IsIntegerValued.mem_localConfig [MeasurableSingletonClass S] (hμ : μ.IsIntegerValued)
    (hΔ : μ Δ ≠ ∞) : a ∈ μ.localConfig Δ ↔ a ∈ Δ ∧ μ {a} ≠ 0 :=
  Measure.mem_localConfig (hμ.finite_inter_positiveSingletons hΔ)

/-- A measure whose singletons are null, such as Lebesgue measure, has empty local configuration
in every set, whatever its mass there. -/
@[simp]
theorem localConfig_of_nullSingletonClass [NullSingletonClass μ] (Δ : Set S) :
    μ.localConfig Δ = ∅ := by
  have h : Δ ∩ μ.positiveSingletons = ∅ := by
    ext a
    simp only [mem_inter_iff, mem_positiveSingletons_iff, mem_empty_iff_false, iff_false,
      not_and, not_not]
    exact fun _ ↦ measure_singleton a
  simp [localConfig, h]

/-- Rescaling a measure by a nonzero factor does not change its local configurations: they
forget the masses of the atoms. -/
@[simp]
theorem localConfig_smul {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure S) (Δ : Set S) :
    (c • μ).localConfig Δ = μ.localConfig Δ := by
  have h : (c • μ).positiveSingletons = μ.positiveSingletons := by
    ext a
    simp [hc]
  rw [localConfig, localConfig, h]

/-- The local configuration of a Dirac mass is its point, if it lies in the window. -/
theorem localConfig_dirac [MeasurableSingletonClass S] (a : S) (Δ : Set S) [Decidable (a ∈ Δ)] :
    (dirac a).localConfig Δ = if a ∈ Δ then {a} else ∅ := by
  have hd (b : S) : dirac a {b} ≠ 0 ↔ b = a := by
    rw [dirac_apply' _ (measurableSet_singleton b)]
    by_cases hba : b = a
    · simp [hba]
    · simp [hba, Ne.symm hba]
  have hfin : (Δ ∩ (dirac a).positiveSingletons).Finite :=
    (Set.finite_singleton a).subset fun b hb ↦
      (hd b).1 ((mem_positiveSingletons_iff _ _).1 hb.2)
  ext b
  rw [mem_localConfig hfin, hd]
  split_ifs with ha
  · simp only [Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl
    exact ha
  · simp only [Finset.notMem_empty, iff_false, not_and]
    rintro hb rfl
    exact ha hb

end MeasureTheory.Measure

namespace TauCeti

section Configuration

variable {S : Type*} [MeasurableSpace S]

/-- For a measurable diagonal, the number of points of a configuration in a measurable set is
measurable for the σ-algebra of finite configurations: on tuples it depends only on which
entries coincide and which lie in the set. -/
theorem measurable_card_filter_mem [MeasurableEq S] {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : Measurable fun x : Finset S ↦ (x.filter (· ∈ A)).card := by
  classical
  refine (measurable_iff_measurable_comp_toConfig _).2 fun n ↦ ?_
  let P : (Fin n → S) → Fin n → Fin n → Bool := fun x i j ↦ decide (x i = x j)
  let Q : (Fin n → S) → Fin n → Bool := fun x i ↦ decide (x i ∈ A)
  have hP : Measurable P := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    measurable_to_bool <| by
      simpa [P, Set.preimage] using measurableSet_eq_fun (measurable_pi_apply i)
        (measurable_pi_apply j)
  have hQ : Measurable Q := Measurable.of_eval fun i ↦
    measurable_to_bool <| by simpa [Q, Set.preimage] using hA.preimage (measurable_pi_apply i)
  have hcard (x : Fin n → S) : ((toConfig x).filter (· ∈ A)).card =
      ((Finset.univ.filter fun i ↦ Q x i).image (P x)).card := by
    have hinj : Set.InjOn (fun s j ↦ decide (s = x j)) (toConfig x : Set S) := by
      intro a ha b hb h
      obtain ⟨i, rfl⟩ := mem_toConfig x a |>.1 ha
      obtain ⟨i', rfl⟩ := mem_toConfig x b |>.1 hb
      simpa using congr_fun h i'
    have hfilter : (toConfig x).filter (· ∈ A) = (Finset.univ.filter fun i ↦ Q x i).image x := by
      ext a
      simp only [Finset.mem_filter, mem_toConfig, Finset.mem_image, Finset.mem_univ, true_and,
        Q, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    rw [← Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))),
      hfilter, Finset.image_image]
    simp only [P, Function.comp_def]
  simp_rw [hcard]
  exact measurable_of_countable
    (fun pq : (Fin n → Fin n → Bool) × (Fin n → Bool) ↦
      ((Finset.univ.filter fun i ↦ pq.2 i).image pq.1).card) |>.comp (hP.prodMk hQ)

end Configuration

namespace PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-! ### The point measure of a finite configuration -/

/-- The point measure `∑_{ξ ∈ x} δ_ξ` of a finite configuration `x`. -/
def ofFinset (x : Finset S) : PointMeasure S :=
  ∑ ξ ∈ x, PointMeasure.dirac ξ

/-- The underlying measure of `ofFinset x` is the sum of the Dirac measures at the points
of `x`. -/
@[simp]
theorem toMeasure_ofFinset (x : Finset S) :
    (ofFinset x : Measure S) = ∑ ξ ∈ x, Measure.dirac ξ := by
  simp [ofFinset]

@[simp]
theorem ofFinset_empty : ofFinset (∅ : Finset S) = 0 := by
  simp [ofFinset]

@[simp]
theorem ofFinset_singleton (a : S) : ofFinset {a} = PointMeasure.dirac a := by
  simp [ofFinset]

/-- Adding a new point to a configuration superposes its Dirac measure. -/
theorem ofFinset_insert [DecidableEq S] {a : S} {x : Finset S} (ha : a ∉ x) :
    ofFinset (insert a x) = PointMeasure.dirac a + ofFinset x := by
  simp [ofFinset, Finset.sum_insert ha]

/-- The point measure of a disjoint union is the superposition. -/
theorem ofFinset_union [DecidableEq S] {x y : Finset S} (h : Disjoint x y) :
    ofFinset (x ∪ y) = ofFinset x + ofFinset y := by
  simp [ofFinset, Finset.sum_union h]

/-- The mass of `ofFinset x` in a measurable set is the number of points of `x` in it. -/
theorem ofFinset_apply (x : Finset S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : (ofFinset x : Measure S) A = (x.filter (· ∈ A)).card := by
  rw [toMeasure_ofFinset, _root_.sum_apply]
  simp [Measure.dirac_apply' _ hA, indicator_apply, Finset.sum_boole]

/-- The count of `ofFinset x` in a measurable set is the number of points of `x` in it. -/
theorem count_ofFinset (x : Finset S) {A : Set S} (hA : MeasurableSet A)
    [DecidablePred (· ∈ A)] : (ofFinset x).count A = (x.filter (· ∈ A)).card := by
  rw [count_eq_iff, ofFinset_apply x hA, ENat.toENNReal_coe]

/-- The total count of `ofFinset x` is the number of points of `x`. -/
@[simp]
theorem count_univ_ofFinset (x : Finset S) : (ofFinset x).count univ = x.card := by
  classical
  simp [count_ofFinset x MeasurableSet.univ]

/-- The mass of `ofFinset x` at a point is `1` on `x` and `0` off it. -/
theorem ofFinset_apply_singleton [MeasurableSingletonClass S] (x : Finset S) (a : S)
    [Decidable (a ∈ x)] :
    (ofFinset x : Measure S) {a} = if a ∈ x then 1 else 0 := by
  classical
  rw [ofFinset_apply x (measurableSet_singleton a)]
  split_ifs with ha
  · rw [Finset.card_eq_one.2 ⟨a, by ext b; simp only [Finset.mem_filter, mem_singleton_iff,
      Finset.mem_singleton, and_iff_right_iff_imp]; rintro rfl; exact ha⟩, Nat.cast_one]
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb hba ↦
      ha (by simp_all)), Nat.cast_zero]

/-- The point measure of a finite configuration is simple. -/
theorem isSimple_ofFinset [MeasurableSingletonClass S] (x : Finset S) :
    (ofFinset x).IsSimple := isSimple_def.2 fun a ↦ by
  classical
  rw [ofFinset_apply_singleton]
  split_ifs <;> simp

/-! ### The finite set of atoms of a point measure -/

/-- The finite set of atoms of a point measure, the points of positive mass; it is `∅` when
there are infinitely many atoms. It is the local configuration of `ξ` in the whole space. -/
def toFinset (ξ : PointMeasure S) : Finset S :=
  (ξ : Measure S).localConfig univ

/-- `toFinset ξ` is the local configuration of `ξ` in the whole space. -/
theorem toFinset_def (ξ : PointMeasure S) : ξ.toFinset = (ξ : Measure S).localConfig univ :=
  (rfl)

/-- With finitely many atoms, `toFinset ξ` consists of the points of positive mass. -/
theorem mem_toFinset {ξ : PointMeasure S} (h : (ξ : Measure S).positiveSingletons.Finite)
    {a : S} : a ∈ ξ.toFinset ↔ (ξ : Measure S) {a} ≠ 0 := by
  rw [toFinset_def, Measure.mem_localConfig (by rwa [univ_inter])]
  simp

/-- With finitely many atoms, `toFinset ξ` is the set of atoms. -/
theorem coe_toFinset {ξ : PointMeasure S} (h : (ξ : Measure S).positiveSingletons.Finite) :
    (ξ.toFinset : Set S) = (ξ : Measure S).positiveSingletons := by
  ext a
  simp [mem_toFinset h]

/-- With infinitely many atoms, `toFinset ξ` is empty. -/
theorem toFinset_of_infinite {ξ : PointMeasure S}
    (h : (ξ : Measure S).positiveSingletons.Infinite) : ξ.toFinset = ∅ :=
  Measure.localConfig_of_infinite (by rwa [univ_inter])

/-- In a window with compact closure, such as a bounded window of a proper space, the local
configuration of a point measure consists of the points of the window of positive mass. -/
theorem mem_localConfig [MeasurableSingletonClass S] (ξ : PointMeasure S) {Δ : Set S}
    (hΔ : IsCompact (closure Δ)) {a : S} :
    a ∈ (ξ : Measure S).localConfig Δ ↔ a ∈ Δ ∧ (ξ : Measure S) {a} ≠ 0 :=
  ξ.isIntegerValued.mem_localConfig
    ((measure_mono subset_closure).trans_lt (hΔ.measure_lt_top)).ne

/-- The local configuration of the point measure of a finite configuration in a window is the
set of its points in the window. -/
theorem localConfig_ofFinset [MeasurableSingletonClass S] (x : Finset S) (Δ : Set S)
    [DecidablePred (· ∈ Δ)] : (ofFinset x : Measure S).localConfig Δ = x.filter (· ∈ Δ) := by
  classical
  have hfin : (ofFinset x : Measure S) Δ ≠ ∞ :=
    ne_top_of_le_ne_top (by simp)
      (measure_mono (subset_univ Δ))
  ext a
  rw [(ofFinset x).isIntegerValued.mem_localConfig hfin, ofFinset_apply_singleton,
    Finset.mem_filter]
  split_ifs with ha <;> simp [ha, and_comm]

/-- The atoms of the point measure of a finite configuration are its points. -/
@[simp]
theorem toFinset_ofFinset [MeasurableSingletonClass S] (x : Finset S) :
    (ofFinset x).toFinset = x := by
  classical
  rw [toFinset_def, localConfig_ofFinset]
  simp

/-- On a standard Borel space, a simple point measure of finite total mass is the point measure
of its atoms. -/
theorem ofFinset_toFinset [StandardBorelSpace S] {ξ : PointMeasure S}
    (hξ : (ξ : Measure S) univ ≠ ∞) (hs : ξ.IsSimple) : ofFinset ξ.toFinset = ξ := by
  classical
  have : IsFiniteMeasure (ξ : Measure S) := ⟨hξ.lt_top⟩
  have hfin : (ξ : Measure S).positiveSingletons.Finite := by
    simpa using ξ.isIntegerValued.finite_inter_positiveSingletons hξ
  refine ext ?_
  conv_rhs => rw [ξ.isIntegerValued.eq_sum_smul_dirac]
  ext A hA
  have hone (a : (ξ : Measure S).positiveSingletons) : (ξ : Measure S) {(a : S)} = 1 :=
    le_antisymm (isSimple_def.1 hs a)
      (ξ.isIntegerValued.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).1 a.property))
  rw [Measure.sum_apply _ hA, toMeasure_ofFinset, _root_.sum_apply]
  simp only [hone, one_smul]
  rw [← coe_toFinset hfin]
  exact (Finset.tsum_subtype' ξ.toFinset fun a ↦ Measure.dirac a A).symm

/-! ### Measurability -/

/-- For a measurable diagonal, `ofFinset` is measurable for the σ-algebra of finite
configurations: its counts on measurable sets are numbers of points in those sets. -/
@[fun_prop]
theorem measurable_ofFinset [MeasurableEq S] :
    Measurable (ofFinset (S := S)) := by
  classical
  refine measurable_iff_count.2 fun A hA ↦ ?_
  simp_rw [count_ofFinset _ hA]
  refine Measurable.comp (Measurable.of_discrete (f := ((↑) : ℕ → ℕ∞))) ?_
  exact measurable_card_filter_mem hA

/-- On a σ-compact standard Borel space, a point measure has finitely many atoms in a measurable
set exactly when it has finite mass there: its mass is carried by its atoms, each of finite mass
and of mass at least one. -/
theorem finite_inter_positiveSingletons_iff [StandardBorelSpace S] [SigmaCompactSpace S]
    (ξ : PointMeasure S) {Δ : Set S} (hΔ : MeasurableSet Δ) :
    (Δ ∩ (ξ : Measure S).positiveSingletons).Finite ↔ (ξ : Measure S) Δ ≠ ∞ := by
  refine ⟨fun h ↦ ?_, ξ.isIntegerValued.finite_inter_positiveSingletons⟩
  have hdiff : (ξ : Measure S) (Δ ∩ (ξ : Measure S).positiveSingletonsᶜ) = 0 := by
    rw [← Measure.diffusePart_apply _ _ hΔ, ξ.isIntegerValued.diffusePart_eq_zero]
    simp
  have hF : (ξ : Measure S) (Δ ∩ (ξ : Measure S).positiveSingletons) ≠ ∞ := by
    rw [← h.coe_toFinset, ← sum_measure_singleton]
    exact ENNReal.sum_ne_top.2 fun a _ ↦ (isCompact_singleton.measure_lt_top).ne
  rw [← measure_inter_add_sdiff₀ Δ
    (Measure.measurableSet_positiveSingletons (ξ : Measure S)).nullMeasurableSet, sdiff_eq, hdiff,
    add_zero]
  exact hF

/-- If the restriction of `ξ` to `Δ` is the Dirac sum of an optional sequence whose first `N`
entries are present and whose later entries are absent, the local configuration of `ξ` in `Δ` is
the configuration of the first `N` entries. -/
private theorem localConfig_eq_toConfig [MeasurableSingletonClass S] (ξ : PointMeasure S)
    {Δ : Set S} {N : ℕ} (hN : (ξ : Measure S) Δ = N) {e : ℕ → Option S}
    (hlt : ∀ n, e n ≠ none ↔ n < N)
    (hsum : (ξ : Measure S).restrict Δ = Measure.sum fun n ↦ (e n).elim 0 Measure.dirac)
    (x₀ : S) : (ξ : Measure S).localConfig Δ = toConfig fun i : Fin N ↦ (e i).getD x₀ := by
  ext a
  rw [ξ.isIntegerValued.mem_localConfig (by simp [hN]), mem_toConfig]
  have hsing : a ∈ Δ ∧ (ξ : Measure S) {a} ≠ 0 ↔ (ξ : Measure S).restrict Δ {a} ≠ 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton a)]
    by_cases ha : a ∈ Δ
    · simp [ha]
    · simp [ha, Set.singleton_inter_eq_empty.2 ha]
  rw [hsing, hsum, Measure.sum_apply _ (measurableSet_singleton a), ne_eq, tsum_eq_zero_iff,
    not_forall]
  constructor
  · rintro ⟨n, hn⟩
    cases hen : e n with
    | none => simp [hen] at hn
    | some y =>
      refine ⟨⟨n, (hlt n).1 (by simp [hen])⟩, ?_⟩
      simp only [hen, Option.elim_some] at hn
      simp only [hen, Option.getD_some]
      by_contra hya
      exact hn (by simp [Measure.dirac_apply' y (measurableSet_singleton a), hya])
  · rintro ⟨i, hi⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((hlt i).2 i.isLt)
    refine ⟨i, ?_⟩
    simp only [hy, Option.getD_some] at hi
    simp [hy, hi]

/-- On a σ-compact standard Borel space, the local configuration `γ ↦ localConfig γ Δ` in a
measurable window is a measurable map from point measures into finite configurations. Where `γ`
has finite mass in `Δ`, its atoms there are the entries of a measurable enumeration of its
occurrences in `Δ`; where the mass is infinite, there are infinitely many atoms and the local
configuration is empty. -/
theorem measurable_localConfig [StandardBorelSpace S] [SigmaCompactSpace S] {Δ : Set S}
    (hΔ : MeasurableSet Δ) : Measurable fun γ : PointMeasure S ↦ (γ : Measure S).localConfig Δ := by
  classical
  obtain hS | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S
  · exact measurable_of_subsingleton_codomain _
  have hmass : Measurable fun γ : PointMeasure S ↦ (γ : Measure S) Δ :=
    (Measure.measurable_coe hΔ).comp measurable_toMeasure
  -- The occurrences of `γ` in `Δ`, replaced by `0` where they are infinitely many.
  let ν : PointMeasure S → Measure S := fun γ ↦
    if (γ : Measure S) Δ = ∞ then 0 else (γ : Measure S).restrict Δ
  have hν : Measurable ν := by
    refine Measurable.ite (hmass (measurableSet_singleton ∞)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter hΔ)).comp measurable_toMeasure
  have hfin (γ : PointMeasure S) : IsFiniteMeasure (ν γ) := by
    by_cases h : (γ : Measure S) Δ = ∞
    · simp only [ν, h, ↓reduceIte]
      infer_instance
    · simp only [ν, h, ↓reduceIte]
      exact isFiniteMeasure_restrict.2 h
  have hint (γ : PointMeasure S) : (ν γ).IsIntegerValued := by
    by_cases h : (γ : Measure S) Δ = ∞
    · simpa only [ν, h, ↓reduceIte] using Measure.isIntegerValued_zero
    · simpa only [ν, h, ↓reduceIte] using γ.isIntegerValued.restrict
  obtain ⟨e, he, hnone, hsum⟩ := Measurable.exists_finite_occurrence_enumeration hν hfin hint
  -- Where `γ` has `N` points in `Δ`, its local configuration is that of the first `N` entries.
  have hkey (γ : PointMeasure S) (N : ℕ) (hN : (γ : Measure S) Δ = N) :
      (γ : Measure S).localConfig Δ = toConfig fun i : Fin N ↦ (e γ i).getD x₀ := by
    have hνγ : ν γ = (γ : Measure S).restrict Δ := by simp [ν, hN]
    refine γ.localConfig_eq_toConfig hN (fun n ↦ ?_) (hνγ.symm.trans (hsum γ)) x₀
    rw [ne_eq, hnone, hνγ, Measure.restrict_apply_univ, hN, not_le, Nat.cast_lt]
  intro s hs
  have hpre : (fun γ : PointMeasure S ↦ (γ : Measure S).localConfig Δ) ⁻¹' s =
      ({γ : PointMeasure S | (γ : Measure S) Δ = ∞} ∩ {_γ | ∅ ∈ s}) ∪
        ⋃ N : ℕ, {γ : PointMeasure S | (γ : Measure S) Δ = N} ∩
          (fun γ ↦ toConfig fun i : Fin N ↦ (e γ i).getD x₀) ⁻¹' s := by
    ext γ
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    by_cases h : (γ : Measure S) Δ = ∞
    · have hinf : (Δ ∩ (γ : Measure S).positiveSingletons).Infinite :=
        fun hf ↦ (γ.finite_inter_positiveSingletons_iff hΔ).1 hf h
      rw [Measure.localConfig_of_infinite hinf]
      refine ⟨fun h' ↦ Or.inl ⟨h, h'⟩, ?_⟩
      rintro (⟨_, h'⟩ | ⟨N, hN, _⟩)
      · exact h'
      · exact absurd (hN.symm.trans h) (ENNReal.natCast_ne_top N)
    · obtain ⟨N, hN⟩ := γ.isIntegerValued.exists_eq_natCast hΔ (lt_top_iff_ne_top.2 h)
      rw [hkey γ N hN]
      refine ⟨fun h' ↦ Or.inr ⟨N, hN, h'⟩, ?_⟩
      rintro (⟨h'', _⟩ | ⟨M, hM, h'⟩)
      · exact absurd h'' h
      · obtain rfl : M = N := by exact_mod_cast hM.symm.trans hN
        exact h'
  rw [hpre]
  refine ((hmass (measurableSet_singleton ∞)).inter ?_).union
    (MeasurableSet.iUnion fun N ↦ (hmass (measurableSet_singleton (N : ℝ≥0∞))).inter ?_)
  · by_cases h0 : (∅ : Finset S) ∈ s <;> simp [h0]
  · have hget : Measurable fun x : Option S ↦ x.getD x₀ := by
      convert Option.measurable_elim x₀ measurable_id using 1
      ext x
      cases x <;> rfl
    exact (measurable_toConfig N).comp
      (Measurable.of_eval fun i ↦ hget.comp ((measurable_pi_apply (i : ℕ)).comp he)) hs

/-! ### Negative controls -/

/-- A point of multiplicity `n ≠ 0` is a single atom. For `n ≥ 2` the point measure of the atoms
of `n • δ_a` is `δ_a`, so the simplicity hypothesis of `TauCeti.PointMeasure.ofFinset_toFinset`
cannot be dropped. -/
theorem toFinset_nsmul_dirac [MeasurableSingletonClass S] {n : ℕ} (hn : n ≠ 0) (a : S) :
    (n • PointMeasure.dirac a).toFinset = {a} := by
  rw [toFinset_def, toMeasure_nsmul, toMeasure_dirac, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Measure.localConfig_smul (by exact_mod_cast hn), Measure.localConfig_dirac]
  simp

end PointMeasure

end TauCeti
