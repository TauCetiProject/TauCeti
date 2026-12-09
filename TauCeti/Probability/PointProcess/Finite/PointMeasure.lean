/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
public import TauCeti.MeasureTheory.Measure.PointMeasure.Basic
public import TauCeti.Probability.PointProcess.Finite.PoissonConfigLaw

/-!
# Finite configurations as point measures

A finite configuration `x : Finset S` is the point measure `∑_{ξ ∈ x} δ_ξ`,
`TauCeti.PointMeasure.ofFinset x`. Conversely, the finite set of atoms of a point measure is
`TauCeti.PointMeasure.toFinset ξ`, the local configuration
`MeasureTheory.Measure.localConfig ξ univ`, which is `∅` when there are infinitely many atoms.
These are the conversions between the finite configurations of the finite-volume Gibbs theory and
the point measures of the general theory of point processes.

For measurable singletons, the atoms of `ofFinset x` in a window `Δ` are the points of `x` in
`Δ`. For a measurable diagonal, `ofFinset` is measurable for the σ-algebra
`TauCeti.configMeasurableSpace` of finite configurations: the count of `ofFinset x` in a
measurable set `A` is the number of points of `x` in `A`
(`TauCeti.measurable_card_filter_mem`). Conversely, on a standard Borel space, a simple point
measure of finite total mass is the point measure of its atoms, by the atomic decomposition of
integer-valued measures. Both hypotheses are needed: `n • δ_a` has the single atom `a`
(`TauCeti.PointMeasure.toFinset_nsmul_dirac`), and a point measure with infinitely many atoms has
`toFinset = ∅` (`TauCeti.PointMeasure.toFinset_eq_empty_of_infinite`).

On a σ-compact standard Borel space, the local configuration in a measurable window is a
measurable function of the point measure. Where the mass in the window is finite, its atoms there
are the entries of the measurable enumeration of occurrences
(`Measurable.exists_finite_occurrence_enumeration`) of the restriction to the window; where it is
infinite, there are infinitely many atoms
(`TauCeti.PointMeasure.finite_inter_positiveSingletons_iff`) and the local configuration is empty.

## Main definitions

* `TauCeti.PointMeasure.ofFinset`: the point measure of a finite configuration.
* `TauCeti.PointMeasure.toFinset`: the finite set of atoms of a point measure.

## Main statements

* `TauCeti.PointMeasure.ofFinset_apply`: `(ofFinset x) A` is the number of points of `x` in a
  measurable set `A`.
* `TauCeti.PointMeasure.isSimple_ofFinset`: for measurable singletons, the point measure of a
  configuration is simple.
* `TauCeti.PointMeasure.localConfig_ofFinset`, `TauCeti.PointMeasure.toFinset_ofFinset`: for
  measurable singletons, the atoms of `ofFinset x` in `Δ` are the points of `x` in `Δ`.
* `TauCeti.PointMeasure.measurable_ofFinset`: for a measurable diagonal, `ofFinset` is measurable
  for the σ-algebra of finite configurations.
* `TauCeti.PointMeasure.ofFinset_toFinset`: a simple point measure of finite total mass on a
  standard Borel space is the point measure of its atoms.
* `TauCeti.PointMeasure.measurable_localConfig`, `TauCeti.PointMeasure.measurable_toFinset`: on a
  σ-compact standard Borel space, the local configuration in a measurable window, and the finite
  set of atoms, are measurable functions of the point measure.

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

namespace TauCeti.PointMeasure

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

/-- For measurable singletons, the mass of `ofFinset x` at a point is `1` on `x` and `0` off it. -/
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

/-- For measurable singletons, the point measure of a finite configuration is simple. -/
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
theorem toFinset_eq_empty_of_infinite {ξ : PointMeasure S}
    (h : (ξ : Measure S).positiveSingletons.Infinite) : ξ.toFinset = ∅ :=
  Measure.localConfig_eq_empty_of_infinite (by rwa [univ_inter])

/-- For measurable singletons, in a window with compact closure, such as a bounded window of a
proper space, the local configuration of a point measure consists of the points of the window of
positive mass. -/
theorem mem_localConfig [MeasurableSingletonClass S] (ξ : PointMeasure S) {Δ : Set S}
    (hΔ : IsCompact (closure Δ)) {a : S} :
    a ∈ (ξ : Measure S).localConfig Δ ↔ a ∈ Δ ∧ (ξ : Measure S) {a} ≠ 0 :=
  ξ.isIntegerValued.mem_localConfig
    (by rw [← coe_count]; exact ENat.toENNReal_ne_top.2 (ξ.count_lt_top hΔ).ne)

/-- For measurable singletons, the local configuration of the point measure of a finite
configuration in a window is the set of its points in the window. -/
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

/-- For measurable singletons, the atoms of the point measure of a finite configuration are its
points. -/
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
configurations. -/
@[fun_prop]
theorem measurable_ofFinset [MeasurableEq S] :
    Measurable (ofFinset (S := S)) := by
  classical
  refine measurable_iff_count.2 fun A hA ↦ ?_
  simp_rw [count_ofFinset _ hA]
  exact (Measurable.of_discrete (f := ((↑) : ℕ → ℕ∞))).comp (measurable_card_filter_mem hA)

/-- For measurable singletons, if the restriction of `ξ` to `Δ` is the Dirac sum of an optional
sequence whose first `N` entries are present and whose later entries are absent, the local
configuration of `ξ` in `Δ` is the configuration of the first `N` entries. -/
private theorem localConfig_eq_toConfig [MeasurableSingletonClass S] (ξ : PointMeasure S)
    {Δ : Set S} {N : ℕ} (hN : (ξ : Measure S) Δ = N) {e : ℕ → Option S}
    (hlt : ∀ n, e n ≠ none ↔ n < N)
    (hsum : (ξ : Measure S).restrict Δ = Measure.sum fun n ↦ (e n).elim 0 Measure.dirac)
    (x₀ : S) : (ξ : Measure S).localConfig Δ = toConfig fun i : Fin N ↦ (e i).elim x₀ id := by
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
      simpa [hen, dirac_eq_zero_iff_notMem (measurableSet_singleton a)] using hn
  · rintro ⟨i, hi⟩
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 ((hlt i).2 i.isLt)
    refine ⟨i, ?_⟩
    simp only [hy, Option.elim_some, id_eq] at hi
    simp [hy, hi]

/-- On a standard Borel space, there is a measurable family `e γ` of optional sequences whose
first `N` entries list the atoms in a measurable window `Δ` of every point measure `γ` with `N`
points in `Δ`. -/
private theorem exists_measurable_localConfig_eq_toConfig [StandardBorelSpace S] {Δ : Set S}
    (hΔ : MeasurableSet Δ) (x₀ : S) :
    ∃ e : PointMeasure S → ℕ → Option S, Measurable e ∧ ∀ (γ : PointMeasure S) (N : ℕ),
      (γ : Measure S) Δ = N →
        (γ : Measure S).localConfig Δ = toConfig fun i : Fin N ↦ (e γ i).elim x₀ id := by
  classical
  -- The occurrences of `γ` in `Δ`, replaced by `0` where they are infinitely many.
  let ν : PointMeasure S → Measure S := fun γ ↦
    if (γ : Measure S) Δ = ∞ then 0 else (γ : Measure S).restrict Δ
  have hν : Measurable ν := by
    refine Measurable.ite (((Measure.measurable_coe hΔ).comp measurable_toMeasure)
      (measurableSet_singleton ∞)) measurable_const ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [Measure.restrict_apply hB]
    exact (Measure.measurable_coe (hB.inter hΔ)).comp measurable_toMeasure
  have hfin (γ : PointMeasure S) : IsFiniteMeasure (ν γ) := by
    by_cases h : (γ : Measure S) Δ = ∞ <;> simp only [ν, h, ↓reduceIte]
    · infer_instance
    · exact isFiniteMeasure_restrict.2 h
  have hint (γ : PointMeasure S) : (ν γ).IsIntegerValued := by
    by_cases h : (γ : Measure S) Δ = ∞ <;> simp only [ν, h, ↓reduceIte]
    · exact Measure.isIntegerValued_zero
    · exact γ.isIntegerValued.restrict
  obtain ⟨e, he, hnone, hsum⟩ := Measurable.exists_finite_occurrence_enumeration hν hfin hint
  refine ⟨e, he, fun γ N hN ↦ ?_⟩
  have hνγ : ν γ = (γ : Measure S).restrict Δ := by simp [ν, hN]
  refine γ.localConfig_eq_toConfig hN (fun n ↦ ?_) (hνγ.symm.trans (hsum γ)) x₀
  rw [ne_eq, hnone, hνγ, Measure.restrict_apply_univ, hN, not_le, Nat.cast_lt]

/-- On a σ-compact standard Borel space, the local configuration `γ ↦ localConfig γ Δ` in a
measurable window is a measurable map from point measures into finite configurations. It is empty
where the mass of `γ` in `Δ` is infinite. -/
theorem measurable_localConfig [StandardBorelSpace S] [SigmaCompactSpace S] {Δ : Set S}
    (hΔ : MeasurableSet Δ) : Measurable fun γ : PointMeasure S ↦ (γ : Measure S).localConfig Δ := by
  obtain hS | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty S
  · exact measurable_of_subsingleton_codomain _
  obtain ⟨e, he, hkey⟩ := exists_measurable_localConfig_eq_toConfig hΔ x₀
  -- The local configuration is `∅` where the count in `Δ` is infinite and the configuration of
  -- the first `N` entries of `e γ` where it is `N`.
  let G : PointMeasure S × ℕ∞ → Finset S := fun p ↦
    ENat.recTopCoe ∅ (fun N ↦ toConfig fun i : Fin N ↦ (e p.1 i).elim x₀ id) p.2
  have hG : Measurable G := measurable_from_prod_countable_left fun n ↦ by
    cases n with
    | top => exact measurable_const
    | coe N => exact (measurable_toConfig N).comp (Measurable.of_eval fun i ↦
        (Option.measurable_elim x₀ measurable_id).comp ((measurable_pi_apply (i : ℕ)).comp he))
  convert hG.comp (measurable_id.prodMk (measurable_count hΔ)) using 1
  funext γ
  cases h : γ.count Δ with
  | top =>
    refine (Measure.localConfig_eq_empty_of_infinite fun hf ↦
      γ.finite_inter_positiveSingletons_iff.1 hf ?_).trans ?_
    · rw [← coe_count, h, ENat.toENNReal_top]
    · simp [G, h]
  | coe N => simpa [G, h] using hkey γ N (by rw [← coe_count, h, ENat.toENNReal_coe])

/-- On a σ-compact standard Borel space, the finite set of atoms of a point measure is a
measurable function of the point measure. -/
@[fun_prop]
theorem measurable_toFinset [StandardBorelSpace S] [SigmaCompactSpace S] :
    Measurable (toFinset (S := S)) :=
  measurable_localConfig MeasurableSet.univ

/-! ### Negative controls -/

/-- For measurable singletons, a point of multiplicity `n ≠ 0` is a single atom. For `n ≥ 2` the
point measure of the atoms of `n • δ_a` is `δ_a`, so the simplicity hypothesis of
`TauCeti.PointMeasure.ofFinset_toFinset` cannot be dropped. -/
theorem toFinset_nsmul_dirac [MeasurableSingletonClass S] {n : ℕ} (hn : n ≠ 0) (a : S) :
    (n • PointMeasure.dirac a).toFinset = {a} := by
  rw [toFinset_def, toMeasure_nsmul, toMeasure_dirac, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    Measure.localConfig_smul (by exact_mod_cast hn), Measure.localConfig_dirac]
  simp

end TauCeti.PointMeasure
