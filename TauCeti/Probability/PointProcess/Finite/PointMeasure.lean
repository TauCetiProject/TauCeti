/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
public import TauCeti.MeasureTheory.Measure.PointMeasure.Tuple
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict

/-!
# Measurability of the conversions between finite configurations and point measures

The point measure `TauCeti.PointMeasure.ofFinset x` of a finite configuration and the local
configuration `MeasureTheory.Measure.localConfig γ Δ` of a point measure are measurable for the
σ-algebra `TauCeti.configMeasurableSpace` of finite configurations.

For a measurable diagonal, `ofFinset` is measurable: the count of `ofFinset x` in a measurable set
`A` is the number of points of `x` in `A` (`TauCeti.measurable_card_filter_mem`).

On a σ-compact standard Borel space, the local configuration in a measurable window is a
measurable function of the point measure. Where the mass in the window is finite, its atoms there
are the entries of the measurable enumeration of occurrences
(`Measurable.exists_finite_occurrence_enumeration`) of the restriction to the window; where it is
infinite, there are infinitely many atoms
(`MeasureTheory.Measure.IsIntegerValued.finite_inter_positiveSingletons_iff`) and the local
configuration is empty.

## Main statements

* `TauCeti.PointMeasure.toFinset_ofTuple`: for measurable singletons, the atoms of the point
  measure `∑ᵢ δ_{xᵢ}` of a tuple form the configuration of the tuple.
* `TauCeti.PointMeasure.measurable_ofFinset`: for a measurable diagonal, `ofFinset` is measurable
  for the σ-algebra of finite configurations.
* `TauCeti.PointMeasure.measurable_localConfig`, `TauCeti.PointMeasure.measurable_toFinset`: on a
  σ-compact standard Borel space, the local configuration in a measurable window, and the finite
  set of atoms, are measurable functions of the point measure.
* `TauCeti.PointMeasure.measurableSet_setOf_isSimple`: on a σ-compact standard Borel space whose
  topology is R₁ and whose open sets are measurable, simple point measures form a measurable set.

## References

* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Chapter 6 (simple point processes and the atoms of point measures).
* David Dereudre, *Introduction to the theory of Gibbs point processes*, in *Stochastic Geometry*,
  Lecture Notes in Mathematics 2237, Springer, 2019, Section 5.2 (finite configurations of a
  configuration in a bounded set).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal TauCeti.FiniteConfiguration

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

/-! ### Tuples -/

/-- For measurable singletons, the atoms of the point measure `∑ᵢ δ_{xᵢ}` of a tuple `x` are the
points of its configuration `toConfig x`; both forget the multiplicity of a repeated point. -/
@[simp]
theorem toFinset_ofTuple [MeasurableSingletonClass S] {n : ℕ} (x : Fin n → S) :
    (ofTuple x).toFinset = toConfig x := by
  classical
  ext a
  rw [toFinset_def, (ofTuple x).isIntegerValued.mem_localConfig (Δ := univ) (by simp)]
  simp [configurationMeasure_apply_singleton, Finset.filter_eq_empty_iff]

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
  have hν : Measurable ν :=
    Measurable.ite (((Measure.measurable_coe hΔ).comp measurable_toMeasure)
      (measurableSet_singleton ∞)) measurable_const
      ((Measure.measurable_restrict hΔ).comp measurable_toMeasure)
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
      γ.isIntegerValued.finite_inter_positiveSingletons_iff.1 hf ?_).trans ?_
    · rw [← coe_count, h, ENat.toENNReal_top]
    · simp [G, h]
  | coe N => simpa [G, h] using hkey γ N (by rw [← coe_count, h, ENat.toENNReal_coe])

/-- On a σ-compact standard Borel space, the finite set of atoms of a point measure is a
measurable function of the point measure. -/
@[fun_prop]
theorem measurable_toFinset [StandardBorelSpace S] [SigmaCompactSpace S] :
    Measurable (toFinset (S := S)) := by
  rw [funext toFinset_def]
  exact measurable_localConfig MeasurableSet.univ

/-- On a σ-compact standard Borel space whose topology is R₁ and whose open sets are measurable,
the simple point measures form a measurable set. -/
theorem measurableSet_setOf_isSimple [R1Space S] [OpensMeasurableSpace S] [StandardBorelSpace S]
    [SigmaCompactSpace S] : MeasurableSet {ξ : PointMeasure S | ξ.IsSimple} := by
  -- Cover `S` by the compact closed windows `K n`. On each of them the mass is finite.
  let K (n : ℕ) : Set S := closure (compactCovering S n)
  have hK (n : ℕ) : MeasurableSet (K n) := isClosed_closure.measurableSet
  have hfin (ξ : PointMeasure S) (n : ℕ) : (ξ.restrict (K n) : Measure S) univ ≠ ∞ := by
    rw [toMeasure_restrict, Measure.restrict_apply_univ]
    exact (isCompact_compactCovering S n).closure.measure_ne_top
  have hset : {ξ : PointMeasure S | ξ.IsSimple} = ⋂ n, {ξ | (ξ.restrict (K n)).count univ =
      (ξ.restrict (K n)).toFinset.card} := by
    ext ξ
    simp only [mem_iInter, mem_ofPred_eq, ← isSimple_iff_count_univ_eq_card (hfin ξ _)]
    exact isSimple_iff_forall_restrict (iUnion_closure_compactCovering S)
  rw [hset]
  refine MeasurableSet.iInter fun n ↦ measurableSet_eq_fun
    ((measurable_count MeasurableSet.univ).comp (measurable_restrict (hK n))) ?_
  exact (Measurable.of_discrete (f := ((↑) : ℕ → ℕ∞))).comp
    (measurable_card.comp (measurable_toFinset.comp (measurable_restrict (hK n))))

end TauCeti.PointMeasure
