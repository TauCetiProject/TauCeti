/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Topology.Instances.ENat
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.MeasureTheory.Measure.LocallyFiniteMeasure.Basic

import TauCeti.Data.ENat.ENNReal

/-!
# Point measures and their counts

A point measure on a topological space `S` is a locally finite measure that is integer-valued:
every measurable set of finite mass has natural-number mass. These are the realizations of point
processes, as in Kallenberg (extended integer-valued locally finite measures) and Last–Penrose
(locally finite counting measures). Multiplicities are allowed; `TauCeti.PointMeasure.IsSimple`
excludes them.

The count `TauCeti.PointMeasure.count ξ A : ℕ∞` of a point measure on a set is its mass read as
an extended natural number, infinite counts included; cast back to `ℝ≥0∞` it is the mass
(`TauCeti.PointMeasure.coe_count`). Falling factorials of counts on disjoint windows count
ordered tuples of points without repetition, a point of mass `m` counting as `m` separate
points; their products are the factorial count moments
(`TauCeti.PointMeasure.factorialCountMoment`). On a nonempty standard Borel space with a
σ-compact topology, every point measure is the sum `∑_{n < κ} δ_{x n}` of the Dirac measures at
the first `κ` terms of a sequence (`TauCeti.PointMeasure.exists_eq_sum_dirac`).

A marked point measure on `S × E` is an integer-valued measure whose projection to `S` is finite
on compact sets; its ground measure is a point measure on `S`
(`TauCeti.MarkedPointMeasure.ground`). Point measures and marked point measures form additive
commutative monoids under superposition, and the ground measure and the coercions to locally
finite measures are additive.

## Main definitions

* `TauCeti.PointMeasure S`: locally finite integer-valued measures on `S`.
* `TauCeti.PointMeasure.count`: the count of a point measure on a set, in `ℕ∞`.
* `TauCeti.PointMeasure.factorialCountMoment`: the product `∏ⱼ ξ(Bⱼ)^{(nⱼ)}` of falling
  factorials of counts, the integrand of the factorial moments of a point process.
* `TauCeti.PointMeasure.IsSimple`: no point carries mass larger than one.
* `TauCeti.MarkedPointMeasure S E`: integer-valued measures on `S × E` with locally finite
  projection to `S`.

## Main results

* `TauCeti.PointMeasure.coe_count`: the count is the mass.
* `TauCeti.PointMeasure.natCast_toNat_count_eq_toReal`: the count, read as a real number, is the
  real mass.
* `TauCeti.PointMeasure.isSimple_dirac_add_dirac_iff`: `δ_a + δ_b` is simple exactly when
  `a ≠ b`.
* `TauCeti.PointMeasure.factorialCountMoment_const`: with every index assigned to one window,
  the factorial count moment is a single falling factorial of its count.
* `TauCeti.PointMeasure.exists_eq_sum_dirac`: the atomic decomposition of a point measure.
* `TauCeti.PointMeasure.exists_eq_sum_dirac_lt_count_univ`: the same decomposition for a σ-finite
  point measure on a standard Borel space, indexed by the naturals below its total count.
* `TauCeti.PointMeasure.mem_localConfig`: for measurable singletons, the local configuration of
  a point measure in a window with compact closure consists of the points of positive mass there.
* `TauCeti.PointMeasure.measurableSpace_eq_comap`: the σ-algebra of point measures is induced by
  the coercion to measures.
* `TauCeti.PointMeasure.exists_measurable_ae_eq`: a measurable family of measures that are almost
  surely integer-valued and finite on compact sets has a version that is a measurable family of
  point measures.
* `TauCeti.PointMeasure.measurable_iff_count`: a family of point measures, with the measurable
  structure inherited from measure evaluation, is measurable exactly when its counts are.
* `TauCeti.MarkedPointMeasure.measurable_iff`: a family of marked point measures, with the
  measurable structure inherited from measure evaluation, is measurable exactly when its
  underlying measures are.

## References

* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 1.6.
* Günter Last and Mathew Penrose, *Lectures on the Poisson Process*, Cambridge University
  Press, 2018, Definition 6.6, Corollary 6.5 and (4.6)–(4.7).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Finset

namespace TauCeti

/-- The type of point measures on `S`: measures that are finite on compact sets and give
natural-number mass to every measurable set of finite mass. -/
@[expose] def PointMeasure (S : Type*) [TopologicalSpace S] [MeasurableSpace S] : Type _ :=
  {μ : Measure S // IsFiniteMeasureOnCompacts μ ∧ μ.IsIntegerValued}

/-- The type of marked point measures on `S × E`: integer-valued measures whose projection to `S`
is finite on compact sets. -/
@[expose] def MarkedPointMeasure (S E : Type*) [TopologicalSpace S] [MeasurableSpace S]
    [MeasurableSpace E] : Type _ :=
  {μ : Measure (S × E) // IsFiniteMeasureOnCompacts μ.fst ∧ μ.IsIntegerValued}

variable {S E : Type*} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace E]

namespace PointMeasure

/-- The underlying measure of a point measure. -/
@[coe] def toMeasure : PointMeasure S → Measure S := Subtype.val

instance : CoeOut (PointMeasure S) (Measure S) := ⟨toMeasure⟩

instance (ξ : PointMeasure S) : IsFiniteMeasureOnCompacts (ξ : Measure S) := ξ.property.1

/-- The underlying measure of a point measure is integer-valued. -/
theorem isIntegerValued (ξ : PointMeasure S) : (ξ : Measure S).IsIntegerValued := ξ.property.2

/-- An integer-valued measure finite on compact sets, as a point measure. -/
def mk (μ : Measure S) [IsFiniteMeasureOnCompacts μ] (hμ : μ.IsIntegerValued) :
    PointMeasure S :=
  ⟨μ, ‹_›, hμ⟩

@[simp, norm_cast]
theorem toMeasure_mk (μ : Measure S) [IsFiniteMeasureOnCompacts μ] (hμ : μ.IsIntegerValued) :
    (mk μ hμ : Measure S) = μ := (rfl)

@[simp]
theorem mk_toMeasure (ξ : PointMeasure S) : mk (ξ : Measure S) ξ.isIntegerValued = ξ := (rfl)

theorem toMeasure_injective : Function.Injective (toMeasure : PointMeasure S → Measure S) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem toMeasure_inj {ξ η : PointMeasure S} : (ξ : Measure S) = η ↔ ξ = η :=
  toMeasure_injective.eq_iff

@[ext]
theorem ext {ξ η : PointMeasure S} (h : (ξ : Measure S) = η) : ξ = η :=
  toMeasure_injective h

/-- A point measure as a locally finite measure. -/
@[coe] def toLocallyFinite (ξ : PointMeasure S) : LocallyFiniteMeasure S :=
  LocallyFiniteMeasure.mk (ξ : Measure S)

instance : Coe (PointMeasure S) (LocallyFiniteMeasure S) := ⟨toLocallyFinite⟩

@[simp, norm_cast]
theorem toMeasure_toLocallyFinite (ξ : PointMeasure S) :
    (ξ.toLocallyFinite : Measure S) = ξ :=
  LocallyFiniteMeasure.toMeasure_mk _

theorem toLocallyFinite_injective :
    Function.Injective (toLocallyFinite : PointMeasure S → LocallyFiniteMeasure S) :=
  fun _ _ h ↦ ext (by simpa using congrArg LocallyFiniteMeasure.toMeasure h)

@[simp, norm_cast]
theorem toLocallyFinite_inj {ξ η : PointMeasure S} :
    ξ.toLocallyFinite = η.toLocallyFinite ↔ ξ = η :=
  toLocallyFinite_injective.eq_iff

instance : Zero (PointMeasure S) := ⟨mk 0 Measure.isIntegerValued_zero⟩

instance : Add (PointMeasure S) :=
  ⟨fun ξ η ↦ mk ((ξ : Measure S) + η) (ξ.isIntegerValued.add η.isIntegerValued)⟩

instance : SMul ℕ (PointMeasure S) :=
  ⟨fun n ξ ↦ mk (n • (ξ : Measure S)) (ξ.isIntegerValued.nsmul n)⟩

@[simp, norm_cast]
theorem toMeasure_zero : ((0 : PointMeasure S) : Measure S) = 0 := (rfl)

@[simp, norm_cast]
theorem toMeasure_add (ξ η : PointMeasure S) :
    ((ξ + η : PointMeasure S) : Measure S) = ξ + η := (rfl)

@[simp, norm_cast]
theorem toMeasure_nsmul (n : ℕ) (ξ : PointMeasure S) :
    ((n • ξ : PointMeasure S) : Measure S) = n • (ξ : Measure S) := (rfl)

/-- Point measures form an additive commutative monoid under superposition. -/
instance : AddCommMonoid (PointMeasure S) :=
  toMeasure_injective.addCommMonoid _ toMeasure_zero toMeasure_add fun _ _ ↦ toMeasure_nsmul _ _

@[simp, norm_cast]
theorem toLocallyFinite_zero : (0 : PointMeasure S).toLocallyFinite = 0 :=
  LocallyFiniteMeasure.ext (by simp)

@[simp, norm_cast]
theorem toLocallyFinite_add (ξ η : PointMeasure S) :
    (ξ + η).toLocallyFinite = ξ.toLocallyFinite + η.toLocallyFinite :=
  LocallyFiniteMeasure.ext (by simp)

@[simp, norm_cast]
theorem toLocallyFinite_nsmul (n : ℕ) (ξ : PointMeasure S) :
    (n • ξ).toLocallyFinite = n • ξ.toLocallyFinite :=
  LocallyFiniteMeasure.ext (by simp)

/-- The point measure with a single point at `x`. -/
protected def dirac (x : S) : PointMeasure S :=
  mk (Measure.dirac x) (Measure.isIntegerValued_dirac x)

@[simp, norm_cast]
theorem toMeasure_dirac (x : S) : (PointMeasure.dirac x : Measure S) = Measure.dirac x := (rfl)

/-- Forgetting the point measure structure preserves zero and superposition. -/
def toMeasureAddMonoidHom : PointMeasure S →+ Measure S where
  toFun := toMeasure
  map_zero' := toMeasure_zero
  map_add' := toMeasure_add

@[simp]
theorem toMeasureAddMonoidHom_apply (ξ : PointMeasure S) :
    toMeasureAddMonoidHom ξ = (ξ : Measure S) := (rfl)

/-- The underlying measure of a finite superposition is the sum of the underlying measures. -/
@[simp, norm_cast]
theorem toMeasure_finsetSum {ι : Type*} (s : Finset ι) (ξ : ι → PointMeasure S) :
    ((∑ i ∈ s, ξ i : PointMeasure S) : Measure S) = ∑ i ∈ s, (ξ i : Measure S) :=
  map_sum toMeasureAddMonoidHom ξ s

/-! ### Measurable structure -/

/-- Point measures inherit their measurable structure from measure evaluation. -/
instance : MeasurableSpace (PointMeasure S) :=
  MeasurableSpace.comap toMeasure inferInstance

/-- The σ-algebra of point measures is induced by the coercion to measures. -/
theorem measurableSpace_eq_comap :
    (inferInstance : MeasurableSpace (PointMeasure S)) =
      MeasurableSpace.comap (toMeasure (S := S)) inferInstance := (rfl)

/-- Measurability of a family of point measures is tested on its underlying measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → PointMeasure S} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure S) :=
  measurable_comap_iff

/-- An almost everywhere measurable family of measures whose members are almost surely
integer-valued and finite on compact sets is almost surely equal to a measurable family of point
measures. -/
theorem exists_measurable_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure S} (hM : AEMeasurable M P) (hint : ∀ᵐ ω ∂P, (M ω).IsIntegerValued)
    (hfin : ∀ᵐ ω ∂P, IsFiniteMeasureOnCompacts (M ω)) :
    ∃ N : Ω → PointMeasure S, Measurable N ∧ ∀ᵐ ω ∂P, (N ω : Measure S) = M ω := by
  have hmem : ∀ᵐ ω ∂P, M ω ∈ range (toMeasure (S := S)) := by
    filter_upwards [hint, hfin] with ω hω _ using ⟨mk (M ω) hω, toMeasure_mk _ _⟩
  obtain ⟨M', hM', hrange, hMM'⟩ := hM.exists_ae_eq_range_subset hmem ⟨_, mem_range_self 0⟩
  choose N hN using fun ω ↦ hrange (mem_range_self ω)
  exact ⟨N, measurable_iff.2 (by simpa only [hN] using hM'),
    hMM'.mono fun ω h ↦ (hN ω).trans h.symm⟩

/-- Forgetting the point measure structure is measurable. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable (fun ξ : PointMeasure S ↦ (ξ : Measure S)) :=
  comap_measurable _

/-- Forgetting integer-valuedness is measurable. -/
@[fun_prop]
theorem measurable_toLocallyFinite : Measurable (toLocallyFinite (S := S)) :=
  LocallyFiniteMeasure.measurable_iff.2 <| by
    simpa only [toMeasure_toLocallyFinite] using measurable_toMeasure

/-- Sending a location to its one-point configuration is measurable. -/
@[fun_prop]
theorem measurable_dirac : Measurable (PointMeasure.dirac (S := S)) :=
  measurable_iff.2 (by simpa only [toMeasure_dirac] using Measure.measurable_dirac)

/-! ### Counts -/

/-- The count of a point measure on a set: its mass as an extended natural number, `⊤` when the
mass is infinite. -/
def count (ξ : PointMeasure S) (A : Set S) : ℕ∞ := ⌊(ξ : Measure S) A⌋ₑ

theorem count_def (ξ : PointMeasure S) (A : Set S) : ξ.count A = ⌊(ξ : Measure S) A⌋ₑ := (rfl)

/-- The count of a point measure, cast to `ℝ≥0∞`, is its mass. The set need not be measurable:
its mass is that of a measurable hull. -/
@[simp]
theorem coe_count (ξ : PointMeasure S) (A : Set S) : (ξ.count A : ℝ≥0∞) = (ξ : Measure S) A := by
  rw [count_def, ← measure_toMeasurable A]
  rcases Measure.isIntegerValued_iff.1 ξ.isIntegerValued _ (measurableSet_toMeasurable _ A) with
    ⟨n, hn⟩ | hn
  · rw [hn, ← ENat.toENNReal_coe, ENat.floor_natCast]
  · simp [hn]

theorem count_eq_iff {ξ : PointMeasure S} {A : Set S} {n : ℕ∞} :
    ξ.count A = n ↔ (ξ : Measure S) A = n := by
  rw [← coe_count, ENat.toENNReal_inj]

@[simp]
theorem count_eq_top_iff {ξ : PointMeasure S} {A : Set S} :
    ξ.count A = ⊤ ↔ (ξ : Measure S) A = ∞ := by
  simp [count_eq_iff]

@[simp]
theorem count_eq_zero_iff {ξ : PointMeasure S} {A : Set S} :
    ξ.count A = 0 ↔ (ξ : Measure S) A = 0 := by
  simp [count_eq_iff]

/-- A point measure has finitely many points in a compact set. -/
theorem count_lt_top_of_isCompact (ξ : PointMeasure S) {K : Set S} (hK : IsCompact K) :
    ξ.count K < ⊤ := by
  rw [← ENat.toENNReal_lt_top, coe_count]
  exact hK.measure_lt_top

@[gcongr]
theorem count_mono (ξ : PointMeasure S) {A B : Set S} (h : A ⊆ B) : ξ.count A ≤ ξ.count B := by
  rw [← ENat.toENNReal_le, coe_count, coe_count]
  exact measure_mono h

@[simp]
theorem count_empty (ξ : PointMeasure S) : ξ.count ∅ = 0 := by
  simp

@[simp]
theorem count_zero (A : Set S) : (0 : PointMeasure S).count A = 0 := by
  simp

@[simp]
theorem count_add (ξ η : PointMeasure S) (A : Set S) :
    (ξ + η).count A = ξ.count A + η.count A := by
  rw [← ENat.toENNReal_inj, ENat.toENNReal_add]
  simp

@[simp]
theorem count_nsmul (n : ℕ) (ξ : PointMeasure S) (A : Set S) :
    (n • ξ).count A = n * ξ.count A := by
  rw [← ENat.toENNReal_inj, ENat.toENNReal_mul]
  simp

/-- Counts add over disjoint sets, the second of which is measurable. -/
theorem count_union (ξ : PointMeasure S) {A B : Set S} (hd : Disjoint A B)
    (hB : MeasurableSet B) : ξ.count (A ∪ B) = ξ.count A + ξ.count B := by
  rw [← ENat.toENNReal_inj, ENat.toENNReal_add]
  simp [measure_union hd hB]

theorem count_dirac (x : S) {A : Set S} (hA : MeasurableSet A) [Decidable (x ∈ A)] :
    (PointMeasure.dirac x).count A = if x ∈ A then 1 else 0 := by
  rw [count_eq_iff, toMeasure_dirac, Measure.dirac_apply' _ hA]
  split_ifs with hx <;> simp [hx]

/-- Point measures agreeing on the counts of all measurable sets are equal. -/
theorem ext_count {ξ η : PointMeasure S}
    (h : ∀ A : Set S, MeasurableSet A → ξ.count A = η.count A) : ξ = η :=
  ext <| Measure.ext fun A hA ↦ by rw [← coe_count, ← coe_count, h A hA]

/-- A finite superposition counts the sum of the occurrences in its summands. -/
@[simp]
theorem count_finsetSum {ι : Type*} (s : Finset ι) (ξ : ι → PointMeasure S) (A : Set S) :
    (∑ i ∈ s, ξ i).count A = ∑ i ∈ s, (ξ i).count A := by
  apply ENat.toENNReal_inj.1
  simpa only [coe_count, toMeasure_finsetSum, sum_apply,
    ENat.toENNRealRingHom_apply] using
    (map_sum ENat.toENNRealRingHom (fun i ↦ (ξ i).count A) s).symm

/-- The count on a countable union of pairwise disjoint measurable sets is the sum of the
counts. -/
theorem count_iUnion (ξ : PointMeasure S) {ι : Type*} [Countable ι] {A : ι → Set S}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hA : ∀ i, MeasurableSet (A i)) :
    ξ.count (⋃ i, A i) = ∑' i, ξ.count (A i) := by
  apply ENat.toENNReal_inj.1
  simp only [coe_count, measure_iUnion hdisj hA, tsum_eq_iSup_sum, ENat.toENNReal_iSup]
  congr with s
  simpa only [ENat.toENNRealRingHom_apply, coe_count] using
    (map_sum ENat.toENNRealRingHom (fun i ↦ ξ.count (A i)) s).symm

/-- The count of a relatively compact set is finite. -/
theorem count_lt_top (ξ : PointMeasure S) {A : Set S} (hA : IsCompact (closure A)) :
    ξ.count A < ⊤ :=
  (ξ.count_mono subset_closure).trans_lt (ξ.count_lt_top_of_isCompact hA)

/-- The count of a relatively compact set is finite, so reading it as a natural number loses
nothing: cast to `ℝ≥0∞`, it is the count. -/
@[simp]
theorem natCast_toNat_count (ξ : PointMeasure S) {A : Set S} (hA : IsCompact (closure A)) :
    ((ξ.count A).toNat : ℝ≥0∞) = ξ.count A := by
  rw [← ENat.natCast_toNat (ξ.count_lt_top hA).ne, ENat.toNat_natCast, ENat.toENNReal_coe]

/-- The powers of the count of a relatively compact set, read as a real number through its
natural-number value, are the powers of the count in `ℝ≥0∞`. -/
theorem ofReal_toNat_count_pow (ξ : PointMeasure S) {A : Set S} (hA : IsCompact (closure A))
    (n : ℕ) : ENNReal.ofReal (((ξ.count A).toNat : ℝ) ^ n) = (ξ.count A : ℝ≥0∞) ^ n := by
  rw [← ξ.natCast_toNat_count hA, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]

/-- The count of any set, read as a real number through its natural-number value, is the real
mass of the set. When the mass is infinite both sides are `0`, the junk values of `ENat.toNat ⊤`
and `ENNReal.toReal ∞`. -/
@[simp]
theorem natCast_toNat_count_eq_toReal (ξ : PointMeasure S) (A : Set S) :
    ((ξ.count A).toNat : ℝ) = ((ξ : Measure S) A).toReal := by
  rw [← coe_count, ENat.toReal_toENNReal]

/-- Counting occurrences in a measurable set is a measurable operation. -/
@[fun_prop]
theorem measurable_count {A : Set S} (hA : MeasurableSet A) :
    Measurable (fun ξ : PointMeasure S ↦ ξ.count A) := by
  refine ENat.measurable_iff.2 fun n ↦ ?_
  have hmass := (Measure.measurable_coe hA).comp measurable_toMeasure
  convert hmass (measurableSet_singleton (n : ℝ≥0∞)) using 1
  ext ξ
  simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, count_eq_iff,
    ENat.toENNReal_coe]

/-- Prescribing the counts of countably many measurable windows is a measurable event. -/
theorem measurableSet_setOf_forall_count_eq {ι : Type*} [Countable ι] {A : ι → Set S}
    (hA : ∀ i, MeasurableSet (A i)) (k : ι → ℕ∞) :
    MeasurableSet {ξ : PointMeasure S | ∀ i, ξ.count (A i) = k i} := by
  rw [ofPred_forall]
  exact .iInter fun i ↦ measurable_count (hA i) (measurableSet_singleton _)

/-- Any function of the natural-number value of the count of a measurable set is a measurable
function of the point measure. -/
theorem measurable_comp_toNat_count {β : Type*} [MeasurableSpace β] {A : Set S}
    (hA : MeasurableSet A) (f : ℕ → β) :
    Measurable fun ξ : PointMeasure S ↦ f (ξ.count A).toNat :=
  (Measurable.of_discrete (f := fun a : ℕ∞ ↦ f a.toNat)).comp (measurable_count hA)

/-- A family of point measures is measurable exactly when its counts on measurable sets are. -/
theorem measurable_iff_count {Ω : Type*} [MeasurableSpace Ω] {N : Ω → PointMeasure S} :
    Measurable N ↔ ∀ A : Set S, MeasurableSet A → Measurable fun ω ↦ (N ω).count A := by
  refine ⟨fun h _ hA ↦ (measurable_count hA).comp h, fun h ↦ measurable_iff.2 ?_⟩
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hcoe : Measurable (fun ω ↦ ((N ω).count A : ℝ≥0∞)) :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp (h A hA)
  simpa only [coe_count] using hcoe

/-! ### Factorial count moments -/

/-- The factorial count moment `∏ⱼ ξ(Bⱼ)^{(nⱼ)}` of an assignment `c` of the indices `i : ι` to
the windows `B j`, where `nⱼ` is the number of indices assigned to `B j` and `a^{(k)}` is the
falling factorial `a (a - 1) ⋯ (a - k + 1)`. For disjoint windows it counts the ordered tuples
of points of `ξ` whose `i`th point lies in `B (c i)`, where a point of mass `m` is counted as `m`
separate points and no separate point is used twice; for simple `ξ` these are the tuples of
distinct points. A window with infinitely many points has its count read as `0` (the junk
value of `ENat.toNat ⊤`), so its factor is `0` whenever some index is assigned to it and `1`
otherwise; on relatively compact windows every count is finite
(`TauCeti.PointMeasure.count_lt_top`). -/
def factorialCountMoment (ξ : PointMeasure S) {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (B : κ → Set S) (c : ι → κ) : ℝ≥0∞ :=
  ∏ j, ((ξ.count (B j)).toNat.descFactorial #{i | c i = j} : ℝ≥0∞)

section FactorialCountMoment

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem factorialCountMoment_def (ξ : PointMeasure S) (B : κ → Set S) (c : ι → κ) :
    ξ.factorialCountMoment B c =
      ∏ j, ((ξ.count (B j)).toNat.descFactorial #{i | c i = j} : ℝ≥0∞) :=
  (rfl)

/-- The factorial count moment on measurable windows is a measurable function of the point
measure. -/
@[fun_prop]
theorem measurable_factorialCountMoment {B : κ → Set S} (hB : ∀ j, MeasurableSet (B j))
    (c : ι → κ) : Measurable fun ξ : PointMeasure S ↦ ξ.factorialCountMoment B c := by
  simp only [factorialCountMoment_def]
  exact Finset.measurable_prod _ fun j _ ↦
    (Measurable.of_discrete (f := fun a : ℕ∞ ↦ (a.toNat.descFactorial #{i | c i = j} : ℝ≥0∞))).comp
      (measurable_count (hB j))

/-- With no indices the factorial count moment is the empty product. -/
@[simp]
theorem factorialCountMoment_of_isEmpty [IsEmpty ι] (ξ : PointMeasure S) (B : κ → Set S)
    (c : ι → κ) : ξ.factorialCountMoment B c = 1 := by
  simp [factorialCountMoment_def]

/-- With a single index the factorial count moment is the count of its window. -/
@[simp]
theorem factorialCountMoment_of_unique [Unique ι] (ξ : PointMeasure S) (B : κ → Set S)
    (c : ι → κ) : ξ.factorialCountMoment B c = (ξ.count (B (c default))).toNat := by
  rw [factorialCountMoment_def, Fintype.prod_eq_single (c default) fun j hj ↦ ?_]
  · have : #{i | c i = c default} = 1 :=
      Finset.card_eq_one.2 ⟨default, by ext i; simp [Unique.eq_default i]⟩
    rw [this, Nat.descFactorial_one]
  · have : #{i | c i = j} = 0 :=
      Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun i _ hi ↦
        hj (hi ▸ congrArg c (Unique.eq_default i))
    rw [this, Nat.descFactorial_zero, Nat.cast_one]

/-- With every index assigned to one window `B j` the factorial count moment is the falling
factorial `ξ(B j)^{(n)}`, where `n` is the number of indices. -/
@[simp]
theorem factorialCountMoment_const (ξ : PointMeasure S) (B : κ → Set S) (j : κ) :
    ξ.factorialCountMoment B (fun _ : ι ↦ j) =
      (ξ.count (B j)).toNat.descFactorial (Fintype.card ι) := by
  rw [factorialCountMoment_def, Fintype.prod_eq_single j fun j' hj' ↦ ?_]
  · simp
  · simp [Ne.symm hj']

/-- With an injective assignment, one index per window, the factorial count moment is the product
of the counts of the windows that receive an index. -/
theorem factorialCountMoment_of_injective (ξ : PointMeasure S) (B : κ → Set S) {c : ι → κ}
    (hc : Function.Injective c) :
    ξ.factorialCountMoment B c = ∏ i, ((ξ.count (B (c i))).toNat : ℝ≥0∞) := by
  rw [factorialCountMoment_def, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image c)),
    Finset.prod_image hc.injOn]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : #{i' | c i' = c i} = 1 := Finset.card_eq_one.2 ⟨i, by ext; simp [hc.eq_iff]⟩
    rw [this, Nat.descFactorial_one]
  · intro j _ hj
    have : #{i | c i = j} = 0 := Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2
      fun i _ hi ↦ hj (hi ▸ Finset.mem_image_of_mem c (Finset.mem_univ i))
    rw [this, Nat.descFactorial_zero, Nat.cast_one]

/-- With a single window, the factorial count moment is the falling factorial of the count of
the window, of order the number of indices. -/
theorem factorialCountMoment_eq_descFactorial [Unique κ] (ξ : PointMeasure S) (B : κ → Set S)
    (c : ι → κ) :
    ξ.factorialCountMoment B c =
      ((ξ.count (B default)).toNat.descFactorial (Fintype.card ι) : ℝ≥0∞) := by
  rw [factorialCountMoment_def, Fintype.prod_unique,
    Finset.filter_true_of_mem fun i _ ↦ Unique.eq_default (c i), Finset.card_univ]

/-- A point of mass larger than one in a relatively compact window makes the second factorial
count moment of the window, with both indices assigned to it, at least one. -/
theorem one_le_factorialCountMoment_of_one_lt_apply_singleton [Unique κ] {ξ : PointMeasure S}
    (B : κ → Set S) (c : Fin 2 → κ) (hBc : IsCompact (closure (B default))) {x : S}
    (hx : x ∈ B default) (h1 : 1 < (ξ : Measure S) {x}) : 1 ≤ ξ.factorialCountMoment B c := by
  rw [factorialCountMoment_eq_descFactorial, Fintype.card_fin]
  have hlt : (1 : ℝ≥0∞) < ((ξ.count (B default)).toNat : ℝ≥0∞) := by
    rw [ξ.natCast_toNat_count hBc, coe_count]
    exact h1.trans_le (measure_mono (singleton_subset_iff.2 hx))
  have h2 : 2 ≤ (ξ.count (B default)).toNat := by exact_mod_cast hlt
  exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)

/-- The factorial count moment vanishes when the disjoint windows together hold fewer points,
counted with multiplicity, than there are indices: some window `B j` then holds fewer points than
the indices assigned to it, and its falling factorial is `0`. -/
theorem factorialCountMoment_eq_zero_of_count_iUnion_lt (ξ : PointMeasure S) {B : κ → Set S}
    (hd : Pairwise (Function.onFun Disjoint B)) (hB : ∀ j, MeasurableSet (B j)) (c : ι → κ)
    (h : ξ.count (⋃ j, B j) < Fintype.card ι) : ξ.factorialCountMoment B c = 0 := by
  by_contra hne
  rw [factorialCountMoment_def, ← ne_eq, Finset.prod_ne_zero_iff] at hne
  have hle (j : κ) : #{i | c i = j} ≤ (ξ.count (B j)).toNat := by
    simpa [Nat.descFactorial_eq_zero_iff_lt] using hne j (Finset.mem_univ j)
  rw [count_iUnion ξ hd hB, tsum_fintype] at h
  refine h.not_ge ?_
  calc (Fintype.card ι : ℕ∞) = ∑ j, (#{i | c i = j} : ℕ∞) := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise fun i _ ↦ Finset.mem_univ (c i)]
        simp only [Nat.cast_sum]
    _ ≤ ∑ j, ξ.count (B j) := Finset.sum_le_sum fun j _ ↦
        (Nat.cast_le.2 (hle j)).trans (ENat.natCast_toNat_le_self _)

end FactorialCountMoment

/-! ### Simple point measures -/

/-- A point measure is simple when no point has multiplicity larger than one. -/
def IsSimple (ξ : PointMeasure S) : Prop := ∀ x, (ξ : Measure S) {x} ≤ 1

theorem isSimple_def {ξ : PointMeasure S} : ξ.IsSimple ↔ ∀ x, (ξ : Measure S) {x} ≤ 1 :=
  Iff.rfl

theorem isSimple_iff_count_singleton_le_one {ξ : PointMeasure S} :
    ξ.IsSimple ↔ ∀ x, ξ.count {x} ≤ 1 := by
  simp only [isSimple_def, ← ENat.toENNReal_le, coe_count, ENat.toENNReal_one]

@[simp]
theorem isSimple_zero : (0 : PointMeasure S).IsSimple := fun _ ↦ by simp

@[simp]
theorem isSimple_dirac (x : S) : (PointMeasure.dirac x).IsSimple := fun _ ↦ by
  simpa using prob_le_one (μ := Measure.dirac x)

/-- With measurable singletons, two points form a simple point measure exactly when they are
distinct. -/
@[simp]
theorem isSimple_dirac_add_dirac_iff [MeasurableSingletonClass S] {a b : S} :
    (PointMeasure.dirac a + PointMeasure.dirac b).IsSimple ↔ a ≠ b := by
  classical
  simp only [isSimple_def, toMeasure_add, toMeasure_dirac, add_apply, Measure.dirac_apply,
    indicator_apply, mem_singleton_iff, Pi.one_apply]
  refine ⟨fun h hab ↦ ?_, fun hab x ↦ ?_⟩
  · have := h a
    simp only [hab, ite_true] at this
    exact absurd this (by norm_num)
  · by_cases ha : a = x <;> by_cases hb : b = x <;> simp_all

/-! ### Atomic decomposition -/

/-- Every point measure on a nonempty standard Borel space with a σ-compact topology is the sum
`∑_{n < κ} δ_{x n}` of the Dirac measures at the first `κ` terms of a sequence, for some
`κ : ℕ∞`. Repeated points carry their multiplicity. -/
theorem exists_eq_sum_dirac [Nonempty S] [StandardBorelSpace S] [SigmaCompactSpace S]
    (ξ : PointMeasure S) :
    ∃ (κ : ℕ∞) (x : ℕ → S),
      (ξ : Measure S) =
        Measure.sum fun n : ℕ ↦ if (n : ℕ∞) < κ then Measure.dirac (x n) else 0 :=
  ξ.isIntegerValued.exists_eq_sum_ite_dirac

/-- Every σ-finite point measure on a standard Borel space is a sum of Dirac masses indexed by
the naturals below its total count. The index type is empty for count zero and contains every
natural number for infinite count. -/
theorem exists_eq_sum_dirac_lt_count_univ [StandardBorelSpace S] (ξ : PointMeasure S)
    [SigmaFinite (ξ : Measure S)] :
    ∃ x : {n : ℕ // (n : ℕ∞) < ξ.count univ} → S,
      (ξ : Measure S) = Measure.sum fun i ↦ Measure.dirac (x i) :=
  ξ.isIntegerValued.exists_eq_sum_dirac_lt_floor

/-- For measurable singletons, in a window with compact closure, such as a bounded window of a
proper space, the local configuration of a point measure consists of the points of the window of
positive mass. -/
theorem mem_localConfig [MeasurableSingletonClass S] (ξ : PointMeasure S) {Δ : Set S}
    (hΔ : IsCompact (closure Δ)) {a : S} :
    a ∈ (ξ : Measure S).localConfig Δ ↔ a ∈ Δ ∧ (ξ : Measure S) {a} ≠ 0 :=
  ξ.isIntegerValued.mem_localConfig
    (by rw [← coe_count]; exact ENat.toENNReal_ne_top.2 (ξ.count_lt_top hΔ).ne)

end PointMeasure

namespace MarkedPointMeasure

/-- The underlying measure on `S × E` of a marked point measure. -/
@[coe] def toMeasure : MarkedPointMeasure S E → Measure (S × E) := Subtype.val

instance : CoeOut (MarkedPointMeasure S E) (Measure (S × E)) := ⟨toMeasure⟩

instance (ξ : MarkedPointMeasure S E) : IsFiniteMeasureOnCompacts (ξ : Measure (S × E)).fst :=
  ξ.property.1

/-- The underlying measure of a marked point measure is integer-valued. -/
theorem isIntegerValued (ξ : MarkedPointMeasure S E) :
    (ξ : Measure (S × E)).IsIntegerValued :=
  ξ.property.2

/-- An integer-valued measure on `S × E` whose projection to `S` is finite on compact sets, as a
marked point measure. -/
def mk (μ : Measure (S × E)) [IsFiniteMeasureOnCompacts μ.fst] (hμ : μ.IsIntegerValued) :
    MarkedPointMeasure S E :=
  ⟨μ, ‹_›, hμ⟩

@[simp, norm_cast]
theorem toMeasure_mk (μ : Measure (S × E)) [IsFiniteMeasureOnCompacts μ.fst]
    (hμ : μ.IsIntegerValued) : (mk μ hμ : Measure (S × E)) = μ := (rfl)

@[simp]
theorem mk_toMeasure (ξ : MarkedPointMeasure S E) :
    mk (ξ : Measure (S × E)) ξ.isIntegerValued = ξ := (rfl)

theorem toMeasure_injective :
    Function.Injective (toMeasure : MarkedPointMeasure S E → Measure (S × E)) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem toMeasure_inj {ξ η : MarkedPointMeasure S E} : (ξ : Measure (S × E)) = η ↔ ξ = η :=
  toMeasure_injective.eq_iff

@[ext]
theorem ext {ξ η : MarkedPointMeasure S E} (h : (ξ : Measure (S × E)) = η) : ξ = η :=
  toMeasure_injective h

/-- A marked point measure as a marked locally finite measure. -/
@[coe] def toMarkedLocallyFinite (ξ : MarkedPointMeasure S E) : MarkedLocallyFiniteMeasure S E :=
  MarkedLocallyFiniteMeasure.mk (ξ : Measure (S × E))

instance : Coe (MarkedPointMeasure S E) (MarkedLocallyFiniteMeasure S E) :=
  ⟨toMarkedLocallyFinite⟩

@[simp, norm_cast]
theorem toMeasure_toMarkedLocallyFinite (ξ : MarkedPointMeasure S E) :
    (ξ.toMarkedLocallyFinite : Measure (S × E)) = ξ :=
  MarkedLocallyFiniteMeasure.toMeasure_mk _

/-- A marked point measure is σ-finite when its ground space is σ-compact. -/
instance [SigmaCompactSpace S] (ξ : MarkedPointMeasure S E) :
    SigmaFinite (ξ : Measure (S × E)) := by
  rw [← ξ.toMeasure_toMarkedLocallyFinite]
  infer_instance

theorem toMarkedLocallyFinite_injective :
    Function.Injective
      (toMarkedLocallyFinite : MarkedPointMeasure S E → MarkedLocallyFiniteMeasure S E) :=
  fun _ _ h ↦ ext (by simpa using congrArg MarkedLocallyFiniteMeasure.toMeasure h)

@[simp, norm_cast]
theorem toMarkedLocallyFinite_inj {ξ η : MarkedPointMeasure S E} :
    ξ.toMarkedLocallyFinite = η.toMarkedLocallyFinite ↔ ξ = η :=
  toMarkedLocallyFinite_injective.eq_iff

instance : Zero (MarkedPointMeasure S E) :=
  ⟨⟨0, by rw [Measure.fst_zero]; infer_instance, Measure.isIntegerValued_zero⟩⟩

instance : Add (MarkedPointMeasure S E) :=
  ⟨fun ξ η ↦ ⟨(ξ : Measure (S × E)) + η, by rw [Measure.fst_add]; infer_instance,
    ξ.isIntegerValued.add η.isIntegerValued⟩⟩

instance : SMul ℕ (MarkedPointMeasure S E) :=
  ⟨fun n ξ ↦ ⟨n • (ξ : Measure (S × E)), by rw [Measure.fst_smul]; infer_instance,
    ξ.isIntegerValued.nsmul n⟩⟩

@[simp, norm_cast]
theorem toMeasure_zero : ((0 : MarkedPointMeasure S E) : Measure (S × E)) = 0 := (rfl)

@[simp, norm_cast]
theorem toMeasure_add (ξ η : MarkedPointMeasure S E) :
    ((ξ + η : MarkedPointMeasure S E) : Measure (S × E)) = ξ + η := (rfl)

@[simp, norm_cast]
theorem toMeasure_nsmul (n : ℕ) (ξ : MarkedPointMeasure S E) :
    ((n • ξ : MarkedPointMeasure S E) : Measure (S × E)) = n • (ξ : Measure (S × E)) := (rfl)

/-- Marked point measures form an additive commutative monoid under superposition. -/
instance : AddCommMonoid (MarkedPointMeasure S E) :=
  toMeasure_injective.addCommMonoid _ toMeasure_zero toMeasure_add fun _ _ ↦ toMeasure_nsmul _ _

@[simp, norm_cast]
theorem toMarkedLocallyFinite_zero : (0 : MarkedPointMeasure S E).toMarkedLocallyFinite = 0 :=
  MarkedLocallyFiniteMeasure.ext (by simp)

@[simp, norm_cast]
theorem toMarkedLocallyFinite_add (ξ η : MarkedPointMeasure S E) :
    (ξ + η).toMarkedLocallyFinite = ξ.toMarkedLocallyFinite + η.toMarkedLocallyFinite :=
  MarkedLocallyFiniteMeasure.ext (by simp)

@[simp, norm_cast]
theorem toMarkedLocallyFinite_nsmul (n : ℕ) (ξ : MarkedPointMeasure S E) :
    (n • ξ).toMarkedLocallyFinite = n • ξ.toMarkedLocallyFinite :=
  MarkedLocallyFiniteMeasure.ext (by simp)

/-- The ground point measure of a marked point measure: its projection to `S`, which forgets
the marks. -/
def ground (ξ : MarkedPointMeasure S E) : PointMeasure S :=
  PointMeasure.mk (ξ : Measure (S × E)).fst ξ.isIntegerValued.map

@[simp]
theorem toMeasure_ground (ξ : MarkedPointMeasure S E) :
    (ξ.ground : Measure S) = (ξ : Measure (S × E)).fst := (rfl)

@[simp]
theorem toLocallyFinite_ground (ξ : MarkedPointMeasure S E) :
    ξ.ground.toLocallyFinite = ξ.toMarkedLocallyFinite.ground :=
  LocallyFiniteMeasure.ext (by simp)

/-- The ground measure of a measurable set is the mass of the cylinder over it. -/
theorem ground_apply (ξ : MarkedPointMeasure S E) {A : Set S} (hA : MeasurableSet A) :
    (ξ.ground : Measure S) A = (ξ : Measure (S × E)) (A ×ˢ univ) := by
  simpa only [← toLocallyFinite_ground, PointMeasure.toMeasure_toLocallyFinite,
    toMeasure_toMarkedLocallyFinite] using ξ.toMarkedLocallyFinite.ground_apply hA

/-- The ground count of a measurable set is the mass of the cylinder over it. -/
theorem coe_count_ground (ξ : MarkedPointMeasure S E) {A : Set S} (hA : MeasurableSet A) :
    (ξ.ground.count A : ℝ≥0∞) = (ξ : Measure (S × E)) (A ×ˢ univ) := by
  rw [PointMeasure.coe_count, ground_apply ξ hA]

@[simp]
theorem ground_zero : (0 : MarkedPointMeasure S E).ground = 0 :=
  PointMeasure.ext (by simp)

@[simp]
theorem ground_add (ξ η : MarkedPointMeasure S E) : (ξ + η).ground = ξ.ground + η.ground :=
  PointMeasure.ext (by simp)

@[simp]
theorem ground_nsmul (n : ℕ) (ξ : MarkedPointMeasure S E) : (n • ξ).ground = n • ξ.ground :=
  PointMeasure.ext (by simp)

/-! ### Measurable structure -/

/-- Marked point measures inherit their measurable structure from measure evaluation. -/
instance : MeasurableSpace (MarkedPointMeasure S E) :=
  MeasurableSpace.comap toMeasure inferInstance

/-- Measurability of a family of marked point measures is tested on its underlying measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → MarkedPointMeasure S E} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure (S × E)) :=
  measurable_comap_iff

/-- Forgetting the marked point measure structure is measurable. -/
@[fun_prop]
theorem measurable_toMeasure :
    Measurable (fun ξ : MarkedPointMeasure S E ↦ (ξ : Measure (S × E))) :=
  comap_measurable _

/-- Viewing a marked point measure as a marked locally finite measure is measurable. -/
@[fun_prop]
theorem measurable_toMarkedLocallyFinite :
    Measurable (toMarkedLocallyFinite (S := S) (E := E)) :=
  MarkedLocallyFiniteMeasure.measurable_iff.2 <| by
    simpa only [toMeasure_toMarkedLocallyFinite] using measurable_toMeasure

end MarkedPointMeasure

end TauCeti
