/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Measure.AEMeasurable
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Dirac measures: cumulative masses, pushforwards, additive rigidity and finite convex combinations

When singletons are measurable, the cumulative mass of a Dirac measure on a preorder is the
indicator of the upper set of its atom.

A Dirac measure is also rigid under addition: if two measures sum to a Dirac mass, each is a
multiple of that same Dirac mass. This identifies the atomic extreme rays in cones represented
by positive measures.

Finally, a probability measure carried by a finite set is a convex combination of the Dirac measures
at its points, with nonnegative real weights summing to `1`. Conversely, such a combination is a
probability measure, and it is carried by the finite set when singletons are measurable. A real
weight `f` on a finite set `S` which is nonnegative on `S` with positive sum gives such a
combination, the finite Boltzmann measure, with Dirac coefficients `f ω / Σ_{ω' ∈ S} f ω'`.

## Main definitions

* `TauCeti.IsDegenerate` — a measure is degenerate when it is a point mass.
* `TauCeti.finiteBoltzmannMeasure` — the combination of the Dirac measures at the points of a
  finite set whose coefficients are the ratios of a real weight to its sum over the set, with
  negative ratios truncated to `0`.

## Main results

* `TauCeti.IsDegenerate.map` — every pushforward of a degenerate measure is degenerate.
* `MeasureTheory.Measure.not_isDegenerate_of_nullSingletonClass` — a measure without atoms is not
  degenerate.
* `TauCeti.lintegral_ofReal_sub_sq_eq_zero_iff` — a probability measure on `ℝ` has zero second
  moment about `c` exactly when it is the Dirac measure at `c`.
* `MeasureTheory.StronglyMeasurable.integrable_sum_dirac` — summability of weighted norms
  implies integrability against an arbitrarily indexed sum of finite Dirac masses.
* `MeasureTheory.Measure.dirac_real_Iic` — the cumulative mass of a Dirac measure on a preorder
  whose singletons are measurable.
* `MeasureTheory.Measure.pure_le_ae_dirac` — a property holding almost everywhere for a Dirac
  measure holds at its atom, with no measurability assumption.
* `MeasureTheory.Measure.dirac_eq_dirac_iff_inseparable` — two points have equal Borel Dirac
  measures exactly when they are topologically inseparable.
* `MeasureTheory.Measure.dirac_le_iff_one_le_apply_singleton` — a measure dominates a unit point
  mass exactly when it gives the point mass at least one.
* `MeasureTheory.Measure.support_dirac`,
  `MeasureTheory.Measure.support_dirac_of_measurableSingletonClass` — the topological support of a
  Dirac measure, when open sets or when singletons are measurable.
* `MeasureTheory.Measure.isCompact_support_dirac` — in an R₁ space whose open sets are
  measurable, a Dirac measure has compact support.
* `MeasureTheory.Measure.exists_eq_sum_smul_dirac` — every measure on a countable type is a
  weighted sum of Dirac masses.
* `MeasureTheory.Measure.mem_support_sum_smul_dirac`,
  `MeasureTheory.Measure.support_sum_smul_dirac_subset` — in a weighted sum of Dirac masses
  over any index type, a point of nonzero weight lies in the support, and, when open sets are
  measurable, the support lies in the closure of the set of the points.
* `MeasureTheory.Measure.support_sum_smul_dirac`,
  `MeasureTheory.Measure.support_sum_subtype_smul_dirac` — with nonzero weights and
  measurable open sets, the support is the closure of the set of the points.
* `MeasureTheory.Measure.support_finset_sum_smul_dirac` — in a T1 space with measurable
  singletons, a finite sum of Dirac masses with nonzero weights has as support its finite set of
  points.
* `TauCeti.MeasureTheory.measurePreserving_const_dirac` — a constant map out of a probability
  space onto a point `b` is measure preserving onto `Measure.dirac b`.
* `MeasureTheory.Measure.eq_smul_dirac_of_forall_notMem` — a measure vanishing on measurable sets
  avoiding a point is a multiple of its Dirac measure.
* `MeasureTheory.Measure.eq_dirac_of_measure_singleton_eq_one` — a measure of total mass `0` or
  `1` giving full mass to a point is the Dirac measure at that point;
  `MeasureTheory.Measure.eq_dirac_of_measureReal_singleton_eq_one` is the form for the real mass.
* `MeasureTheory.Measure.eq_dirac_of_measure_Iio_eq_zero_of_measure_Ioi_eq_zero` — a probability
  measure on a linear order that gives no mass to either side of a point is the Dirac measure at
  that point.
* `MeasureTheory.Measure.exists_lt_measure_Iic_pos_measure_Ici_pos` — a non-Dirac probability
  measure on a hereditarily Lindelöf linear order with closed order intervals gives positive mass
  to `Iic a` and `Ici b` for some `a < b`.
* `MeasureTheory.Measure.eq_dirac_of_subsingleton` — a probability measure on a subsingleton
  space is the Dirac measure at any point.
* `MeasureTheory.Measure.ext_of_measurableSpace_eq_bot` — for the trivial σ-algebra, any two
  measures with the same total mass are equal; in particular every probability measure is the
  Dirac measure at any point.
* `TauCeti.eventuallyEmptyOrUniv_ae_dirac` — every null-measurable set is almost empty or almost
  everything for a Dirac measure.
* `TauCeti.exists_eq_sum_smul_dirac_of_ae_mem_finset` — a probability measure carried by a
  finite set is a convex combination of the Dirac measures at its points.
* `TauCeti.isProbabilityMeasure_sum_smul_dirac` — conversely, a convex combination of Dirac
  measures is a probability measure.
* `TauCeti.finsetSum_smul_dirac_apply` — such a combination `∑ i ∈ s, cᵢ δ_{xᵢ}` with `ℝ≥0`
  weights gives a measurable set the total weight of the atoms it contains, with no measurable
  singletons.
* `Finset.sum_dirac_apply_eq_card_filter` — the counting measure `∑ x ∈ S, δₓ` of a finite set
  `S` gives each set the number of points of `S` in it, when singletons are measurable.
* `TauCeti.finsetSum_smul_dirac_absolutelyContinuous` — such a combination is absolutely
  continuous with respect to every measure giving each of its atoms nonzero mass.
* `TauCeti.eq_smul_dirac_and_eq_smul_dirac_of_add_eq_dirac` — summands of a Dirac measure are
  supported at the same point.
* `TauCeti.isProbabilityMeasure_natWeights`, `Finset.natWeights_compl_eq_zero` — the normalised
  measure `(∑ m)⁻¹ • ∑ m x • δₓ` with natural multiplicities `m` on a finite set `S` is a
  probability measure when `0 < ∑ m`, and it is carried by `S` when singletons are measurable.
* `TauCeti.exists_finset_prod_natWeights_eq` — such a measure on values of a family `u` is indexed
  by a finite set of pairs `(i, k)`, `k` being the multiplicity of the value `u i`.
* `TauCeti.finiteBoltzmannMeasure_const`, `TauCeti.finiteBoltzmannMeasure_const_eq_uniformOn` —
  for a nonzero constant weight the finite Boltzmann measure is the normalised sum of the Dirac
  measures at the points of `S`, which is the uniform measure on `S` when singletons are measurable.
* `TauCeti.finiteBoltzmannMeasure_const_mul` — scaling the weight by a nonzero constant does not
  change the finite Boltzmann measure.
* `TauCeti.finiteBoltzmannMeasure_real_apply` — for a nonnegative weight, the real mass of a set
  is its share of the total weight, when singletons are measurable.
* `TauCeti.map_finiteBoltzmannMeasure_of_bijOn` — a measurable map carrying `S` bijectively onto
  `T` and the weight on `S` to the weight on `T` carries one finite Boltzmann measure to the other.
* `TauCeti.isProbabilityMeasure_finiteBoltzmannMeasure`,
  `TauCeti.finiteBoltzmannMeasure_singleton`, `TauCeti.finiteBoltzmannMeasure_compl_eq_zero` —
  for a weight nonnegative on `S` with positive sum the finite Boltzmann measure is a probability
  measure. When singletons are measurable, it gives `ω ∈ S` the mass
  `ENNReal.ofReal (f ω / Σ_{ω' ∈ S} f ω')` and is carried by `S`.
* `TauCeti.isFiniteMeasure_finiteBoltzmannMeasure` — every finite Boltzmann measure is finite.
* `Multiset.measure_apply_sum_map_dirac` — when singletons are measurable, the mass of a
  set counts the multiset entries it contains, with multiplicity.
* `Multiset.measureReal_univ_sum_map_dirac`, `Multiset.sum_map_dirac_apply_eq_zero` — the
  counting measure `∑_{x ∈ s} δₓ` of a multiset `s` is finite, has mass `card s` and vanishes on
  measurable sets avoiding `s`.
* `Multiset.pure_le_ae_sum_map_dirac` — each point of `s` is an atom of that counting measure:
  almost-everywhere properties hold there.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

/-- The weighted point mass `M δ_a` has finite moments. -/
theorem TauCeti.integrable_pow_smul_dirac (M : ℝ≥0) (a : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) ((M : ℝ≥0∞) • Measure.dirac a) :=
  (integrable_dirac eNorm_lt_top).smul_measure ENNReal.coe_ne_top

/-- A strongly measurable function is integrable against an arbitrarily indexed sum of finite
Dirac masses when its weighted norms are summable. -/
theorem MeasureTheory.StronglyMeasurable.integrable_sum_dirac {ι X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {f : X → E} (hf : StronglyMeasurable f)
    {x : ι → X} {c : ι → ℝ≥0∞} (hc : ∀ i, c i ≠ ∞)
    (h : Summable fun i ↦ (c i).toReal * ‖f (x i)‖) :
    Integrable f (Measure.sum fun i ↦ c i • Measure.dirac (x i)) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ hf.eNorm]
  simpa only [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hc _), ofReal_norm,
    smul_eq_mul]
    using h.tsum_ofReal_lt_top

namespace MeasureTheory.Measure

open Set

/-- When singletons are measurable, the cumulative mass of a Dirac measure is the indicator of the
upper set of its atom. -/
theorem dirac_real_Iic {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Preorder α]
    (a b : α) [Decidable (a ≤ b)] :
    (Measure.dirac a).real (Iic b) = if a ≤ b then 1 else 0 := by
  by_cases h : a ≤ b <;> simp [Measure.dirac_real_apply, Set.indicator, h]

variable {X : Type*} [MeasurableSpace X]

/-- The atom of a Dirac measure is never null: a property holding `Measure.dirac x`-almost
everywhere holds at `x`. No measurability assumption on the property or on `{x}` is needed. -/
theorem pure_le_ae_dirac (x : X) : pure x ≤ ae (dirac x) := fun _ hs ↦
  Filter.mem_pure.2 <| by_contra fun hx ↦
    one_ne_zero ((dirac_apply_of_mem (mem_compl hx)).symm.trans (mem_ae_iff.1 hs))

/-- Two points have equal Borel Dirac measures exactly when they are topologically inseparable:
Borel measurable sets separate points no better than open sets do. -/
theorem dirac_eq_dirac_iff_inseparable [TopologicalSpace X] [BorelSpace X] {x y : X} :
    dirac x = dirac y ↔ Inseparable x y :=
  dirac_eq_dirac_iff_forall_mem_iff_mem.trans
    ⟨fun h ↦ inseparable_iff_forall_isOpen.2 fun _ hs ↦ h _ hs.measurableSet,
      fun h _ hs ↦ h.mem_measurableSet_iff hs⟩

/-- A measure dominates a unit point mass exactly when its mass at that point is at least one. -/
@[simp]
theorem dirac_le_iff_one_le_apply_singleton (μ : Measure X) (x : X) :
    dirac x ≤ μ ↔ 1 ≤ μ {x} := by
  refine ⟨fun h ↦ by simpa only [dirac_apply_of_mem (mem_singleton x)] using h {x},
    fun hx ↦ le_iff.2 fun A hA ↦ ?_⟩
  rw [dirac_apply' _ hA]
  exact indicator_apply_le' (fun hxA ↦ hx.trans (measure_mono (singleton_subset_iff.2 hxA)))
    fun _ ↦ zero_le

/-- When open sets are measurable, the topological support of a Dirac measure is the closure of its
singleton atom. -/
@[simp]
theorem support_dirac [TopologicalSpace X] [OpensMeasurableSpace X] (a : X) :
    (dirac a).support = closure {a} := by
  ext x
  rw [support_eq_forall_isOpen, mem_ofPred_eq, ← specializes_iff_mem_closure,
    specializes_iff_forall_open]
  -- An open set has positive Dirac mass exactly when it contains the atom.
  refine forall_congr' fun U ↦ imp.swap.trans <| forall_congr' fun hU ↦
    imp_congr_right fun _ ↦ ?_
  rw [pos_iff_ne_zero, Ne, dirac_eq_zero_iff_notMem hU.measurableSet, not_not]

/-- When singletons are measurable, the topological support of a Dirac measure is the closure of its
singleton atom, even if some open sets are not measurable; compare `support_dirac`. In a T₁ space
the closure is the singleton itself. -/
theorem support_dirac_of_measurableSingletonClass [TopologicalSpace X] [MeasurableSingletonClass X]
    (a : X) : (dirac a).support = closure {a} := by
  refine (support_subset_of_isClosed isClosed_closure ?_).antisymm
    (closure_minimal (singleton_subset_iff.2 ?_) isClosed_support)
  · simp [ae_dirac_eq, subset_closure (mem_singleton a)]
  · refine (mem_support_iff_forall a).2 fun U hU ↦ ?_
    simp [dirac_apply_of_mem (mem_of_mem_nhds hU)]

/-- In an R₁ space whose open sets are measurable, a Dirac measure has compact support. -/
theorem isCompact_support_dirac [TopologicalSpace X] [R1Space X] [OpensMeasurableSpace X] (a : X) :
    IsCompact (dirac a).support := by
  rw [support_dirac]
  exact isCompact_singleton.closure

/-- A measure vanishing on every measurable set avoiding `x` is its total mass times the
Dirac measure at `x`. No measurability assumption on `{x}` is needed. -/
theorem eq_smul_dirac_of_forall_notMem (κ : Measure X) (x : X)
    (hk : ∀ s, MeasurableSet s → x ∉ s → κ s = 0) :
    κ = κ univ • dirac x := by
  ext s hs
  by_cases hx : x ∈ s
  · -- `κ` gives the complement of `s` no mass, so `κ s` is the total mass.
    simpa [dirac_apply' _ hs, hx] using
      measure_of_measure_compl_eq_zero (hk sᶜ hs.compl (notMem_compl_iff.2 hx))
  · simpa [dirac_apply' _ hs, hx] using hk s hs hx

/-- A measure of total mass `0` or `1` giving full mass to a point is the Dirac measure at that
point; the full mass at the point rules out the zero measure. No measurability assumption on the
singleton is needed. -/
theorem eq_dirac_of_measure_singleton_eq_one {μ : Measure X} [IsZeroOrProbabilityMeasure μ]
    {x : X} (h : μ {x} = 1) : μ = dirac x := by
  have : IsProbabilityMeasure μ :=
    ⟨le_antisymm prob_le_one (h.symm.le.trans (measure_mono (subset_univ _)))⟩
  exact (eq_of_le_of_isProbabilityMeasure ((dirac_le_iff_one_le_apply_singleton μ x).2 h.ge)).symm

/-- A measure of total mass `0` or `1` giving real mass `1` to a point is the Dirac measure at that
point. No measurability assumption on the singleton is needed. -/
theorem eq_dirac_of_measureReal_singleton_eq_one {μ : Measure X} [IsZeroOrProbabilityMeasure μ]
    {x : X} (h : μ.real {x} = 1) : μ = dirac x :=
  eq_dirac_of_measure_singleton_eq_one <| by rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h

/-- A probability measure on a linear order that gives no mass to the points below `a` and none to
the points above `a` is the Dirac measure at `a`. No measurability assumption on the order is
needed. -/
theorem eq_dirac_of_measure_Iio_eq_zero_of_measure_Ioi_eq_zero [LinearOrder X] {μ : Measure X}
    [IsProbabilityMeasure μ] {a : X} (hlt : μ (Iio a) = 0) (hgt : μ (Ioi a) = 0) :
    μ = dirac a := by
  apply eq_dirac_of_measure_singleton_eq_one
  have hcompl : μ {a}ᶜ = 0 := by
    rw [← Iio_union_Ioi]
    exact measure_union_null hlt hgt
  rw [measure_of_measure_compl_eq_zero hcompl, measure_univ]

/-- A non-Dirac probability measure on a hereditarily Lindelöf linear order with closed order
intervals separates its mass across two strictly ordered cutoffs: there exist `a < b` with
`0 < μ (Iic a)` and `0 < μ (Ici b)`. -/
theorem exists_lt_measure_Iic_pos_measure_Ici_pos [LinearOrder X] [TopologicalSpace X]
    [OrderClosedTopology X] [HereditarilyLindelofSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : ∀ c : X, μ ≠ dirac c) :
    ∃ a b : X, a < b ∧ 0 < μ (Iic a) ∧ 0 < μ (Ici b) := by
  obtain ⟨x, hx⟩ := nonempty_support (IsProbabilityMeasure.ne_zero μ)
  rcases eq_singleton_or_nontrivial hx with h | h
  · exfalso
    have hcompl : μ {x}ᶜ = 0 := h ▸ measure_compl_support
    exact hμ x (eq_dirac_of_measure_singleton_eq_one
      (by rw [measure_of_measure_compl_eq_zero hcompl, measure_univ]))
  obtain ⟨u, hu, v, hv, huv⟩ := h.exists_lt
  obtain ⟨a, hav, ha⟩ : ∃ a < v, Iic a ∈ 𝓝 u := by
    by_cases h : ∃ a, u < a ∧ a < v
    · obtain ⟨a, hua, hav⟩ := h
      exact ⟨a, hav, Iic_mem_nhds hua⟩
    · exact ⟨u, huv, Filter.mem_of_superset (Iio_mem_nhds huv)
        fun t ht ↦ le_of_not_gt fun hut ↦ h ⟨t, hut, ht⟩⟩
  obtain ⟨b, hab, hb⟩ : ∃ b, a < b ∧ Ici b ∈ 𝓝 v := by
    by_cases h : ∃ b, a < b ∧ b < v
    · obtain ⟨b, hab, hbv⟩ := h
      exact ⟨b, hab, Ici_mem_nhds hbv⟩
    · exact ⟨v, hav, Filter.mem_of_superset (Ioi_mem_nhds hav)
        fun t ht ↦ le_of_not_gt fun htv ↦ h ⟨t, ht, htv⟩⟩
  exact ⟨a, b, hab, (mem_support_iff_forall u).mp hu _ ha, (mem_support_iff_forall v).mp hv _ hb⟩

/-- A probability measure on a subsingleton space is the Dirac measure at any point. -/
theorem eq_dirac_of_subsingleton [Subsingleton X] (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) : μ = dirac x := by
  apply eq_dirac_of_measure_singleton_eq_one
  have hx : ({x} : Set X) = univ :=
    eq_univ_of_forall fun y ↦ mem_singleton_iff.mpr (Subsingleton.elim y x)
  rw [hx, measure_univ]

/-- Every measure on a countable type is a weighted sum of the Dirac masses at its points. The
points need not be measurable; if they are, `MeasureTheory.Measure.sum_smul_dirac` gives the
weights. -/
theorem exists_eq_sum_smul_dirac [Countable X] (μ : Measure X) :
    ∃ c : X → ℝ≥0∞, μ = .sum fun x ↦ c x • dirac x := by
  obtain ⟨s, hs⟩ := exists_sum_smul_dirac μ
  refine ⟨s.indicator fun x ↦ μ (measurableAtom x), hs.trans (ext fun A hA ↦ ?_)⟩
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA,
    tsum_subtype s fun x ↦ (μ (measurableAtom x) • dirac x) A]
  exact tsum_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- For the trivial σ-algebra, any two measures with the same total mass are equal. In particular
every probability measure is the Dirac measure at any point. -/
theorem ext_of_measurableSpace_eq_bot (hm : ‹MeasurableSpace X› = ⊥) {μ ν : Measure X}
    (h : μ univ = ν univ) : μ = ν :=
  ext fun s hs ↦ by
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hm ▸ hs) with rfl | rfl
    · simp
    · exact h

section SumDirac

variable {ι : Type*} [TopologicalSpace X]

/-- In a weighted sum of Dirac masses, every point of nonzero weight lies in the support. -/
theorem mem_support_sum_smul_dirac (x : ι → X) {c : ι → ℝ≥0∞} {i : ι} (hi : c i ≠ 0) :
    x i ∈ (sum fun j ↦ c j • dirac (x j)).support := by
  apply support_mono (le_sum (fun j ↦ c j • dirac (x j)) i)
  refine (mem_support_iff_forall _).2 fun U hU ↦ ?_
  rw [smul_apply, dirac_apply_of_mem (mem_of_mem_nhds hU), smul_eq_mul, mul_one]
  exact pos_iff_ne_zero.2 hi

/-- When open sets are measurable, the support of a weighted sum of Dirac masses lies in the closure
of the set of its points. -/
theorem support_sum_smul_dirac_subset [OpensMeasurableSpace X] (x : ι → X) (c : ι → ℝ≥0∞) :
    (sum fun j ↦ c j • dirac (x j)).support ⊆ closure (range x) := by
  apply support_subset_of_isClosed isClosed_closure
  rw [mem_ae_iff, Measure.sum_apply _ isClosed_closure.isOpen_compl.measurableSet]
  refine tsum_eq_zero_iff.2 fun j ↦ ?_
  rw [smul_apply, dirac_apply' _ isClosed_closure.isOpen_compl.measurableSet,
    indicator_of_notMem (notMem_compl_iff.2 (subset_closure (mem_range_self j))), smul_zero]

/-- When open sets are measurable, a weighted sum of Dirac masses with nonzero weights has as
support the closure of the set of its points. -/
theorem support_sum_smul_dirac [OpensMeasurableSpace X] (x : ι → X) {c : ι → ℝ≥0∞}
    (hc : ∀ i, c i ≠ 0) :
    (sum fun j ↦ c j • dirac (x j)).support = closure (range x) :=
  (support_sum_smul_dirac_subset x c).antisymm <| isClosed_support.closure_subset_iff.2 <|
    range_subset_iff.2 fun i ↦ mem_support_sum_smul_dirac x (hc i)

/-- The sum of the Dirac masses at the points of a set `S`, weighted by a function that does not
vanish on `S`, has as support the closure of `S`, when open sets are measurable. In particular, in
a T1 space a finite set `S` is closed, so the support is `S` itself. -/
theorem support_sum_subtype_smul_dirac [OpensMeasurableSpace X] {S : Set X} {w : X → ℝ≥0∞}
    (hw : ∀ x ∈ S, w x ≠ 0) :
    (sum fun x : S ↦ w x • dirac (x : X)).support = closure S := by
  rw [support_sum_smul_dirac _ (fun x : S ↦ hw x x.property), Subtype.range_coe]

/-- In a T1 space with measurable singletons, the sum of the Dirac masses at the points of a finite
set `s`, weighted by a function that does not vanish on `s`, has support `s`. -/
theorem support_finset_sum_smul_dirac [T1Space X] [MeasurableSingletonClass X] (s : Finset X)
    {w : X → ℝ≥0∞} (hw : ∀ x ∈ s, w x ≠ 0) :
    (∑ x ∈ s, w x • dirac x).support = s := by
  rw [support_finset_sum]
  refine (iUnion₂_congr fun x hx ↦ ?_).trans (biUnion_of_singleton (s : Set X))
  rw [support_smul_measure _ _ (hw x hx), support_dirac_of_measurableSingletonClass,
    closure_singleton]

end SumDirac

end MeasureTheory.Measure

namespace TauCeti

section Degenerate

variable {α : Type*} [MeasurableSpace α]

/-- A measure is degenerate when it is a point mass. -/
def IsDegenerate (μ : Measure α) : Prop := ∃ c : α, μ = Measure.dirac c

/-- The defining property of a degenerate measure. -/
theorem isDegenerate_iff {μ : Measure α} : IsDegenerate μ ↔ ∃ c : α, μ = Measure.dirac c :=
  Iff.rfl

/-- A Dirac measure is degenerate. -/
@[simp]
theorem isDegenerate_dirac (c : α) : IsDegenerate (Measure.dirac c) :=
  ⟨c, rfl⟩

/-- The pushforward of a degenerate measure along any map is degenerate. For a map which is not
almost everywhere measurable this holds by Mathlib's convention for `Measure.map`. -/
theorem IsDegenerate.map {β : Type*} [MeasurableSpace β] {μ : Measure α} (h : IsDegenerate μ)
    (f : α → β) : IsDegenerate (μ.map f) := by
  obtain ⟨c, rfl⟩ := h
  by_cases hd : ∃ b : β, (Measure.dirac c).map f = Measure.dirac b
  · exact hd
  · exact ⟨f c, Measure.map_dirac₀ (Measure.aemeasurable_of_forall_map_ne_dirac (not_exists.1 hd))⟩

/-- A measure that gives mass `0` to every point is not a point mass. -/
theorem _root_.MeasureTheory.Measure.not_isDegenerate_of_nullSingletonClass (μ : Measure α)
    [NullSingletonClass μ] : ¬ IsDegenerate μ := by
  rintro ⟨c, rfl⟩
  exact not_nullSingletonClass_dirac c ‹_›

/-- A probability measure on `ℝ` has zero second moment about `c` exactly when it is the Dirac
measure at `c`. -/
theorem lintegral_ofReal_sub_sq_eq_zero_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ} :
    ∫⁻ y, ENNReal.ofReal ((y - c) ^ 2) ∂μ = 0 ↔ μ = Measure.dirac c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [lintegral_eq_zero_iff (by fun_prop)] at h
  have hc : μ {c}ᶜ = 0 := by
    rw [← mem_ae_iff]
    filter_upwards [h] with y hy
    have hy : (y - c) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hy
    rw [Set.mem_singleton_iff, ← sub_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hy (sq_nonneg _))
  exact Measure.eq_dirac_of_measure_singleton_eq_one
    ((prob_compl_eq_zero_iff (measurableSet_singleton c)).1 hc)

end Degenerate

end TauCeti

/-! ### Counting measures of multisets -/

namespace Multiset

variable {X : Type*} [MeasurableSpace X]

/-- The counting measure `∑_{x ∈ s} δₓ` of a multiset is finite. -/
instance isFiniteMeasure_sum_map_dirac (s : Multiset X) :
    IsFiniteMeasure (s.map Measure.dirac).sum := by
  induction s using Multiset.induction_on with
  | empty => simp only [map_zero, sum_zero]; infer_instance
  | cons a s ih => simp only [map_cons, sum_cons]; infer_instance

/-- When singletons are measurable, the counting measure of a multiset gives a set the number of
entries it contains, with multiplicity. -/
theorem measure_apply_sum_map_dirac [MeasurableSingletonClass X] (t : Multiset X) (s : Set X)
    [DecidablePred (· ∈ s)] :
    (t.map Measure.dirac).sum s = (t.filter (· ∈ s)).card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [map_cons, sum_cons, add_apply, Measure.dirac_apply, ih]
    by_cases ha : a ∈ s
    · simp [ha, Nat.cast_add, add_comm]
    · simp [ha]

/-- The total mass of the counting measure of a multiset is its cardinality. -/
@[simp]
theorem measure_univ_sum_map_dirac (s : Multiset X) :
    (s.map Measure.dirac).sum Set.univ = card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, add_comm]

/-- The total mass of the counting measure of a multiset is its cardinality. -/
@[simp]
theorem measureReal_univ_sum_map_dirac (s : Multiset X) :
    (s.map Measure.dirac).sum.real Set.univ = card s := by
  simp [measureReal_def]

/-- Every point of a multiset is an atom of its counting measure `∑_{x ∈ s} δₓ`: a property
holding almost everywhere for it holds at each point of `s`. No measurability assumption on the
property or on singletons is needed. -/
theorem pure_le_ae_sum_map_dirac {s : Multiset X} {x : X} (hx : x ∈ s) :
    pure x ≤ ae (s.map Measure.dirac).sum := by
  obtain ⟨t, rfl⟩ := exists_cons_of_mem hx
  rw [map_cons, sum_cons]
  exact (Measure.pure_le_ae_dirac x).trans (ae_mono (Measure.le_add_right le_rfl))

/-- The counting measure of a multiset vanishes on a measurable set containing none of its
elements. -/
theorem sum_map_dirac_apply_eq_zero {s : Multiset X} {A : Set X} (hA : MeasurableSet A)
    (hs : ∀ x ∈ s, x ∉ A) : (s.map Measure.dirac).sum A = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih fun x hx ↦ hs x (mem_cons_of_mem hx), Measure.dirac_apply' _ hA,
      hs a (mem_cons_self a s)]

end Multiset

namespace TauCeti

/-- **Zero–one law of a point mass.** Every null-measurable set is almost empty or almost
everything for `Measure.dirac x`, according to whether its measurable hull contains `x`. -/
theorem eventuallyEmptyOrUniv_ae_dirac {X : Type*} [MeasurableSpace X] {x : X} {s : Set X}
    (hs : NullMeasurableSet s (Measure.dirac x)) :
    Filter.EventuallyEmptyOrUniv s (ae (Measure.dirac x)) := by
  refine Filter.EventuallyEmptyOrUniv.congr ?_ hs.toMeasurable_ae_eq
  refine Filter.eventuallyConst_iff_exists_eventuallyEq.2 ⟨_, (ae_dirac_iff ?_).2 rfl⟩
  by_cases h : x ∈ toMeasurable (Measure.dirac x) s <;> simp [h, ← Set.compl_ofPred]

/-- A probability measure carried by a finite set `s` is a convex combination of the Dirac measures
at the points of `s`: indexed by `s` itself, its weights are `ℝ≥0` values summing to `1`. Singletons
need not be measurable; when they are, the weights are the masses of the points. -/
theorem exists_eq_sum_smul_dirac_of_ae_mem_finset {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {s : Finset X} (hμ : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ w : s → ℝ≥0, ∑ x, w x = 1 ∧ μ = ∑ x : s, w x • Measure.dirac (x : X) := by
  -- a measurable map into `s` which is the identity almost everywhere
  obtain ⟨r, hr, hrμ⟩ := (aemeasurable_id (μ := μ)).exists_measurable_subtype (s := (s : Set X))
    hμ hμ.exists
  have hμr : (μ.map r).map (↑) = μ := by
    rw [Measure.map_map measurable_subtypeVal hr, Measure.map_congr hrμ.symm, Measure.map_id]
  obtain ⟨c, hc⟩ := Measure.exists_eq_sum_smul_dirac (μ.map r)
  have h : μ = ∑ x : s, c x • Measure.dirac (x : X) := by
    conv_lhs => rw [← hμr, hc, Measure.map_sum measurable_subtypeVal.aemeasurable]
    rw [Measure.sum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable,
      Measure.map_dirac' measurable_subtypeVal]
  have hsum : ∑ x, c x = 1 := by
    simpa using (congrArg (fun ν : Measure X ↦ ν Set.univ) h).symm
  have hc' (x : s) : c x ≠ ∞ :=
    ENNReal.sum_ne_top.1 (hsum ▸ ENNReal.one_ne_top) x (Finset.mem_univ x)
  refine ⟨fun x ↦ (c x).toNNReal, ENNReal.coe_injective ?_, ?_⟩
  · simpa [ENNReal.ofNNReal_finsetSum, ENNReal.coe_toNNReal (hc' _)] using hsum
  · simpa only [ENNReal.smul_def, ENNReal.coe_toNNReal (hc' _)] using h

/-- For weights summing to `1`, the weighted law `∑ j, w j • δ_{y j}` of finitely many points is a
probability measure. -/
theorem isProbabilityMeasure_sum_smul_dirac {J X : Type*} [Fintype J] [MeasurableSpace X]
    {w : J → ℝ≥0} (hw : ∑ j, w j = 1) (y : J → X) :
    IsProbabilityMeasure (∑ j, w j • Measure.dirac (y j)) :=
  Measure.sum_fintype (fun j ↦ w j • Measure.dirac (y j)) ▸
    (hw ▸ hasSum_fintype w).isProbabilityMeasure_sum_dirac_nnreal

/-- A finite nonnegative linear combination `∑ i ∈ t, w i • δ_{y i}` of Dirac measures gives
nonzero mass to any set containing an entry `y j` (`j ∈ t`) of nonzero weight `w j ≠ 0`. -/
theorem sum_smul_dirac_apply_ne_zero_of_mem {ι X : Type*} [MeasurableSpace X] {t : Finset ι}
    {w : ι → ℝ≥0} {y : ι → X} {j : ι} (hjt : j ∈ t) (hj : w j ≠ 0) {s : Set X}
    (hjs : y j ∈ s) : (∑ i ∈ t, w i • Measure.dirac (y i)) s ≠ 0 := by
  refine ne_of_gt ?_
  calc (0 : ℝ≥0∞) < w j := ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hj)
    _ = (w j • Measure.dirac (y j)) s := by simp [Measure.dirac_apply_of_mem hjs]
    _ ≤ ∑ i ∈ t, (w i • Measure.dirac (y i)) s :=
        Finset.single_le_sum (f := fun i ↦ (w i • Measure.dirac (y i)) s)
          (fun _ _ ↦ bot_le) hjt
    _ = (∑ i ∈ t, w i • Measure.dirac (y i)) s := by rw [FunLike.coe_sum, Finset.sum_apply]

/-- A finite nonnegative combination `∑ i ∈ s, cᵢ δ_{xᵢ}` of Dirac measures gives a measurable set
`t` the total weight of the atoms in `t`. -/
theorem finsetSum_smul_dirac_apply {ι X : Type*} [MeasurableSpace X] (s : Finset ι) (c : ι → ℝ≥0)
    (x : ι → X) {t : Set X} (ht : MeasurableSet t) :
    (∑ i ∈ s, c i • Measure.dirac (x i)) t = ∑ i ∈ s, (c i : ℝ≥0∞) * t.indicator 1 (x i) := by
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ ht, ENNReal.smul_def, smul_eq_mul]

open scoped Finset in
/-- When singletons are measurable, the counting measure `∑ x ∈ S, dirac x` of a finite set `S`
gives each set `A` the number of points of `S` in `A`. -/
theorem _root_.Finset.sum_dirac_apply_eq_card_filter {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Finset X) (A : Set X) [DecidablePred (· ∈ A)] :
    (∑ x ∈ S, Measure.dirac x) A = #{x ∈ S | x ∈ A} := by
  simp [Measure.dirac_apply, Set.indicator_apply]

/-- A finite nonnegative combination `∑ i ∈ s, cᵢ δ_{xᵢ}` of Dirac measures at points of nonzero
`μ`-mass is absolutely continuous with respect to `μ`. -/
theorem finsetSum_smul_dirac_absolutelyContinuous {ι X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Finset ι} (c : ι → ℝ≥0) {x : ι → X} (hx : ∀ i ∈ s, μ {x i} ≠ 0) :
    (∑ i ∈ s, c i • Measure.dirac (x i)) ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun t ht hμt ↦ ?_
  rw [finsetSum_smul_dirac_apply _ _ _ ht]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hxi : x i ∉ t := fun h ↦ hx i hi (measure_mono_null (Set.singleton_subset_iff.2 h) hμt)
  simp [hxi]

/-- If a sum of measures is a Dirac mass, both summands are multiples of that Dirac mass. -/
theorem eq_smul_dirac_and_eq_smul_dirac_of_add_eq_dirac {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {x : X}
    (h : μ + ν = Measure.dirac x) :
    μ = μ Set.univ • Measure.dirac x ∧ ν = ν Set.univ • Measure.dirac x := by
  have hzero (s : Set X) (hs : MeasurableSet s) (hx : x ∉ s) : μ s = 0 ∧ ν s = 0 := by
    simpa [Measure.dirac_apply' _ hs, hx] using congr($h s)
  exact ⟨μ.eq_smul_dirac_of_forall_notMem x (fun s hs hx => (hzero s hs hx).1),
    ν.eq_smul_dirac_of_forall_notMem x (fun s hs hx => (hzero s hs hx).2)⟩

section NatWeights

variable {X : Type*} [MeasurableSpace X]

/-- The normalised measure `(∑ m)⁻¹ • ∑ m x • δₓ` with natural multiplicities `m x` on the points
of a finite set `S` is a probability measure when the total multiplicity is positive. -/
theorem isProbabilityMeasure_natWeights {S : Finset X} {m : X → ℕ} (hm : 0 < ∑ x ∈ S, m x) :
    IsProbabilityMeasure
      ((∑ x ∈ S, (m x : ℝ≥0∞))⁻¹ • ∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x) := by
  constructor
  -- The total mass is `(∑ m)⁻¹ * ∑ m`.
  simp only [_root_.smul_apply, FunLike.coe_sum, Finset.sum_apply, measure_univ, smul_eq_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hm.ne') (by simp)

/-- The measure with natural multiplicities on a finite set of values of a family `u` is of the
form `(∑ m)⁻¹ • ∑ m • δ_(u i)` for a finite set of pairs `(i, k)`, where `k` is the
multiplicity of the value `u i`. -/
theorem exists_finset_prod_natWeights_eq {ι : Type*} {u : ι → X} {S : Finset X} (m : X → ℕ)
    (hS : ∀ x ∈ S, x ∈ Set.range u) :
    ∃ t : Finset (ι × ℕ), (∑ q ∈ t, (q.2 : ℝ≥0∞))⁻¹ •
        ∑ q ∈ t, (q.2 : ℝ≥0∞) • Measure.dirac (u q.1) =
      (∑ x ∈ S, (m x : ℝ≥0∞))⁻¹ • ∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x := by
  classical
  obtain rfl | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
  · exact ⟨∅, by simp⟩
  -- `choose!` needs an index to fill in off `S`.
  have : Nonempty ι := ⟨(hS x₀ hx₀).choose⟩
  choose! i hi using hS
  have hinj : ∀ x ∈ S, ∀ y ∈ S, (i x, m x) = (i y, m y) → x = y := by
    intro x hx y hy hxy
    have hix : i x = i y := congrArg Prod.fst hxy
    rw [← hi x hx, ← hi y hy, hix]
  refine ⟨S.image fun x ↦ (i x, m x), ?_⟩
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun x hx ↦ by rw [hi x hx])

end NatWeights

section FiniteBoltzmann

variable {α : Type*} [MeasurableSpace α]

/-- The finite Boltzmann measure of a finite set `S` for a weight `f : α → ℝ`: the sum over
`ω ∈ S` of the Dirac measures at `ω` with coefficients `ENNReal.ofReal (f ω / Σ_{ω' ∈ S} f ω')`,
which truncates a negative ratio to `0`. When singletons are measurable, the coefficient of `ω` is
its mass (`TauCeti.finiteBoltzmannMeasure_singleton`). When `f` is nonnegative on `S` with positive
sum, it is a probability measure (`TauCeti.isProbabilityMeasure_finiteBoltzmannMeasure`). -/
noncomputable def finiteBoltzmannMeasure {S : Set α} (hS : S.Finite) (f : α → ℝ) : Measure α :=
  ∑ ω ∈ hS.toFinset, ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') • Measure.dirac ω

theorem finiteBoltzmannMeasure_def {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    finiteBoltzmannMeasure hS f =
      ∑ ω ∈ hS.toFinset, ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') • Measure.dirac ω :=
  (rfl)

/-- For a weight nonnegative on `S` with positive sum over `S`, the finite Boltzmann measure is a
probability measure. -/
theorem isProbabilityMeasure_finiteBoltzmannMeasure {S : Set α} (hS : S.Finite) {f : α → ℝ}
    (hf : ∀ ω ∈ S, 0 ≤ f ω) (hZ : 0 < ∑ ω ∈ hS.toFinset, f ω) :
    IsProbabilityMeasure (finiteBoltzmannMeasure hS f) := by
  refine ⟨?_⟩
  simp only [finiteBoltzmannMeasure_def, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ω hω => div_nonneg (hf ω (hS.mem_toFinset.1 hω)) hZ.le,
    ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]

/-- Every finite Boltzmann measure is finite, whatever the sign of the weight. -/
instance isFiniteMeasure_finiteBoltzmannMeasure {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    IsFiniteMeasure (finiteBoltzmannMeasure hS f) := by
  have (ω : α) : IsFiniteMeasure
      (ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') • Measure.dirac ω) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [finiteBoltzmannMeasure_def]
  infer_instance

/-- **For a nonzero constant weight the finite Boltzmann measure is uniform** on `S`: it is the
sum of the Dirac measures at the points of `S`, scaled by `1 / #S`. -/
theorem finiteBoltzmannMeasure_const {S : Set α} (hS : S.Finite) {c : ℝ} (hc : c ≠ 0) :
    finiteBoltzmannMeasure hS (fun _ => c) =
      (hS.toFinset.card : ℝ≥0∞)⁻¹ • ∑ ω ∈ hS.toFinset, Measure.dirac ω := by
  rw [finiteBoltzmannMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [Finset.sum_const, nsmul_eq_mul, div_mul_cancel_right₀ hc,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, hω⟩)), ENNReal.ofReal_natCast]

/-- **The finite Boltzmann measure is unchanged when the weight is scaled** by a nonzero constant,
which cancels between each weight and the normalising sum. -/
theorem finiteBoltzmannMeasure_const_mul {S : Set α} (hS : S.Finite) (f : α → ℝ) {c : ℝ}
    (hc : c ≠ 0) : finiteBoltzmannMeasure hS (fun ω => c * f ω) = finiteBoltzmannMeasure hS f := by
  simp_rw [finiteBoltzmannMeasure_def, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- The mass of a measurable set `A` under the finite Boltzmann measure is the sum of the Dirac
coefficients of the points of `S` in `A`. See `TauCeti.finiteBoltzmannMeasure_apply` for any set
`A` when singletons are measurable. -/
theorem finiteBoltzmannMeasure_apply' {S : Set α} (hS : S.Finite) (f : α → ℝ) {A : Set α}
    (hA : MeasurableSet A) :
    finiteBoltzmannMeasure hS f A = ∑ ω ∈ hS.toFinset,
      A.indicator (fun ω => ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω')) ω := by
  rw [finiteBoltzmannMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- **Transport of a finite Boltzmann measure.** A measurable map `e` that restricts to a bijection
of `S` onto `T` and carries the weight `f` on `S` to the weight `g` on `T` maps the finite Boltzmann
measure of `S` for `f` to that of `T` for `g`. -/
theorem map_finiteBoltzmannMeasure_of_bijOn {β : Type*} [MeasurableSpace β] {S : Set α} {T : Set β}
    (hS : S.Finite) (hT : T.Finite) {f : α → ℝ} {g : β → ℝ} {e : α → β} (he : Measurable e)
    (hbij : Set.BijOn e S T) (hfg : ∀ x ∈ S, g (e x) = f x) :
    (finiteBoltzmannMeasure hS f).map e = finiteBoltzmannMeasure hT g := by
  -- Sums over `T` are sums over `S`.
  have hsum {M : Type} [AddCommMonoid M] {u : α → M} {v : β → M} (huv : ∀ x ∈ S, u x = v (e x)) :
      ∑ x ∈ hS.toFinset, u x = ∑ y ∈ hT.toFinset, v y :=
    Finset.sum_nbij e (fun x hx => hT.mem_toFinset.2 (hbij.mapsTo (hS.mem_toFinset.1 hx)))
      (by simpa only [Set.Finite.coe_toFinset] using hbij.injOn)
      (by simpa only [Set.Finite.coe_toFinset] using hbij.surjOn)
      fun x hx => huv x (hS.mem_toFinset.1 hx)
  ext A hA
  rw [Measure.map_apply he hA, finiteBoltzmannMeasure_apply' _ _ (he hA),
    finiteBoltzmannMeasure_apply' _ _ hA, ← hsum fun x hx => (hfg x hx).symm]
  refine hsum fun x hx => ?_
  by_cases hxA : e x ∈ A <;> simp [hxA, hfg x hx]

variable [MeasurableSingletonClass α]

/-- When singletons are measurable, the mass of a set `A` under the finite Boltzmann measure is the
sum of the masses of the points of `S` in `A`. -/
theorem finiteBoltzmannMeasure_apply {S : Set α} (hS : S.Finite) (f : α → ℝ) (A : Set α) :
    finiteBoltzmannMeasure hS f A = ∑ ω ∈ hS.toFinset,
      A.indicator (fun ω => ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω')) ω := by
  rw [finiteBoltzmannMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [_root_.smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hω : ω ∈ A <;> simp [hω]

/-- **Real masses under a finite Boltzmann measure**: for a weight `f` nonnegative on `S`, a set
`A` has the real mass `(Σ_{ω ∈ S ∩ A} f ω) / Σ_{ω ∈ S} f ω`, when singletons are measurable. -/
theorem finiteBoltzmannMeasure_real_apply {S : Set α} (hS : S.Finite) {f : α → ℝ}
    (hf : ∀ ω ∈ S, 0 ≤ f ω) (A : Set α) [DecidablePred (· ∈ A)] :
    (finiteBoltzmannMeasure hS f).real A =
      (∑ ω ∈ hS.toFinset with ω ∈ A, f ω) / ∑ ω ∈ hS.toFinset, f ω := by
  have hf' : ∀ ω ∈ hS.toFinset, 0 ≤ f ω := fun ω hω => hf ω (hS.mem_toFinset.1 hω)
  rw [measureReal_def, finiteBoltzmannMeasure_apply, ENNReal.toReal_sum fun ω _ => by
    by_cases hω : ω ∈ A <;> simp [hω], Finset.sum_div, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω hω => ?_
  by_cases hA : ω ∈ A
  · simp [hA, ENNReal.toReal_ofReal (div_nonneg (hf' ω hω) (Finset.sum_nonneg hf'))]
  · simp [hA]

/-- When singletons are measurable, the finite Boltzmann measure gives `ω ∈ S` the mass
`ENNReal.ofReal (f ω / Σ_{ω' ∈ S} f ω')`. -/
theorem finiteBoltzmannMeasure_singleton {S : Set α} (hS : S.Finite) (f : α → ℝ) {ω : α}
    (hω : ω ∈ S) :
    finiteBoltzmannMeasure hS f {ω} = ENNReal.ofReal (f ω / ∑ ω' ∈ hS.toFinset, f ω') := by
  rw [finiteBoltzmannMeasure_apply, Finset.sum_eq_single_of_mem ω (hS.mem_toFinset.2 hω)
    fun ω' _ hne => Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne) _]
  exact Set.indicator_of_mem rfl _

/-- **For a nonzero constant weight the finite Boltzmann measure is the uniform measure** on `S`,
when singletons are measurable. -/
theorem finiteBoltzmannMeasure_const_eq_uniformOn {S : Set α} (hS : S.Finite) {c : ℝ}
    (hc : c ≠ 0) : finiteBoltzmannMeasure hS (fun _ => c) = ProbabilityTheory.uniformOn S := by
  classical
  ext A -
  -- Mathlib's `uniformOn_apply_finset` is stated for sets that are coerced finsets.
  have hS' : ProbabilityTheory.uniformOn S = ProbabilityTheory.uniformOn (hS.toFinset : Set α) := by
    rw [hS.coe_toFinset]
  have hA : S ∩ A = ↑(hS.toFinset.filter (· ∈ A)) := by
    ext ω
    simp
  rw [finiteBoltzmannMeasure_const hS hc, ← ProbabilityTheory.uniformOn_inter_self hS, hA, hS',
    ProbabilityTheory.uniformOn_apply_finset]
  simp [Measure.dirac_apply, Set.indicator_apply, Finset.sum_boole, ENNReal.div_eq_inv_mul]

/-- When singletons are measurable, the finite Boltzmann measure of `S` is carried by `S`. -/
theorem finiteBoltzmannMeasure_compl_eq_zero {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    finiteBoltzmannMeasure hS f Sᶜ = 0 := by
  rw [finiteBoltzmannMeasure_apply]
  exact Finset.sum_eq_zero fun ω hω =>
    Set.indicator_of_notMem (not_not_intro (hS.mem_toFinset.1 hω)) _

end FiniteBoltzmann

end TauCeti

namespace TauCeti

namespace MeasureTheory

variable {X : Type*} {Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A constant map out of a probability space onto a point `b` is measure preserving onto
`Measure.dirac b`, with no hypothesis on either measurable space. -/
theorem measurePreserving_const_dirac {μ : Measure X} [IsProbabilityMeasure μ] (b : Y) :
    MeasurePreserving (fun _ : X => b) μ (Measure.dirac b) :=
  ⟨measurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩

end MeasureTheory

end TauCeti

/-- When singletons are measurable, the measure with natural multiplicities `m x` on the points of a
finite set `S` is carried by `S`. -/
theorem Finset.natWeights_compl_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (S : Finset X) (m : X → ℕ) :
    ((∑ x ∈ S, (m x : ℝ≥0∞))⁻¹ • ∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x)
      ((S : Set X)ᶜ) = 0 := by
  have hzero : (∑ x ∈ S, (m x : ℝ≥0∞) • Measure.dirac x) ((S : Set X)ᶜ) = 0 := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun x hx ↦ by
      simp [Measure.dirac_apply' _ S.measurableSet.compl, Finset.mem_coe.2 hx]
  rw [_root_.smul_apply, hzero, smul_zero]
