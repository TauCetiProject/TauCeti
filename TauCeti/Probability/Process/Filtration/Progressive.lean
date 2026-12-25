/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The progressive sigma algebra

The progressive sigma algebra of a filtration is the sigma algebra on time × sample space
whose sets are measurable on every initial time interval using the information available at
that interval's endpoint. Measurability for this sigma algebra is equivalent to the native
`IsProgressive` predicate. This permits progressive processes to be treated as measurable
functions, for example when forming time-product almost-everywhere equivalence classes.

We prove monotonicity in the filtration, inclusion of the predictable sigma algebra, and
inclusion in the ambient product sigma algebra when countably many initial intervals cover
time. This is the case when time is directed, `atTop` is countably generated and the closed initial
intervals are measurable, in particular on every second-countable linear order with the order
topology. Then a progressive process is jointly measurable (`MeasureTheory.IsProgressive.measurable`)
and a strongly progressive process is jointly strongly measurable
(`MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry`).
Restriction to a finite horizon is characterized by testing only earlier endpoints.
The section at time `t` of a progressive set is an event known at time `t`, and its part over a
measurable set of times up to `t` is measurable for the product of the given sigma algebra on time
and the events known at time `t`.
No measure, completion, or right continuity of the filtration is required.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Chapter 1, §1.
-/

public section

open Filter Set

namespace MeasureTheory.Filtration

variable {ι Ω E : Type*} [MeasurableSpace ι] [m : MeasurableSpace Ω]

section Preorder

variable [Preorder ι]

/-- The sigma algebra of sets measurable on each initial time interval with the endpoint's
information. For nonnegative time, these initial intervals are `[0,t]`. -/
@[instance_reducible]
def progressive (F : Filtration ι m) : MeasurableSpace (ι × Ω) :=
  ⨅ t, MeasurableSpace.map (fun p : Iic t × Ω => ((p.1 : ι), p.2))
    (Subtype.instMeasurableSpace.prod (F t))

/-- A progressive set has measurable preimages on all initial time intervals. -/
@[simp]
theorem measurableSet_progressive_iff (F : Filtration ι m) {s : Set (ι × Ω)} :
    MeasurableSet[F.progressive] s ↔
      ∀ t, MeasurableSet[Subtype.instMeasurableSpace.prod (F t)]
        ((fun p : Iic t × Ω => ((p.1 : ι), p.2)) ⁻¹' s) := by
  simp only [MeasurableSpace.measurableSet_iInf, MeasurableSpace.map_def]

/-- Measurability for the progressive sigma algebra is precisely progressive measurability
of the associated process. -/
theorem measurable_progressive_iff (F : Filtration ι m) [MeasurableSpace E]
    {f : ι × Ω → E} :
    Measurable[F.progressive] f ↔ IsProgressive F (Function.curry f) := by
  simp only [Measurable, measurableSet_progressive_iff, IsProgressive]
  exact ⟨fun h t s hs => h hs t, fun h s hs t => h t hs⟩

/-- The inclusion of an initial time interval into the progressive measurable space. -/
theorem measurable_inclusion_progressive (F : Filtration ι m) (t : ι) :
    Measurable[Subtype.instMeasurableSpace.prod (F t), F.progressive]
      (fun p : Iic t × Ω => ((p.1 : ι), p.2)) :=
  Measurable.of_le_map (iInf_le _ t)

/-- The time coordinate is progressive. -/
theorem measurable_fst_progressive (F : Filtration ι m) :
    Measurable[F.progressive] (Prod.fst : ι × Ω → ι) :=
  F.measurable_progressive_iff.2 fun _ => measurable_subtypeVal.comp measurable_fst

/-- The section at time `t` of a progressive set is an event known at time `t`. -/
theorem _root_.MeasurableSet.preimage_prodMk_of_progressive {F : Filtration ι m}
    {s : Set (ι × Ω)} (hs : MeasurableSet[F.progressive] s) (t : ι) :
    MeasurableSet[F t] (Prod.mk t ⁻¹' s) := by
  -- The section at `t` factors through the inclusion of `Iic t × Ω`.
  have h : Prod.mk t ⁻¹' s = Prod.mk (⟨t, le_rfl⟩ : Iic t) ⁻¹'
      ((fun p : Iic t × Ω => ((p.1 : ι), p.2)) ⁻¹' s) := by
    simp only [preimage_preimage]
  rw [h]
  exact (F.measurableSet_progressive_iff.1 hs t).preimage (measurable_prodMk_left (mβ := F t))

/-- The part of a progressive set over a measurable set `J` of times up to `t` is measurable
for the product of the sigma algebra of `ι` and `F t`. This applies to the intervals `Iic t`,
`Iio t`, `Icc s t` and `Ico s t`. -/
theorem _root_.MeasurableSet.inter_prod_univ_of_progressive {F : Filtration ι m}
    {s : Set (ι × Ω)} (hs : MeasurableSet[F.progressive] s) {t : ι} {J : Set ι}
    (hJ : MeasurableSet J) (hJt : J ⊆ Iic t) :
    MeasurableSet[(inferInstance : MeasurableSpace ι).prod (F t)] (s ∩ J ×ˢ univ) := by
  have hst := F.measurableSet_progressive_iff.1 hs t
  -- From here on, the measurable subsets of `Ω` are the events known at time `t`.
  let _ : MeasurableSpace Ω := F t
  have he : MeasurableEmbedding (Prod.map (Subtype.val : J → ι) (id : Ω → Ω)) :=
    (MeasurableEmbedding.subtypeVal hJ).prodMap .id
  -- The inclusion of `J × Ω` factors through the inclusion of `Iic t × Ω`.
  have hpre : MeasurableSet (Prod.map (Subtype.val : J → ι) id ⁻¹' s) :=
    hst.preimage ((measurable_inclusion hJt).prodMap measurable_id)
  simpa only [image_preimage_eq_inter_range, range_prodMap, Subtype.range_coe, range_id]
    using he.measurableSet_image.2 hpre

/-- The set of points at which a progressive process takes its value in a measurable set is
progressive. -/
theorem _root_.MeasureTheory.IsProgressive.measurableSet_progressive_preimage
    {F : Filtration ι m} [MeasurableSpace E] {X : ι → Ω → E} (hX : IsProgressive F X)
    {s : Set E} (hs : MeasurableSet s) :
    MeasurableSet[F.progressive] {p : ι × Ω | X p.1 p.2 ∈ s} :=
  (F.measurable_progressive_iff (f := Function.uncurry X)).2 hX hs

/-- Enlarging the filtration enlarges its progressive sigma algebra. -/
theorem progressive_mono {F G : Filtration ι m} (h : F ≤ G) :
    F.progressive ≤ G.progressive := by
  intro s hs
  rw [measurableSet_progressive_iff] at hs ⊢
  exact fun t => (MeasurableSpace.prod_mono le_rfl (h t)) _ (hs t)

/-- A sigma algebra is contained in the progressive sigma algebra exactly when every
initial-interval inclusion is measurable into it. -/
theorem le_progressive_iff (F : Filtration ι m) {m' : MeasurableSpace (ι × Ω)} :
    m' ≤ F.progressive ↔ ∀ t,
      Measurable[Subtype.instMeasurableSpace.prod (F t), m']
        (fun p : Iic t × Ω => ((p.1 : ι), p.2)) := by
  simp only [progressive, le_iInf_iff, measurable_iff_le_map]

end Preorder

/-- Every predictable set is progressive. -/
theorem predictable_le_progressive [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
    [OpensMeasurableSpace ι] [OrderClosedTopology ι] (F : Filtration ι m) :
    F.predictable ≤ F.progressive :=
  (F.le_progressive_iff).2 fun _ => measurable_inclusion_predictable

/-- Progressive sets are ambient-product measurable if countably many measurable initial
intervals cover time. -/
theorem progressive_le_prod_of_cover [Preorder ι] (F : Filtration ι m) (a : ℕ → ι)
    (ha : ∀ n, MeasurableSet (Iic (a n))) (hcover : ∀ t, ∃ n, t ≤ a n) :
    F.progressive ≤ (inferInstance : MeasurableSpace ι).prod m := by
  intro s hs
  have hpiece (n : ℕ) : MeasurableSet (s ∩ (Iic (a n) ×ˢ univ)) :=
    MeasurableSpace.prod_mono le_rfl (F.le (a n)) _
      (hs.inter_prod_univ_of_progressive (ha n) subset_rfl)
  have heq : s = ⋃ n, s ∩ (Iic (a n) ×ˢ univ) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Iic, mem_univ, and_true]
    exact ⟨fun hp => let ⟨n, hn⟩ := hcover p.1; ⟨n, hp, hn⟩, fun ⟨_, hp, _⟩ => hp⟩
  rw [heq]
  exact MeasurableSet.iUnion hpiece

/-- Progressive sets are measurable for the ambient product sigma algebra, on any directed time
index with measurable initial intervals and a countable cofinal set of times. In particular this
holds on a second-countable linear order with the order topology, such as `ℕ`, `ℝ≥0` or a compact
interval. -/
theorem progressive_le_prod [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] [TopologicalSpace ι] [ClosedIicTopology ι]
    [OpensMeasurableSpace ι] (F : Filtration ι m) :
    F.progressive ≤ (inferInstance : MeasurableSpace ι).prod m := by
  cases isEmpty_or_nonempty ι with
  | inl _ => exact fun s _ => by simp [s.eq_empty_of_isEmpty]
  | inr _ =>
    obtain ⟨a, ha⟩ := (atTop : Filter ι).exists_seq_tendsto
    exact F.progressive_le_prod_of_cover a (fun _ => measurableSet_Iic)
      fun t => (ha.eventually_ge_atTop t).exists

/-- Restricting the progressive sigma algebra to a finite horizon gives exactly the sets
whose restrictions to all shorter initial intervals are measurable at their endpoints. -/
theorem measurableSet_comap_progressive_iff [LinearOrder ι] [MeasurableInf ι]
    (F : Filtration ι m) (T : ι)
    {s : Set (Iic T × Ω)} :
    MeasurableSet[F.progressive.comap (fun p : Iic T × Ω => ((p.1 : ι), p.2))] s ↔
      ∀ t (ht : t ≤ T), MeasurableSet[Subtype.instMeasurableSpace.prod (F t)]
        ((fun p : Iic t × Ω =>
          (⟨(p.1 : ι), mem_Iic.mpr ((mem_Iic.mp p.1.prop).trans ht)⟩, p.2)) ⁻¹' s) := by
  constructor
  · rintro ⟨u, hu, rfl⟩ t _
    exact (F.measurableSet_progressive_iff.1 hu) t
  · intro h
    let cap : ι × Ω → Iic T × Ω := fun p => (⟨min p.1 T, min_le_right _ _⟩, p.2)
    refine ⟨cap ⁻¹' s, F.measurableSet_progressive_iff.2 (fun t => ?_), ?_⟩
    · obtain ht | ht := le_total t T
      · convert h t ht using 1
        ext p
        simp only [mem_preimage, cap, min_eq_left (p.1.prop.trans ht)]
      · have hsT : MeasurableSet[Subtype.instMeasurableSpace.prod (F T)] s := h T le_rfl
        have hst := (MeasurableSpace.prod_mono le_rfl (F.mono ht)) _ hsT
        exact hst.preimage (((measurable_subtypeVal.comp measurable_fst).inf_const T).subtype_mk
          |>.prodMk measurable_snd)
    · ext p
      simp only [mem_preimage, cap, min_eq_left p.1.prop]

end MeasureTheory.Filtration

namespace MeasureTheory.IsProgressive

variable {ι Ω E : Type*} [Preorder ι] [IsDirectedOrder ι] [(atTop : Filter ι).IsCountablyGenerated]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    [m : MeasurableSpace Ω] [MeasurableSpace E] {F : Filtration ι m} {X : ι → Ω → E}

/-- A progressively measurable process is jointly measurable for the ambient time-product sigma
algebra, on any directed time index with a countable cofinal set of times. -/
protected theorem measurable (h : IsProgressive F X) : Measurable (Function.uncurry X) :=
  ((F.measurable_progressive_iff (f := Function.uncurry X)).2 h).mono
    F.progressive_le_prod le_rfl

end MeasureTheory.IsProgressive

/-- A strongly progressive process is jointly strongly measurable for the ambient product σ-algebra,
if the time axis is directed with countably generated `atTop` and has measurable closed initial
intervals. This covers the time axes `ℕ`, `ℝ≥0` and `ℝ`. No separability or metrizability of the
state space is needed. -/
theorem MeasureTheory.IsStronglyProgressive.stronglyMeasurable_uncurry {ι Ω E : Type*}
    [Preorder ι] [IsDirectedOrder ι] [(Filter.atTop : Filter ι).IsCountablyGenerated]
    [TopologicalSpace ι] [ClosedIicTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι]
    {m : MeasurableSpace Ω} [TopologicalSpace E] {F : Filtration ι m} {X : ι → Ω → E}
    (h : IsStronglyProgressive F X) : StronglyMeasurable (Function.uncurry X) := by
  classical
  cases isEmpty_or_nonempty ι
  · exact .of_subsingleton_dom
  obtain ⟨a, -, ha⟩ := Filter.exists_seq_monotone_tendsto_atTop_atTop ι
  have hcover (p : ι × Ω) : ∃ n, p.1 ≤ a n := (ha.eventually_ge_atTop p.1).exists
  -- `f n` is a strongly measurable function on `ι × Ω` that agrees with `X` up to time `a n`.
  have hext (n : ℕ) : ∃ f : ι × Ω → E, StronglyMeasurable f ∧
      f ∘ Prod.map (Subtype.val : Iic (a n) → ι) id = fun p ↦ X p.1 p.2 :=
    MeasurableEmbedding.exists_stronglyMeasurable_extend
      ((MeasurableEmbedding.subtypeVal measurableSet_Iic).prodMap .id)
      ((h (a n)).mono (MeasurableSpace.prod_mono le_rfl (F.le (a n)))) fun p ↦ ⟨X p.1 p.2⟩
  choose f hf hfX using hext
  -- At the point `p`, use `f n` for the first `n` with `p.1 ≤ a n`.
  convert (stronglyMeasurable_uncurry_of_countable hf).comp_measurable
    ((measurable_find hcover fun n ↦ measurable_fst measurableSet_Iic).prodMk measurable_id)
    using 1
  ext p
  exact (congrFun (hfX _) (⟨p.1, Nat.find_spec (hcover p)⟩, p.2)).symm
