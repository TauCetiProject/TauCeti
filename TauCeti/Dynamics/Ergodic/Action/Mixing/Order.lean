/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.SetSemiring
public import TauCeti.Dynamics.Ergodic.Action.Mixing
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Mixing of higher order for group actions

Let a topological group `G` act measurably on `(X, μ)`. A configuration of `k + 1` group elements
`g : Fin (k + 1) → G` *spreads out* when all pairwise relative displacements `(g i)⁻¹ * g j`,
`i ≠ j`, escape every compact set. The *configuration filter* `TauCeti.mixingConfigurations G k` is
the infimum of the comaps of `cocompact G` under these displacement maps. The action is *mixing of
order `k`* (`TauCeti.IsMixingOfOrderSMul G X μ k`) if for all measurable `A₀, …, A_k`

`μ.real (⋂ i, g i • A_i) → ∏ i, μ.real A_i`

along the configuration filter. The images `g i • A_i` are the preimages of `A_i` under
`(g i)⁻¹ • ·`, so in terms of preimages the condition reads along the filter of configurations
`h` whose reversed displacements `h i * (h j)⁻¹` escape compact sets
(`TauCeti.isMixingOfOrderSMul_iff_preimage`).

Order `0` is invariance of `μ.real` under translation of measurable sets, which is invariance of
`μ` for finite measures (`TauCeti.isMixingOfOrderSMul_zero_iff`). For a noncompact group and a
probability measure, mixing of order `k + 1` implies mixing of order `k`
(`TauCeti.IsMixingOfOrderSMul.of_succ`): a spreading
configuration of `k + 1` elements can always be extended by one element far from all of them
(`TauCeti.mixingConfigurations_le_map_init`). Noncompactness is needed: in a compact group the
configuration filter of every positive order is `⊥`
(`TauCeti.mixingConfigurations_succ_of_compactSpace`), so every action is vacuously mixing of every
positive order (`TauCeti.isMixingOfOrderSMul_succ_of_compactSpace`). Mixing of every order
passes to factors (`TauCeti.IsFactorMapSMul.isMixingOfOrderSMul`) and is invariant under equivariant
measure-preserving measurable equivalences
(`MeasureTheory.MeasurePreserving.isMixingOfOrderSMul_iff`). For an invariant finite
measure it suffices to test sets from a ring of sets generating the σ-algebra
(`TauCeti.IsMixingOfOrderSMul.of_isSetRing`): every measurable set is approximated in measure by
members of the ring, and both sides of the defining limit move by at most the sum of the
approximation errors.

## Main definitions

* `TauCeti.mixingConfigurations G k`: the filter of spreading configurations of `k + 1` elements.
* `TauCeti.IsMixingOfOrderSMul G X μ k`: the action is mixing of order `k`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Pointwise symmDiff

namespace TauCeti

variable {G X Y : Type*} [Group G] [TopologicalSpace G] {k : ℕ}

/-- The *configuration filter* on `Fin (k + 1) → G`: configurations `g` all of whose pairwise
relative displacements `(g i)⁻¹ * g j`, `i ≠ j`, escape every compact set. -/
@[to_additive addMixingConfigurations /-- The *configuration filter* on `Fin (k + 1) → G` for an
additive group:
configurations `g` all of whose pairwise relative displacements `-g i + g j`, `i ≠ j`, escape
every compact set. -/]
def mixingConfigurations (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) :
    Filter (Fin (k + 1) → G) :=
  ⨅ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2},
    comap (fun g ↦ (g p.val.1)⁻¹ * g p.val.2) (cocompact G)

@[to_additive addMixingConfigurations_def]
theorem mixingConfigurations_def :
    mixingConfigurations G k = ⨅ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2},
      comap (fun g ↦ (g p.val.1)⁻¹ * g p.val.2) (cocompact G) :=
  (rfl)

/-- The action of `G` on `(X, μ)` is *mixing of order `k`* if for all measurable `A₀, …, A_k`, the
measure of `⋂ i, g i • A_i` tends to `∏ i, μ.real A_i` along the configuration filter. -/
@[to_additive /-- The additive action of `G` on `(X, μ)` is *mixing of order `k`* if for all
measurable `A₀, …, A_k`, the measure of `⋂ i, g i +ᵥ A_i` tends to `∏ i, μ.real A_i` along the
configuration filter. -/]
def IsMixingOfOrderSMul (G X : Type*) [Group G] [TopologicalSpace G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) (k : ℕ) : Prop :=
  ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, MeasurableSet (A i)) →
    Tendsto (fun g : Fin (k + 1) → G ↦ μ.real (⋂ i, g i • A i)) (mixingConfigurations G k)
      (𝓝 (∏ i, μ.real (A i)))


/-- A configuration of one element has no pairs, so the configuration filter of order `0` is
`⊤`. -/
@[to_additive (attr := simp) addMixingConfigurations_zero]
theorem mixingConfigurations_zero : mixingConfigurations G 0 = ⊤ := by
  rw [mixingConfigurations_def]
  have : IsEmpty {p : Fin 1 × Fin 1 // p.1 ≠ p.2} :=
    ⟨fun p ↦ p.property (Subsingleton.elim _ _)⟩
  exact iInf_of_empty _

/-- In a compact group no displacement escapes every compact set, so the configuration filter of
every order `k + 1 ≥ 1` is `⊥`. -/
@[to_additive (attr := simp) addMixingConfigurations_succ_of_compactSpace]
theorem mixingConfigurations_succ_of_compactSpace [CompactSpace G] :
    mixingConfigurations G (k + 1) = ⊥ := by
  rw [mixingConfigurations_def, cocompact_eq_bot]
  simp only [comap_bot]
  exact eq_bot_iff.2 (iInf_le_of_le ⟨(0, Fin.last _), (Fin.last_pos' ..).ne⟩ le_rfl)

/-- A map tends to the configuration filter exactly when each of its pairwise relative
displacements `(f x i)⁻¹ * f x j`, `i ≠ j`, tends to `cocompact G`. -/
@[to_additive tendsto_addMixingConfigurations_iff /-- A map tends to the configuration filter of
an additive group exactly when each of its pairwise relative displacements `-f x i + f x j`,
`i ≠ j`, tends to `cocompact G`. -/]
theorem tendsto_mixingConfigurations_iff {ι : Type*} {f : ι → Fin (k + 1) → G} {l : Filter ι} :
    Tendsto f l (mixingConfigurations G k) ↔
      ∀ i j, i ≠ j → Tendsto (fun x ↦ (f x i)⁻¹ * f x j) l (cocompact G) := by
  simp only [mixingConfigurations_def, tendsto_iInf, tendsto_comap_iff, Function.comp_def,
    Subtype.forall, Prod.forall]

variable [MulAction G X] [MeasurableSpace X] {μ : Measure X}

@[to_additive]
theorem isMixingOfOrderSMul_iff : IsMixingOfOrderSMul G X μ k ↔
    ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun g : Fin (k + 1) → G ↦ μ.real (⋂ i, g i • A i)) (mixingConfigurations G k)
        (𝓝 (∏ i, μ.real (A i))) :=
  Iff.rfl

/-- **Elimination for mixing of order `k`.** If the action is mixing of order `k`, then for
measurable `A₀, …, A_k` the measure of `⋂ i, g i • A_i` tends to `∏ i, μ.real A_i` along the
configuration filter. -/
@[to_additive /-- **Elimination for mixing of order `k`.** If the additive action is mixing of
order `k`, then for measurable `A₀, …, A_k` the measure of `⋂ i, g i +ᵥ A_i` tends to
`∏ i, μ.real A_i` along the configuration filter. -/]
theorem IsMixingOfOrderSMul.tendsto (h : IsMixingOfOrderSMul G X μ k) {A : Fin (k + 1) → Set X}
    (hA : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun g : Fin (k + 1) → G ↦ μ.real (⋂ i, g i • A i)) (mixingConfigurations G k)
      (𝓝 (∏ i, μ.real (A i))) :=
  h hA

/-- **Order zero is invariance.** The action is mixing of order `0` exactly when every measurable
set has the same real measure `μ.real` as each of its translates (for a finite measure, exactly when
the measure is invariant on measurable sets). -/
@[to_additive /-- **Order zero is invariance.** The additive action is mixing of order `0` exactly
when every measurable set has the same real measure `μ.real` as each of its translates (for a finite
measure, exactly when the measure is invariant on measurable sets). -/]
theorem isMixingOfOrderSMul_zero_iff : IsMixingOfOrderSMul G X μ 0 ↔
    ∀ (g : G) ⦃A : Set X⦄, MeasurableSet A → μ.real (g • A) = μ.real A := by
  simp only [isMixingOfOrderSMul_iff, mixingConfigurations_zero]
  constructor
  · intro h g A hA
    have := (h (A := fun _ ↦ A) fun _ ↦ hA).mono_left (le_top (a := pure fun _ ↦ g))
    simpa [iInter_const, Fin.prod_univ_one] using tendsto_nhds_unique (tendsto_pure_nhds _ _) this
  · intro h A hA
    have hc (g : Fin 1 → G) : μ.real (⋂ i, g i • A i) = μ.real (A 0) := by
      have hi : ⋂ i, g i • A i = g 0 • A 0 := by
        ext x
        simp [Fin.forall_fin_one]
      rw [hi, h _ (hA 0)]
    have hp : ∏ i : Fin (0 + 1), μ.real (A i) = μ.real (A 0) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    simp only [hc, hp]
    exact tendsto_const_nhds

/-- In a compact group every action is mixing of every order `k + 1 ≥ 1`, vacuously, since the
configuration filter is `⊥`. Mixing of order `0` is invariance, so the implication from order
`k + 1` to order `k` needs a noncompact group. -/
@[to_additive /-- In a compact additive group every action is mixing of every order `k + 1 ≥ 1`,
vacuously, since the configuration filter is `⊥`. -/]
theorem isMixingOfOrderSMul_succ_of_compactSpace [CompactSpace G] :
    IsMixingOfOrderSMul G X μ (k + 1) := by
  intro A _
  rw [mixingConfigurations_succ_of_compactSpace]
  exact tendsto_bot

/-- **The preimage formulation.** The action is mixing of order `k` exactly when the measures of
`⋂ i, (h i • ·) ⁻¹' A_i` tend to `∏ i, μ.real A_i` along the configurations `h` whose reversed
displacements `h i * (h j)⁻¹`, `i ≠ j`, escape every compact set. -/
@[to_additive /-- **The preimage formulation.** The additive action is mixing of order `k` exactly
when the measures of `⋂ i, (h i +ᵥ ·) ⁻¹' A_i` tend to `∏ i, μ.real A_i` along the configurations
`h` whose reversed displacements `h i - h j`, `i ≠ j`, escape every compact set. -/]
theorem isMixingOfOrderSMul_iff_preimage : IsMixingOfOrderSMul G X μ k ↔
    ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, MeasurableSet (A i)) →
      Tendsto (fun h : Fin (k + 1) → G ↦ μ.real (⋂ i, (h i • ·) ⁻¹' A i))
        (⨅ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2},
          comap (fun h ↦ h p.val.1 * (h p.val.2)⁻¹) (cocompact G))
        (𝓝 (∏ i, μ.real (A i))) := by
  have hmap : map (fun h : Fin (k + 1) → G ↦ h⁻¹)
      (⨅ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2},
        comap (fun h ↦ h p.val.1 * (h p.val.2)⁻¹) (cocompact G)) = mixingConfigurations G k := by
    have hinv : (fun h : Fin (k + 1) → G ↦ h⁻¹) ∘ (fun h ↦ h⁻¹) = id := funext inv_inv
    rw [map_eq_comap_of_inverse hinv hinv, mixingConfigurations_def, comap_iInf]
    congr! 2 with p
    rw [comap_comap]
    congr 1
    funext h
    simp
  refine forall₂_congr fun A _ ↦ ?_
  rw [← hmap, tendsto_map'_iff]
  simp only [Function.comp_def, Pi.inv_apply, preimage_smul]

/-- **Extending a spreading configuration.** In a noncompact topological group, a spreading
configuration of `k + 1` elements is the restriction of a spreading configuration of `k + 2`
elements: the configuration filter of order `k` is below the image of that of order `k + 1` under
forgetting the last element. -/
@[to_additive addMixingConfigurations_le_map_init /-- **Extending a spreading configuration.** In
a noncompact additive topological
group, a spreading configuration of `k + 1` elements is the restriction of a spreading
configuration of `k + 2` elements. -/]
theorem mixingConfigurations_le_map_init [IsTopologicalGroup G] [NoncompactSpace G] :
    mixingConfigurations G k ≤ (mixingConfigurations G (k + 1)).map Fin.init := by
  intro S hS
  rw [mem_map, mixingConfigurations_def, mem_iInf_of_finite] at hS
  obtain ⟨t, ht, hSt⟩ := hS
  choose u hu hut using fun p ↦ mem_comap.1 (ht p)
  choose K hK hKu using fun p ↦ mem_cocompact.1 (hu p)
  let pin (p : {p : Fin (k + 1) × Fin (k + 1) // p.1 ≠ p.2}) :
      {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} :=
    ⟨(p.val.1.castSucc, p.val.2.castSucc), fun h ↦ p.property (Fin.castSucc_injective _ h)⟩
  let pl (i : Fin (k + 1)) : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} :=
    ⟨(i.castSucc, Fin.last _), (Fin.castSucc_lt_last i).ne⟩
  let pr (i : Fin (k + 1)) : {p : Fin (k + 2) × Fin (k + 2) // p.1 ≠ p.2} :=
    ⟨(Fin.last _, i.castSucc), (Fin.castSucc_lt_last i).ne'⟩
  rw [mixingConfigurations_def]
  refine mem_of_superset (iInter_mem.2 fun p ↦ mem_iInf_of_mem p
    (preimage_mem_comap (hK (pin p)).compl_mem_cocompact)) fun g hg ↦ ?_
  simp only [mem_iInter, mem_preimage, mem_compl_iff] at hg
  have hL : IsCompact (⋃ i, (g i • K (pl i)) ∪ g i • (K (pr i))⁻¹) :=
    isCompact_iUnion fun i ↦ ((hK (pl i)).smul (g i)).union ((hK (pr i)).inv.smul (g i))
  obtain ⟨h, hh⟩ := (ne_univ_iff_exists_notMem _).1 hL.ne_univ
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hh
  suffices hg' : (Fin.snoc g h : Fin (k + 2) → G) ∈ Fin.init ⁻¹' S by
    simpa only [mem_preimage, Fin.init_snoc] using hg'
  rw [hSt, mem_iInter]
  rintro ⟨⟨i, j⟩, hij⟩
  refine hut _ (hKu _ ?_)
  simp only [mem_compl_iff]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (hij rfl).elim
    | cast j =>
      have := (hh j).2
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, Set.mem_inv] at this
      simpa [pr, mul_inv_rev] using this
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have := (hh i).1
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at this
      simpa [pl] using this
    | cast j => simpa [pin] using hg ⟨(i, j), fun h : i = j ↦ hij (by simp [h])⟩

/-- **Lower orders.** For an action of a noncompact topological group on a probability space,
mixing of order `k + 1` implies mixing of order `k`. -/
@[to_additive /-- **Lower orders.** For an additive action of a noncompact topological group on a
probability space, mixing of order `k + 1` implies mixing of order `k`. -/]
theorem IsMixingOfOrderSMul.of_succ [IsTopologicalGroup G] [NoncompactSpace G]
    [IsProbabilityMeasure μ] (h : IsMixingOfOrderSMul G X μ (k + 1)) :
    IsMixingOfOrderSMul G X μ k := by
  intro A hA
  have hA' : ∀ i, MeasurableSet ((Fin.snoc A univ : Fin (k + 2) → Set X) i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using hA i
  have key := h hA'
  have hset (g : Fin (k + 2) → G) :
      ⋂ i, g i • (Fin.snoc A univ : Fin (k + 2) → Set X) i = ⋂ i, Fin.init g i • A i := by
    ext x
    simp only [mem_iInter]
    rw [Fin.forall_fin_succ']
    simp [Fin.init, smul_set_univ]
  rw [Fin.prod_univ_castSucc] at key
  simp only [hset, Fin.snoc_castSucc, Fin.snoc_last, probReal_univ, mul_one] at key
  refine Tendsto.mono_left ?_ mixingConfigurations_le_map_init
  simp only [tendsto_map'_iff, Function.comp_def]
  exact key

/-- **Mixing of order `k` passes to factors.** If `π` is a factor map of measurable actions and
the source action is mixing of order `k`, so is the target action. -/
@[to_additive /-- **Mixing of order `k` passes to factors.**
If `π` is a factor map of measurable additive actions and the source action is mixing of order
`k`, so is the target action. -/]
theorem IsFactorMapSMul.isMixingOfOrderSMul [MulAction G Y] [MeasurableSpace Y] {ν : Measure Y}
    [MeasurableConstSMul G Y] {π : X → Y}
    (hπ : IsFactorMapSMul G π μ ν) (h : IsMixingOfOrderSMul G X μ k) :
    IsMixingOfOrderSMul G Y ν k := by
  intro B hB
  have hmp := hπ.measurePreserving
  have hset (g : Fin (k + 1) → G) :
      ν.real (⋂ i, g i • B i) = μ.real (⋂ i, g i • π ⁻¹' B i) := by
    rw [← hmp.measureReal_preimage
      (MeasurableSet.iInter fun i ↦ (hB i).const_smul (g i)).nullMeasurableSet, preimage_iInter]
    refine measureReal_congr (EventuallyEqSet.iInter fun i ↦ ?_)
    rw [← preimage_smul_inv, ← preimage_smul_inv, ← preimage_comp, ← preimage_comp]
    exact ((hπ.comp_smul_ae_eq (g i)⁻¹).preimage (B i)).symm
  simp only [hset, ← hmp.measureReal_preimage (hB _).nullMeasurableSet]
  exact h fun i ↦ (hB i).preimage hmp.measurable

/-- For a finite measure, two arbitrary sets differ in real measure by at most the real measure of
their symmetric difference. -/
private theorem abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure [IsFiniteMeasure μ]
    (s t : Set X) : |μ.real s - μ.real t| ≤ μ.real (s ∆ t) := by
  have key (s t : Set X) : μ.real s ≤ μ.real t + μ.real (s ∆ t) :=
    (measureReal_mono fun x hx ↦ by
      by_cases ht : x ∈ t
      exacts [.inl ht, .inr (.inl ⟨hx, ht⟩)]).trans (measureReal_union_le t (s ∆ t))
  rw [abs_sub_le_iff]
  constructor
  · linarith [key s t]
  · have := key t s
    rw [symmDiff_comm] at this
    linarith

/-- The intersections of two finite families of sets differ in measure by at most the sum of the
measures of the pointwise symmetric differences. -/
private theorem abs_measureReal_iInter_sub_le {ι : Type*} [Fintype ι] [IsFiniteMeasure μ]
    (s t : ι → Set X) : |μ.real (⋂ i, s i) - μ.real (⋂ i, t i)| ≤ ∑ i, μ.real (s i ∆ t i) := by
  refine (abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure _ _).trans
    ((measureReal_mono fun x hx ↦ ?_).trans (measureReal_iUnion_fintype_le _))
  simp only [mem_symmDiff, mem_iInter, not_forall] at hx
  simp only [mem_iUnion, mem_symmDiff]
  rcases hx with ⟨hxs, i, hxt⟩ | ⟨hxt, i, hxs⟩
  exacts [⟨i, .inl ⟨hxs i, hxt⟩⟩, ⟨i, .inr ⟨hxt i, hxs⟩⟩]

/-- **Testing mixing of order `k` on a generating ring of sets.** Let `μ` be an invariant finite
measure, and let `C` be a ring of sets generating the σ-algebra and covering the space up to a
null set by countably many members. If the defining limit of mixing of order `k` holds whenever
all `A₀, …, A_k` lie in `C`, the action is mixing of order `k`. -/
@[to_additive /-- **Testing mixing of order `k` on a generating ring of sets.** Let `μ` be an
invariant finite measure for an additive action, and let `C` be a ring of sets generating the
σ-algebra and covering the space up to a null set by countably many members. If the defining limit
of mixing of order `k` holds whenever all `A₀, …, A_k` lie in `C`, the action is mixing of order
`k`. -/]
theorem IsMixingOfOrderSMul.of_isSetRing [SMulInvariantMeasure G X μ] [IsFiniteMeasure μ]
    {C : Set (Set X)} (hC : IsSetRing C)
    (hcover : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (h : ∀ ⦃A : Fin (k + 1) → Set X⦄, (∀ i, A i ∈ C) →
      Tendsto (fun g : Fin (k + 1) → G ↦ μ.real (⋂ i, g i • A i)) (mixingConfigurations G k)
        (𝓝 (∏ i, μ.real (A i)))) :
    IsMixingOfOrderSMul G X μ k := by
  intro A hA
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Every factor of the products is at most `c`, so they move by at most `c ^ k` times the sum of
  -- the approximation errors.
  set c : ℝ := max 1 (μ.real univ)
  have hc : 1 ≤ c ^ k := one_le_pow₀ (le_max_left _ _)
  have hδ : 0 < ε / (3 * (k + 1) * c ^ k) := by positivity
  choose B hBC hBA using fun i ↦ exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC hcover
    hgen (hA i) (ENNReal.ofReal_pos.2 hδ)
  have herr : c ^ k * ∑ i, μ.real (B i ∆ A i) < ε / 3 := by
    calc c ^ k * ∑ i, μ.real (B i ∆ A i)
        < c ^ k * ∑ _i : Fin (k + 1), ε / (3 * (k + 1) * c ^ k) := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            ENNReal.toReal_lt_of_lt_ofReal (hBA i)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          push_cast
          ring
  have hsum : 0 ≤ ∑ i, μ.real (B i ∆ A i) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  filter_upwards [Metric.tendsto_nhds.1 (h hBC) (ε / 3) (by positivity)] with g hg
  have h₁ : |μ.real (⋂ i, g i • A i) - μ.real (⋂ i, g i • B i)| ≤
      c ^ k * ∑ i, μ.real (B i ∆ A i) := by
    refine (abs_measureReal_iInter_sub_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (le_mul_of_one_le_left hsum hc)
    rw [← smul_set_symmDiff, measureReal_def, measure_smul, symmDiff_comm, ← measureReal_def]
  have h₃ : |∏ i, μ.real (B i) - ∏ i, μ.real (A i)| ≤ c ^ k * ∑ i, μ.real (B i ∆ A i) := by
    have hle (s : Set X) : ‖μ.real s‖ ≤ c := by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ s)).trans (le_max_right _ _)
    have := norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ (a := fun i ↦ μ.real (B i))
      (b := fun i ↦ μ.real (A i)) (fun i _ ↦ hle _) fun i _ ↦ hle _
    simp only [Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      abs_measureReal_sub_le_measureReal_symmDiff_of_isFiniteMeasure _ _) (by positivity))
  rw [Real.dist_eq] at hg ⊢
  calc |μ.real (⋂ i, g i • A i) - ∏ i, μ.real (A i)|
      ≤ |μ.real (⋂ i, g i • A i) - μ.real (⋂ i, g i • B i)| +
          (|μ.real (⋂ i, g i • B i) - ∏ i, μ.real (B i)| +
            |∏ i, μ.real (B i) - ∏ i, μ.real (A i)|) :=
        (abs_sub_le _ _ _).trans (add_le_add_right (abs_sub_le _ _ _) _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        gcongr
        exacts [h₁.trans_lt herr, h₃.trans_lt herr]
    _ = ε := by ring

end TauCeti

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {G X Y : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [MulAction G Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableConstSMul G X] [MeasurableConstSMul G Y]
  {μ : Measure X} {ν : Measure Y} {e : X ≃ᵐ Y} {k : ℕ}

/-- **Mixing of order `k` is invariant under isomorphism.** Along an equivariant
measure-preserving measurable equivalence, the target action is mixing of order `k` exactly when
the source action is. -/
@[to_additive /-- **Mixing of order `k` is invariant under
isomorphism.** Along an equivariant measure-preserving measurable equivalence, the target additive
action is mixing of order `k` exactly when the source action is. -/]
theorem isMixingOfOrderSMul_iff (he : MeasurePreserving e μ ν)
    (h : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    IsMixingOfOrderSMul G Y ν k ↔ IsMixingOfOrderSMul G X μ k :=
  ⟨(IsFactorMapSMul.of_measurableEquiv_symm he h).isMixingOfOrderSMul,
    (IsFactorMapSMul.of_map_smul he h).isMixingOfOrderSMul⟩

end MeasureTheory.MeasurePreserving
