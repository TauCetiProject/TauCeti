/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.HasLaw

/-!
# Basic criteria for independence

A dependent family of random variables is independent if all but at most one coordinate are
almost surely constant; no measurability assumption or restriction on the index type is needed
(`TauCeti.Probability.iIndepFun_of_ae_eq_const_outside_subsingleton`).

For a family indexed by a linear order, successive independence gives joint independence: if the
coordinates after each time are jointly independent of the coordinate at that time, then all
coordinates are mutually independent (`TauCeti.Probability.iIndepFun_of_indep_iSup_comap`).

Under a zero or probability measure `P`, a random variable `Z` is independent of a σ-algebra `m`
whenever restricting `P` to every `m`-measurable event `A` (or `A ∩ F` for an almost-surely holding
event `F`) gives `Z` the scalar-multiple law `P A • ν` (respectively `P (A ∩ F) • ν`): see
`ProbabilityTheory.indep_comap_of_forall_hasLaw_restrict` and
`ProbabilityTheory.indep_comap_of_forall_hasLaw_restrict_inter`. The converse is
`ProbabilityTheory.Indep.hasLaw_restrict`.

Two independent random variables almost surely differ when the law of the second one has no
point masses (`ProbabilityTheory.IndepFun.ae_ne`). So the values of a countable family of pairwise
independent random variables whose laws have no point masses are almost surely pairwise distinct
(`ProbabilityTheory.ae_injective_of_pairwise_indepFun`,
`ProbabilityTheory.ae_injective_of_pairwise_indepFun_of_identDistrib`).

Two independent σ-algebras, and in particular two independent functions, force a finite measure to
be zero or a probability measure (`ProbabilityTheory.Indep.isZeroOrProbabilityMeasure`,
`ProbabilityTheory.IndepFun.isZeroOrProbabilityMeasure`), and under a measure of infinite total
mass all their measurable cells and preimages have real mass zero
(`ProbabilityTheory.IndepFun.measureReal_inter_preimage_eq_zero_of_measure_univ_eq_top`,
`ProbabilityTheory.IndepFun.measureReal_preimage_eq_zero_of_measure_univ_eq_top`).
A function into a nonempty countably separated measurable space that is independent of itself is
almost everywhere constant, under any measure (`ProbabilityTheory.IndepFun.exists_ae_eq_const`).
For an arbitrary codomain, a random variable whose law gives some set a finite mass other than `0`
and `1` is not independent of itself (`ProbabilityTheory.HasLaw.not_indepFun_self`). For instance,
the second coordinate of a product `P.prod ν` with the fair Bernoulli law `ν = (δ₀ + δ₁) / 2` on
`ℝ` is not independent of itself
(`TauCeti.Probability.not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac`).

An independent, identically distributed family admits a measurable version agreeing almost
everywhere at each index, preserving independence and identical distribution
(`ProbabilityTheory.iIndepFun.exists_measurable_ae_eq_of_identDistrib`). Without identical
distribution, an independent family whose coordinates indexed by a set `s` are almost everywhere
measurable agrees almost everywhere on `s` with a measurable independent family that is constant
off `s` (`ProbabilityTheory.iIndepFun.exists_measurable_ae_eq`). Preimages of measurable sets
under the coordinates of an independent family are independent events, whether or not the
coordinates are measurable (`ProbabilityTheory.iIndepFun.iIndepSet_preimage`).
For a finite family of independent null-measurable events, the probability of avoiding all of them
is the product of their individual avoidance probabilities
(`ProbabilityTheory.iIndepSet.measureReal_iInter_compl_eq_prod`).

Under a finite measure, two measurable random variables with countably many values are independent
as soon as every cell `f ⁻¹' {a} ∩ g ⁻¹' {b}` has the product mass of `f ⁻¹' {a}` and `g ⁻¹' {b}`
(`TauCeti.Probability.indepFun_of_measureReal_preimage_singleton_inter_eq_mul`).
For two almost everywhere measurable functions under a finite measure with values in
second-countable linearly ordered spaces with the order topology and Borel σ-algebra,
it suffices to check the product formula on closed lower quadrants
(`AEMeasurable.indepFun_of_measureReal_le_le_eq_mul`).

Independence within rows also gives a union bound for row counts. For a finite array of events
whose rows consist of independent events of measure at most `p`, the measure that some row
contains at least `q` occurring events is at most `p ^ q` times the sum over rows of the number of
`q`-element subsets of the row indices (`TauCeti.Probability.measure_exists_le_card_filter_mem_le`).
No separate `[IsProbabilityMeasure μ]` argument is needed: whenever some row is nonempty, its
independence hypothesis already makes `μ` a probability measure. For rows of independent random
variables of length at most `N`, the measure that some row has at least `q` entries of norm above
`R` is at most `card ι * N ^ q * τ ^ q`, where `τ` bounds each entry tail
(`TauCeti.Probability.measure_exists_le_card_filter_lt_norm_le`).

If each event `B k` is independent of the event `{σ = k}`, where `σ` is a random index with
countably many values, then the event `B σ` is at most as likely as the most likely of the `B k`
(`TauCeti.Probability.measure_mem_le_of_indepSet`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (β i)] {μ : Measure Ω}

open scoped Classical in
/-- If the intersection of `A` with any `q` distinct events in a row has mass at most `c`,
the mass of `A` occurring together with at least `q` successes in some row is at most `c`
times the total number of `q`-subsets of the rows. -/
theorem measure_inter_exists_le_card_filter_mem_le {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] (A : Set Ω) (E : (i : ι) → κ i → Set Ω) (q : ℕ) {c : ℝ≥0∞}
    (hc : ∀ i (S : Finset (κ i)), S.card = q → μ (A ∩ ⋂ j ∈ S, E i j) ≤ c) :
    μ (A ∩ {ω | ∃ i, q ≤ (Finset.univ.filter fun j ↦ ω ∈ E i j).card}) ≤
      ∑ i, ((Fintype.card (κ i)).choose q : ℝ≥0∞) * c := by
  let U (i : ι) := ⋃ S ∈ (Finset.univ : Finset (κ i)).powersetCard q, A ∩ ⋂ j ∈ S, E i j
  have hcover : A ∩ {ω | ∃ i, q ≤ (Finset.univ.filter fun j ↦ ω ∈ E i j).card} ⊆ ⋃ i, U i := by
    rintro ω ⟨hA, i, hi⟩
    obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq hi
    refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨S, Finset.mem_powersetCard.2 ⟨
      Finset.subset_univ _, hcard⟩, hA, ?_⟩⟩
    exact mem_iInter₂.2 fun j hj ↦ (Finset.mem_filter.1 (hsub hj)).2
  refine ((measure_mono hcover).trans (measure_iUnion_fintype_le μ U)).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _S ∈ (Finset.univ : Finset (κ i)).powersetCard q, c :=
      Finset.sum_le_sum fun S hS ↦ hc i S (Finset.mem_powersetCard.1 hS).2
    _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul]

open scoped Classical in
/-- For a finite array of events, each row consisting of independent events with measures at
most `p`, the measure that some row contains at least `q` occurring events is bounded by
`p ^ q` times the sum, over rows, of the number of `q`-element subsets of entry indices
in that row. -/
theorem measure_exists_le_card_filter_mem_le {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] (E : (i : ι) → κ i → Set Ω) (hE : ∀ i, iIndepSet (E i) μ)
    {p : ℝ≥0∞} (hp : ∀ i j, μ (E i j) ≤ p) (q : ℕ) :
    μ {ω | ∃ i, q ≤ (Finset.univ.filter fun j ↦ ω ∈ E i j).card} ≤
      ∑ i, ((Fintype.card (κ i)).choose q : ℝ≥0∞) * p ^ q := by
  simpa only [univ_inter] using
    (measure_inter_exists_le_card_filter_mem_le univ E q fun i S hS ↦ by
      rw [univ_inter, (hE i).meas_biInter, ← hS, ← Finset.prod_const]
      exact Finset.prod_le_prod fun j _ ↦ hp i j)

/-- **An event chosen at random, independently of the choice.** Let `σ` be a random index in a
countable type such that every event `{σ = k}` is measurable. For every value `k` of `σ`, let
the event `B k` be independent of `{σ = k}` and have measure at most `η`. Then the event
`ω ∈ B (σ ω)` has measure at most `η`. The sets `B k` need not be measurable. -/
theorem measure_mem_le_of_indepSet {κ : Type*} [Countable κ] {σ : Ω → κ}
    (hσ : ∀ k, MeasurableSet (σ ⁻¹' {k})) {B : κ → Set Ω} {η : ℝ≥0∞}
    (hind : ∀ k ∈ range σ, IndepSet (B k) (σ ⁻¹' {k}) μ) (hB : ∀ k ∈ range σ, μ (B k) ≤ η) :
    μ {ω | ω ∈ B (σ ω)} ≤ η := by
  let S : ℝ≥0∞ := ⨆ k ∈ range σ, μ (B k)
  -- Independence makes the total mass act as `1` on `S`.
  have hS : S * μ univ = S := by
    simp only [S, ENNReal.iSup_mul]
    refine iSup_congr fun k ↦ iSup_congr fun hk ↦ ?_
    simpa using ((Indep_iff _ _ _).1 (hind k hk) (B k) univ
      (MeasurableSpace.measurableSet_generateFrom rfl) .univ).symm
  calc μ {ω | ω ∈ B (σ ω)} ≤ μ (⋃ k, B k ∩ σ ⁻¹' {k}) :=
        measure_mono fun ω hω ↦ mem_iUnion.2 ⟨σ ω, hω, rfl⟩
    _ ≤ ∑' k, μ (B k ∩ σ ⁻¹' {k}) := measure_iUnion_le _
    _ ≤ ∑' k, S * μ (σ ⁻¹' {k}) := by
        refine tsum_le_tsum fun k ↦ ?_
        by_cases hk : k ∈ range σ
        · rw [(hind k hk).measure_inter_eq_mul]
          gcongr
          exact le_iSup₂_of_le k hk le_rfl
        · simp [preimage_singleton_eq_empty.2 hk]
    _ = S * μ univ := by
        rw [ENNReal.tsum_mul_left, ← tsum_univ,
          tsum_measure_preimage_singleton countable_univ fun k _ ↦ hσ k, preimage_univ]
    _ ≤ η := hS.trans_le (iSup₂_le hB)

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- An independent restriction remains independent when the other coordinates are almost
surely constant. The constants and the exceptional null sets may depend on the coordinate. -/
theorem _root_.ProbabilityTheory.iIndepFun.of_subtype_of_ae_eq_const_outside
    {f : ∀ i, Ω → β i} {s : Set ι}
    (h : iIndepFun (fun i : s ↦ f i.val) μ)
    (hf : ∀ i ∉ s, ∃ c, f i =ᵐ[μ] fun _ ↦ c) : iIndepFun f μ := by
  classical
  have := h.isProbabilityMeasure
  let g (i : ι) : Ω → β i :=
    if hi : i ∈ s then f i else fun _ ↦ (hf i hi).choose
  have hfg (i : ι) : f i =ᵐ[μ] g i := by
    dsimp [g]
    split_ifs with hi
    · exact Filter.EventuallyEq.rfl
    · exact (hf i hi).choose_spec
  suffices hg : iIndepFun g μ from hg.congr (fun i ↦ (hfg i).symm)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  by_cases hbad : ∃ i ∈ S, ∃ c, g i = (fun _ ↦ c) ∧ c ∉ sets i
  · obtain ⟨i, hi, c, hgi, hci⟩ := hbad
    have hempty : g i ⁻¹' sets i = ∅ := by simp [hgi, hci]
    have hInter : (⋂ j ∈ S, g j ⁻¹' sets j) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have := Set.mem_iInter₂.mp hω i hi
        simp only [hempty, Set.mem_empty_iff_false] at this
    rw [hInter, measure_empty]
    exact (Finset.prod_eq_zero hi (by rw [hempty, measure_empty])).symm
  have hfull (i : ι) (hi : i ∈ S) (hsi : i ∉ s) : g i ⁻¹' sets i = Set.univ := by
    have hg : g i = fun _ ↦ (hf i hsi).choose := by simp [g, hsi]
    have hci : (hf i hsi).choose ∈ sets i := by
      by_contra hn
      exact hbad ⟨i, hi, _, hg, hn⟩
    simp [hg, hci]
  let T := S.subtype (· ∈ s)
  have h' := h.measure_inter_preimage_eq_mul T (sets := fun i ↦ sets i)
    (fun i hi ↦ hs i (Finset.mem_subtype.mp hi))
  have hInter : (⋂ j ∈ S, g j ⁻¹' sets j) = ⋂ j ∈ T, f j.val ⁻¹' sets j := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    refine ⟨fun hw i hi ↦ ?_, fun hw i hi ↦ ?_⟩
    · simpa [g, i.property] using hw i (Finset.mem_subtype.mp hi)
    · by_cases his : i ∈ s
      · simpa [g, his] using hw ⟨i, his⟩ (Finset.mem_subtype.mpr hi)
      · have hmem : ω ∈ g i ⁻¹' sets i := (hfull i hi his).symm ▸ Set.mem_univ ω
        exact hmem
  rw [hInter, h']
  calc
    _ = ∏ j ∈ S.filter (· ∈ s), μ (f j ⁻¹' sets j) := Finset.prod_subtype_eq_prod_filter _
    _ = ∏ j ∈ S.filter (· ∈ s), μ (g j ⁻¹' sets j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g, (Finset.mem_filter.mp hj).2]
    _ = _ := Finset.prod_subset (Finset.filter_subset _ _) fun j hj hjs ↦ by
      rw [hfull j hj (fun hjs' ↦ hjs (Finset.mem_filter.mpr ⟨hj, hjs'⟩)), measure_univ]

/-- A family is independent if its coordinates are almost surely constant outside a subsingleton
set of indices. The constants and the exceptional null sets may depend on the coordinate. -/
theorem iIndepFun_of_ae_eq_const_outside_subsingleton {f : ∀ i, Ω → β i} {s : Set ι}
    (hs : s.Subsingleton) (hf : ∀ i ∉ s, ∃ c, f i =ᵐ[μ] fun _ => c) :
    iIndepFun f μ := by
  let : Subsingleton s := ⟨fun i j ↦ Subtype.ext (hs i.property j.property)⟩
  exact (iIndepFun.of_subsingleton (f := fun i : s ↦ f i.val)).of_subtype_of_ae_eq_const_outside hf

/-- **Successive independence gives joint independence.** If for every `k ∈ s` the coordinates of
`s` after time `k` are jointly independent of `Xₖ`, then the coordinates of `s` are mutually
independent. The coordinates need not be measurable. This is a converse of
`TauCeti.indep_iSup_comap_of_iIndepFun`; for coordinates adapted to a filtration `ℱ`, with future
independent of `ℱₖ`, see `TauCeti.iIndepFun_of_indep_iSup_comap_filtration`. -/
theorem iIndepFun_of_indep_iSup_comap [LinearOrder ι] {X : ∀ i, Ω → β i} {s : Set ι}
    (hfut : ∀ k ∈ s, Indep (⨆ (j) (_ : j ∈ s) (_ : k < j),
      MeasurableSpace.comap (X j) inferInstance) (MeasurableSpace.comap (X k) inferInstance) μ) :
    iIndepFun (fun j : s ↦ X j) μ := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S A hA ↦ ?_
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a T ha ih =>
    -- The event at the first time `a` depends on `X a`; the others depend on the future.
    have hfirst : MeasurableSet[MeasurableSpace.comap (X a) inferInstance] (X a ⁻¹' A a) :=
      ⟨A a, hA a (Finset.mem_insert_self a T), rfl⟩
    have hrest : MeasurableSet[⨆ (j) (_ : j ∈ s) (_ : (a : ι) < j),
        MeasurableSpace.comap (X j) inferInstance] (⋂ j ∈ T, X j ⁻¹' A j) :=
      .biInter T.countable_toSet fun j hj ↦
        have hle : MeasurableSpace.comap (X j) inferInstance ≤
            ⨆ (j) (_ : j ∈ s) (_ : (a : ι) < j), MeasurableSpace.comap (X j) inferInstance :=
          le_iSup₂_of_le (j : ι) j.property (le_iSup_of_le (ha j hj) le_rfl)
        hle _ ⟨A j, hA j (Finset.mem_insert_of_mem hj), rfl⟩
    rw [Finset.set_biInter_insert, Finset.prod_insert fun h ↦ (ha a h).false, Set.inter_comm,
      (Indep_iff _ _ μ).1 (hfut a a.property) _ _ hrest hfirst,
      ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj), mul_comm]

end TauCeti.Probability

namespace ProbabilityTheory

open Set

variable {Ω β : Type*} [MeasurableSpace β]

/-- Under a zero or probability measure `P`, if restricting `P` to every event `A` of a σ-algebra
`m` gives `Z` the law `P A • ν`, then `Z` is independent of `m`. Measurability of `Z` in the ambient
σ-algebra is not required beyond the almost-everywhere measurability carried by `HasLaw`, and `m`
need not be contained in the ambient σ-algebra. -/
theorem indep_comap_of_forall_hasLaw_restrict {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {ν : Measure β} {Z : Ω → β}
    (h : ∀ A, MeasurableSet[m] A → HasLaw Z (P A • ν) (P.restrict A)) :
    Indep (.comap Z inferInstance) m P := by
  rcases eq_zero_or_isProbabilityMeasure P with rfl | hP
  · simp [Indep_iff]
  have hZ : HasLaw Z ν P := by simpa using h univ .univ
  rw [Indep_iff]
  rintro _ A ⟨C, hC, rfl⟩ hA
  have hZA := h A hA
  calc
    P (Z ⁻¹' C ∩ A) = P.restrict A (Z ⁻¹' C) :=
      (Measure.restrict_apply₀ (hZA.aemeasurable.nullMeasurableSet_preimage hC)).symm
    _ = Measure.map Z (P.restrict A) C :=
      (Measure.map_apply_of_aemeasurable hZA.aemeasurable hC).symm
    _ = (P A • ν) C := by rw [hZA.map_eq]
    _ = ν C * P A := by simp [mul_comm]
    _ = Measure.map Z P C * P A := by rw [hZ.map_eq]
    _ = P (Z ⁻¹' C) * P A := by rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable hC]

/-- If `Z` is independent of a σ-algebra `m` and has law `ν` under `P`, then restricting `P` to
an event `A` of `m` gives `Z` the law `P A • ν`. This is the converse of
`ProbabilityTheory.indep_comap_of_forall_hasLaw_restrict`, for an arbitrary measure `P`. -/
theorem Indep.hasLaw_restrict {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {ν : Measure β}
    {Z : Ω → β} (h : Indep (.comap Z inferInstance) m P) (hZ : HasLaw Z ν P) {A : Set Ω}
    (hA : MeasurableSet[m] A) : HasLaw Z (P A • ν) (P.restrict A) where
  aemeasurable := hZ.aemeasurable.restrict
  map_eq := by
    ext C hC
    rw [Measure.map_apply_of_aemeasurable hZ.aemeasurable.restrict hC,
      Measure.restrict_apply₀ (hZ.aemeasurable.restrict.nullMeasurableSet_preimage hC),
      (Indep_iff _ _ _).1 h _ A ⟨C, hC, rfl⟩ hA, ← hZ.map_eq, smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable hC, mul_comm]

/-- Under a zero or probability measure, restricted scalar-multiple laws on `A ∩ F` for every
`m`-event `A` and an almost-surely holding event `F` imply that `Z` is independent of `m`. -/
theorem indep_comap_of_forall_hasLaw_restrict_inter {m _ : MeasurableSpace Ω} {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {ν : Measure β} {Z : Ω → β} {F : Set Ω}
    (hF : ∀ᵐ ω ∂P, ω ∈ F)
    (h : ∀ A, MeasurableSet[m] A → HasLaw Z (P (A ∩ F) • ν) (P.restrict (A ∩ F))) :
    Indep (.comap Z inferInstance) m P :=
  indep_comap_of_forall_hasLaw_restrict fun A hA ↦ (h A hA).of_restrict_inter_of_ae_mem hF

/-- Every independent, identically distributed family of random variables admits a measurable
version agreeing almost everywhere at each index, preserving independence, identical distribution
within the family, and identical distribution with each original coordinate. -/
theorem iIndepFun.exists_measurable_ae_eq_of_identDistrib {Ω ι α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {X : ι → Ω → α} {i₀ : ι}
    (hindep : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X i₀) P P) :
    ∃ X' : ι → Ω → α, (∀ i, Measurable (X' i)) ∧ (∀ i, X i =ᵐ[P] X' i) ∧
      iIndepFun X' P ∧ (∀ i, IdentDistrib (X' i) (X' i₀) P P) ∧
      ∀ i, IdentDistrib (X' i) (X i) P P := by
  let X' : ι → Ω → α := fun i ↦ (hid i).aemeasurable_fst.mk (X i)
  have hX'_ae (i : ι) : X i =ᵐ[P] X' i := (hid i).aemeasurable_fst.ae_eq_mk
  refine ⟨X', fun i ↦ (hid i).aemeasurable_fst.measurable_mk, hX'_ae, hindep.congr hX'_ae,
    fun i ↦ ((hid i).aemeasurable_fst.identDistrib_mk.symm.trans (hid i)).trans
      (hid i₀).aemeasurable_fst.identDistrib_mk,
    fun i ↦ (hid i).aemeasurable_fst.identDistrib_mk.symm⟩

/-- An independent family whose coordinates with index in `s` are almost everywhere measurable
admits a measurable independent family agreeing with it almost everywhere at each index of `s`
and equal to the constant `c` at every index outside `s`. No measurability is assumed outside
`s`. -/
theorem iIndepFun.exists_measurable_ae_eq {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ι → Ω → α} (hindep : iIndepFun X P) {s : Set ι}
    (hX : ∀ i ∈ s, AEMeasurable (X i) P) (c : α) :
    ∃ X' : ι → Ω → α, (∀ i, Measurable (X' i)) ∧ (∀ i ∈ s, X i =ᵐ[P] X' i) ∧
      (∀ i ∉ s, X' i = fun _ ↦ c) ∧ iIndepFun X' P := by
  classical
  let X' : ι → Ω → α := fun i ↦ if hi : i ∈ s then (hX i hi).mk (X i) else fun _ ↦ c
  have hX' (i : ι) (hi : i ∈ s) : X i =ᵐ[P] X' i := by
    simpa [X', hi] using (hX i hi).ae_eq_mk
  have hX'c (i : ι) (hi : i ∉ s) : X' i = fun _ ↦ c := by simp [X', hi]
  refine ⟨X', fun i ↦ ?_, hX', hX'c, (hindep.comp (fun i (x : α) ↦ if i ∈ s then x else c)
    fun i ↦ ?_).congr fun i ↦ ?_⟩
  · by_cases hi : i ∈ s
    · simpa [X', hi] using (hX i hi).measurable_mk
    · simp [hX'c i hi]
  · by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte] <;> fun_prop
  · by_cases hi : i ∈ s
    · simpa [hi, Function.comp_def] using hX' i hi
    · simp [hi, hX'c i hi, Function.comp_def]

/-- Preimages of measurable sets under the coordinates of an independent family are independent
events. The coordinates need not be measurable, so these events need not be measurable in the
ambient σ-algebra. -/
theorem iIndepFun.iIndepSet_preimage {Ω ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {f : ∀ i, Ω → β i} (h : iIndepFun f P)
    {s : ∀ i, Set (β i)} (hs : ∀ i, MeasurableSet (s i)) :
    iIndepSet (fun i ↦ f i ⁻¹' s i) P := by
  rw [iIndepSet_iff_iIndep]
  exact iIndep_of_iIndep_of_le h.iIndep fun i ↦ MeasurableSpace.generateFrom_singleton_le <|
    MeasurableSpace.measurableSet_comap.2 ⟨s i, hs i, rfl⟩

/-- The probability that none of a finite family of independent null-measurable events occurs
is the product of the probabilities of their complements. -/
theorem iIndepSet.measureReal_iInter_compl_eq_prod {ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} {A : ι → Set Ω} (h : iIndepSet A μ) (hm : ∀ i, NullMeasurableSet (A i) μ) :
    μ.real (⋂ i, (A i)ᶜ) = ∏ i, (1 - μ.real (A i)) := by
  have := h.isProbabilityMeasure
  have hind := (iIndepSet_iff_iIndep _ _).mp h
  rw [measureReal_def, hind.meas_iInter (s := fun i => (A i)ᶜ)
    (fun i => (MeasurableSpace.measurableSet_generateFrom rfl).compl), ENNReal.toReal_prod]
  simp only [← measureReal_def, probReal_compl_eq_one_sub₀ (hm _)]

/-- The first variable of an independent sequence is independent of the sequence of the
remaining ones. -/
theorem _root_.ProbabilityTheory.iIndepFun.indepFun_zero_succ {Ω : Type*} {β : ℕ → Type*}
    [MeasurableSpace Ω] [∀ n, MeasurableSpace (β n)] {P : Measure Ω} {f : ∀ n, Ω → β n}
    (h : iIndepFun f P) (hf : ∀ n, Measurable (f n)) :
    IndepFun (f 0) (fun ω n ↦ f (n + 1) ω) P :=
  (h.indepFun_set {0} (Ici 1) (by simp) hf).comp
    (by fun_prop : Measurable fun z : (i : ({0} : Set ℕ)) → β i ↦ z ⟨0, rfl⟩)
    (by fun_prop : Measurable fun z : (i : Ici (1 : ℕ)) → β i ↦
      fun n ↦ z ⟨n + 1, Nat.le_add_left 1 n⟩)

/-- A finite measure under which two σ-algebras are independent is zero or a probability measure,
since `μ univ = μ univ * μ univ`. -/
theorem Indep.isZeroOrProbabilityMeasure {Ω : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (h : Indep m₁ m₂ μ) : IsZeroOrProbabilityMeasure μ := by
  have huniv : μ univ = μ univ * μ univ := by
    simpa using (Indep_iff _ _ _).1 h univ univ .univ .univ
  refine ⟨(eq_or_ne (μ univ) 0).imp_right fun h0 ↦ ?_⟩
  exact (ENNReal.mul_eq_left h0 (measure_ne_top μ univ)).mp huniv.symm

/-- Two independent functions under a finite measure force the measure to be zero or a
probability measure, since `μ univ = μ univ * μ univ`. -/
theorem IndepFun.isZeroOrProbabilityMeasure {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → β} {g : Ω → γ}
    (h : IndepFun f g μ) : IsZeroOrProbabilityMeasure μ :=
  ((IndepFun_iff_Indep _ _ _).1 h).isZeroOrProbabilityMeasure

/-- Under a measure of infinite total mass, two independent functions have cells
`f ⁻¹' s ∩ g ⁻¹' t` of real mass zero: every measurable preimage under `f` has mass `0` or `∞`. -/
theorem IndepFun.measureReal_inter_preimage_eq_zero_of_measure_univ_eq_top {Ω γ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : Ω → γ}
    (h : IndepFun f g μ) (hμ : μ univ = ∞) {s : Set β} {t : Set γ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) : μ.real (f ⁻¹' s ∩ g ⁻¹' t) = 0 := by
  have hf : μ (f ⁻¹' s) = μ (f ⁻¹' s) * ∞ := by
    simpa [hμ] using h.measure_inter_preimage_eq_mul s univ hs .univ
  rw [measureReal_def, h.measure_inter_preimage_eq_mul s t hs ht, ENNReal.toReal_mul, hf,
    ENNReal.toReal_mul_top, zero_mul]

/-- Under a measure of infinite total mass, the measurable preimages under a function independent
of another function have real mass zero. Apply it to `h.symm` for the second function. -/
theorem IndepFun.measureReal_preimage_eq_zero_of_measure_univ_eq_top {Ω γ : Type*}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : Ω → γ}
    (h : IndepFun f g μ) (hμ : μ univ = ∞) {s : Set β} (hs : MeasurableSet s) :
    μ.real (f ⁻¹' s) = 0 := by
  simpa using h.measureReal_inter_preimage_eq_zero_of_measure_univ_eq_top hμ hs .univ

/-- If two functions are independent and the first is a.e. measurable with σ-finite law,
the source measure is finite. Apply this to `h.symm` for the second function. -/
theorem IndepFun.isFiniteMeasure_of_sigmaFinite_map {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {μ : Measure Ω} {f : Ω → β} {g : Ω → γ} [SigmaFinite (μ.map f)]
    (h : IndepFun f g μ) (hf : AEMeasurable f μ) : IsFiniteMeasure μ := by
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have hpos : 0 < μ.map f univ := by
    rw [Measure.map_apply_of_aemeasurable hf .univ, preimage_univ, htop]
    exact ENNReal.zero_lt_top
  obtain ⟨s, hs, -, hpos, hfin⟩ := Measure.exists_subset_measure_lt_top .univ hpos
  have hreal : 0 < (μ.map f).real s := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [map_measureReal_apply_of_aemeasurable hf hs,
    h.measureReal_preimage_eq_zero_of_measure_univ_eq_top htop hs] at hreal
  exact lt_irrefl _ hreal

/-- Two independent random variables almost surely differ when the law of the second one gives
every point mass zero. -/
theorem IndepFun.ae_ne {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β]
    [MeasurableEq β] {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → β} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) [NullSingletonClass (P.map Y)] :
    ∀ᵐ ω ∂P, X ω ≠ Y ω := by
  have hsec (x : β) : P.map Y (Prod.mk x ⁻¹' diagonal β) = 0 := by
    rw [show Prod.mk x ⁻¹' diagonal β = {x} by ext; simp [eq_comm]]
    exact measure_singleton x
  have hdiag : {ω | ¬X ω ≠ Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' diagonal β := by
    ext; simp
  rw [ae_iff, hdiag, ← Measure.map_apply_of_aemeasurable (hX.prodMk hY) measurableSet_diagonal,
    hXY.map_prod_eq_prod_map_map hX hY, Measure.prod_apply measurableSet_diagonal]
  simp [hsec]

/-- The values of a countable family of pairwise independent random variables whose laws give every
point mass zero are almost surely pairwise distinct. -/
theorem ae_injective_of_pairwise_indepFun {Ω ι β : Type*} {mΩ : MeasurableSpace Ω} [Countable ι]
    [MeasurableSpace β] [MeasurableEq β] {P : Measure Ω} [IsFiniteMeasure P] {X : ι → Ω → β}
    (h : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hX : ∀ i, AEMeasurable (X i) P)
    [∀ i, NullSingletonClass (P.map (X i))] :
    ∀ᵐ ω ∂P, Function.Injective (X · ω) := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise]
  exact ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ Filter.eventually_imp_distrib_left.2 fun hij ↦
    (h hij).ae_ne (hX i) (hX j)

/-- The values of a countable family of pairwise independent random variables with the law of `Y`
are almost surely pairwise distinct if `Y` takes every value with probability zero. -/
theorem ae_injective_of_pairwise_indepFun_of_identDistrib {Ω Ω' ι β : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [Countable ι] [MeasurableSpace β]
    [MeasurableEq β] {P : Measure Ω} [IsFiniteMeasure P] {Q : Measure Ω'} {X : ι → Ω → β}
    {Y : Ω' → β} (h : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hid : ∀ i, IdentDistrib (X i) Y P Q) (hY : ∀ y, Q {ω | Y ω = y} = 0) :
    ∀ᵐ ω ∂P, Function.Injective (X · ω) := by
  have (i : ι) : NullSingletonClass (P.map (X i)) := ⟨fun y ↦ by
    rw [(hid i).map_eq, Measure.map_apply_of_aemeasurable (hid i).aemeasurable_snd
      (measurableSet_singleton y)]
    exact hY y⟩
  exact ae_injective_of_pairwise_indepFun h fun i ↦ (hid i).aemeasurable_fst

/-- A function into a nonempty countably separated measurable space that is independent of itself
is almost everywhere constant. No measurability of the function and no finiteness of the measure
are needed: for a measurable `U`, independence gives `μ (f ⁻¹' U) * μ (f ⁻¹' Uᶜ) = 0`. -/
theorem IndepFun.exists_ae_eq_const {Ω : Type*} {mΩ : MeasurableSpace Ω} [Nonempty β]
    [MeasurableSpace.CountablySeparated β] {μ : Measure Ω} {f : Ω → β} (h : IndepFun f f μ) :
    ∃ c, f =ᵐ[μ] fun _ ↦ c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦ ?_
  have h0 : μ (f ⁻¹' U) * μ (f ⁻¹' Uᶜ) = 0 := by
    rw [← h.measure_inter_preimage_eq_mul U Uᶜ hU hU.compl, preimage_compl, inter_compl_self,
      measure_empty]
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact .inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact .inl ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun _ hx ↦ not_not.1 hx)

/-- A random variable whose law gives some set `s` a finite mass other than `0` and `1` is not
independent of itself. The set `s` need not be measurable, and neither the codomain nor the
measure is restricted. -/
theorem HasLaw.not_indepFun_self {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ν : Measure β} {Y : Ω → β} (hY : HasLaw Y ν μ) {s : Set β} (h0 : ν s ≠ 0) (h1 : ν s ≠ 1)
    (htop : ν s ≠ ∞) : ¬ IndepFun Y Y μ := by
  intro h
  -- Independence gives `ν t = ν t * ν t` for the measurable hull `t` of `s`, which has mass `ν s`.
  have ht := measurableSet_toMeasurable ν s
  have hmul := h.measure_inter_preimage_eq_mul _ _ ht ht
  rw [inter_self, ← Measure.map_apply₀ hY.aemeasurable ht.nullMeasurableSet, hY.map_eq,
    measure_toMeasurable] at hmul
  exact h1 ((ENNReal.mul_right_inj h0 htop).1 (by rw [mul_one]; exact hmul.symm))

end ProbabilityTheory

namespace TauCeti.Probability

/-- For the fair Bernoulli law `ν = (δ₀ + δ₁) / 2` on `ℝ`, the new coordinate of `P.prod ν` is not
independent of itself: the event `{snd = 0} ∩ {snd = 0}` has probability `1/2`, while
independence would give `1/4`. -/
theorem not_indepFun_snd_snd_prod_half_smul_dirac_add_dirac {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ¬ IndepFun (Prod.snd : Ω × ℝ → ℝ) Prod.snd
      (P.prod ((2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1))) := by
  have : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : ℝ) + Measure.dirac 1)) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  refine measurePreserving_snd.hasLaw.not_indepFun_self (s := {0}) ?_ ?_ ?_ <;> simp

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddGroup E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- For a finite family of rows of random variables, each row independent and with at most `N`
entries, the measure of the set where some row has at least `q` entries of norm strictly above
`R` is at most `card ι * N ^ q * τ ^ q`, where `τ` bounds the measure of each entry exceeding `R`.
The entries need not be measurable, so this bounds an outer measure in general. -/
theorem measure_exists_le_card_filter_lt_norm_le {κ : ι → Type*} [Fintype ι]
    [∀ i, Fintype (κ i)] {Y : (i : ι) → κ i → Ω → E} (hind : ∀ i, iIndepFun (Y i) μ) (R : ℝ)
    {τ : ℝ≥0∞} (htail : ∀ i j, μ {ω | R < ‖Y i j ω‖} ≤ τ) {N : ℕ}
    (hN : ∀ i, Fintype.card (κ i) ≤ N) (q : ℕ) :
    μ {ω | ∃ i, q ≤ (Finset.univ.filter fun j ↦ R < ‖Y i j ω‖).card} ≤
      Fintype.card ι * (N : ℝ≥0∞) ^ q * τ ^ q := by
  have hE (i : ι) : iIndepSet (fun j ↦ {ω | R < ‖Y i j ω‖}) μ :=
    (hind i).iIndepSet_preimage (s := fun _ ↦ {z : E | R < ‖z‖})
      fun _ ↦ measurableSet_lt measurable_const continuous_norm.measurable
  calc
    _ ≤ μ {ω | ∃ i, q ≤ (Finset.univ.filter fun j ↦ ω ∈ {ω | R < ‖Y i j ω‖}).card} :=
      -- The two filters differ only in their decidability instances.
      measure_mono fun ω ↦ by
        rintro ⟨i, hi⟩
        exact ⟨i, by convert hi⟩
    _ ≤ ∑ i, ((Fintype.card (κ i)).choose q : ℝ≥0∞) * τ ^ q :=
      measure_exists_le_card_filter_mem_le _ hE htail q
    _ ≤ ∑ _i : ι, (N : ℝ≥0∞) ^ q * τ ^ q := by
      gcongr with i
      exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hN i) q)
    _ = _ := by simp [mul_assoc]

end TauCeti.Probability

namespace TauCeti.Probability

variable {Ω α β : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Two measurable random variables with countably many values are independent when the mass of
each cell `f ⁻¹' {a} ∩ g ⁻¹' {b}` is the product of the masses of `f ⁻¹' {a}` and `g ⁻¹' {b}`. -/
theorem indepFun_of_measureReal_preimage_singleton_inter_eq_mul {f : Ω → α} {g : Ω → β}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ a b, μ.real (f ⁻¹' {a} ∩ g ⁻¹' {b}) = μ.real (f ⁻¹' {a}) * μ.real (g ⁻¹' {b})) :
    IndepFun f g μ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.ext_iff_singleton]
  rintro ⟨a, b⟩
  rw [Measure.map_apply (hf.prodMk hg) (measurableSet_singleton _), ← singleton_prod_singleton,
    Measure.prod_prod, Measure.map_apply hf (measurableSet_singleton _),
    Measure.map_apply hg (measurableSet_singleton _), mk_preimage_prod]
  -- The cell identity `h a b` holds in `ℝ`; lift it to `ℝ≥0∞` through the finite masses.
  rw [← ofReal_measureReal, h, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal,
    ofReal_measureReal]

end TauCeti.Probability

open Filter TopologicalSpace in
/-- Under a finite measure, two almost everywhere measurable functions into second-countable
linearly ordered spaces with the order topology and Borel σ-algebra are independent if every
closed lower quadrant has mass equal to the product of the two marginal masses. -/
theorem AEMeasurable.indepFun_of_measureReal_le_le_eq_mul
    {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    [LinearOrder α] [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    [LinearOrder β] [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]
    [MeasurableSpace β] [BorelSpace β] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (h : ∀ x y, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
      P.real {ω | X ω ≤ x} * P.real {ω | Y ω ≤ y}) :
    IndepFun X Y P := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hX hY).mpr
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rw [Subsingleton.elim P 0]
    simp
  have : Nonempty α := hΩ.map X
  have : Nonempty β := hΩ.map Y
  -- Each cofinal sequence gives a countable cover by closed lower rays, even with a top element.
  obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter α)
  obtain ⟨v, hv⟩ := exists_seq_tendsto (atTop : Filter β)
  refine (Measure.prod_eq_generateFrom
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic α)).symm
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic β)).symm
    isPiSystem_Iic isPiSystem_Iic
    ⟨fun n ↦ Iic (u n), fun _ ↦ mem_range_self _, fun _ ↦ measure_lt_top _ _,
      (monotone_Iic.iUnion_comp_tendsto_atTop hu).trans iUnion_Iic⟩
    ⟨fun n ↦ Iic (v n), fun _ ↦ mem_range_self _, fun _ ↦ measure_lt_top _ _,
      (monotone_Iic.iUnion_comp_tendsto_atTop hv).trans iUnion_Iic⟩ ?_).symm
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [← Measure.prod_prod, ← measureReal_eq_measureReal_iff]
  simp only [measureReal_prod_prod,
    map_measureReal_apply_of_aemeasurable (hX.prodMk hY)
      (measurableSet_Iic.prod measurableSet_Iic), mk_preimage_prod,
    map_measureReal_apply_of_aemeasurable hX measurableSet_Iic,
    map_measureReal_apply_of_aemeasurable hY measurableSet_Iic]
  simpa only [← Iic_def, preimage_ofPred_eq, ← ofPred_and] using h x y
