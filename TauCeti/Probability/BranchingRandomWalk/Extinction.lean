/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BranchingRandomWalk.BranchingProperty
import TauCeti.Probability.GaltonWatson.Extinction

/-!
# Extinction of a branching random walk

The extinction event `TauCeti.BranchingRandomWalk.extinction` of the presampled field is the event
that some generation is empty; its probability `q` is the extinction probability. Forgetting
positions, extinction is governed by the number `N` of children of a family, which may be
infinite, through the offspring generating function `f p = 𝔼[p ^ N]`
(`TauCeti.BranchingRandomWalk.offspringPGF`). We read `f` in `[0, ∞]` and define `p ^ N` as the
product of `p` over the occupied slots of the family, so that `p ^ ∞ = 0` for `p < 1` and
`1 ^ ∞ = 1`: on `[0, 1)` the function `f` only sees the event `N < ∞`, and it may jump at one.

Conditioning on the root family, the fields rooted at the children of the root are independent
copies of the field, so the probability that all of them lie in a measurable set `D` is
`f (P D)`, even when the root has infinitely many children
(`TauCeti.BranchingRandomWalk.fieldLaw_setOf_forall_subtree_mem`). Generation `n + 1` is empty
exactly when generation `n` of every child field is, which gives `P(Gₙ = ∅) = f^[n] 0`, and `q` is
the increasing limit of these iterates. It is the least fixed point of `f`.

When the mean number of children exceeds one (possibly being infinite), `q < 1` and `f` lies
strictly below the diagonal on `(q, 1)`, so `q` is the only fixed point of `f` below one. The
proof truncates `N` at a level `K` at which the mean of the truncation still exceeds one: the
generating function of the truncation dominates `f` on `[0, 1]`, and by the theory of
Galton–Watson processes its least fixed point is below one and it lies below the diagonal just to
the left of one. Convexity of `f` on `[0, 1)` transfers this to the whole interval `(q, 1)`.

As a consequence, an event `A` of probability less than one which almost surely forces the same
event in every child field has probability at most `q`, and if it contains extinction then it
agrees with extinction up to a null set. This is how events defined by the spatial structure,
such as positivity of a martingale limit, are identified with survival.

## Main definitions

* `TauCeti.BranchingRandomWalk.offspringPGF L`: the offspring generating function.
* `TauCeti.BranchingRandomWalk.extinction`: the event that some generation is empty.

## Main statements

* `TauCeti.BranchingRandomWalk.fieldLaw_setOf_forall_subtree_mem`: conditioning on the root
  family.
* `TauCeti.BranchingRandomWalk.fieldLaw_generation_eq_empty`: `P(Gₙ = ∅) = f^[n] 0`.
* `TauCeti.BranchingRandomWalk.fieldLaw_extinction_eq_iSup`,
  `TauCeti.BranchingRandomWalk.isLeast_fieldLaw_extinction`: `q` is the limit of these iterates
  and the least fixed point of `f`.
* `TauCeti.BranchingRandomWalk.fieldLaw_extinction_lt_one`,
  `TauCeti.BranchingRandomWalk.offspringPGF_lt_self`,
  `TauCeti.BranchingRandomWalk.eq_fieldLaw_extinction_of_offspringPGF_eq_self`: for a mean number
  of children greater than one, `q < 1`, `f s < s` for `q < s < 1`, and `q` is the only fixed point
  of `f` below one.
* `TauCeti.BranchingRandomWalk.fieldLaw_le_fieldLaw_extinction_of_ae_forall_subtree_mem`,
  `TauCeti.BranchingRandomWalk.ae_eq_extinction_of_ae_forall_subtree_mem`: amplification on
  survival.

## References

* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 5
  (the extinction probability as the least fixed point of the generating function).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  §5.1, Proposition 5.4 and Proposition 5.6 (the zero–one law for inherited properties, whose
  proof the amplification statements follow).
* Z. Shi, *Branching Random Walks*, Lecture Notes in Mathematics 2151, Springer (2015), §1.2.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TauCeti.BranchingRandomWalk

variable {L : Measure Family}

/-! ### The offspring generating function -/

/-- The product of `p` over the occupied slots of a family: `p ^ N` for a family with finitely many
children `N`, and the product of `p` over the natural numbers for an infinite family. -/
private theorem tprod_occupied_eq_ite (f : Family) (p : ℝ≥0∞) :
    ∏' _ : {i // f i ≠ none}, p =
      if numChildren f = ⊤ then ∏' _ : ℕ, p else p ^ (numChildren f).toNat := by
  rw [numChildren_def]
  split_ifs with h
  · have : Infinite {i // f i ≠ none} := (Set.encard_eq_top_iff.1 h).to_subtype
    obtain ⟨_⟩ := nonempty_denumerable {i // f i ≠ none}
    exact ((Denumerable.eqv {i // f i ≠ none}).symm.tprod_eq fun _ ↦ p).symm
  · have := (Set.encard_ne_top_iff.1 h).fintype
    rw [tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
      ← Set.ncard_def, ← Nat.card_coe_set_eq]
    rfl

/-- For a family with finitely many children `N`, the product of `p` over its occupied slots is
`p ^ N`. -/
theorem tprod_occupied_of_ne_top {f : Family} (h : numChildren f ≠ ⊤) (p : ℝ≥0∞) :
    ∏' _ : {i // f i ≠ none}, p = p ^ (numChildren f).toNat := by
  simp [tprod_occupied_eq_ite, h]

/-- For a family with infinitely many children, the product of `p < 1` over its occupied slots
vanishes. -/
theorem tprod_occupied_of_eq_top {f : Family} (h : numChildren f = ⊤) {p : ℝ≥0∞} (hp : p < 1) :
    ∏' _ : {i // f i ≠ none}, p = 0 := by
  simp only [tprod_occupied_eq_ite, h, ite_true]
  rw [ENNReal.tprod_eq_iInf_prod fun _ ↦ hp.le]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
    fun n ↦ iInf_le_of_le (Finset.range n) (by simp)) bot_le

/-- The product of `p` over the occupied slots of a family is monotone in `p`. -/
theorem monotone_tprod_occupied (f : Family) :
    Monotone fun p : ℝ≥0∞ ↦ ∏' _ : {i // f i ≠ none}, p := by
  -- In `[0, ∞]` every product of copies of one factor converges, to the infimum or the supremum
  -- of the finite products according as the factor is at most or at least one.
  have hmul (p : ℝ≥0∞) : Multipliable fun _ : {i // f i ≠ none} ↦ p := by
    rcases le_total p 1 with hp | hp
    · exact ENNReal.multipliable_of_le_one fun _ ↦ hp
    · exact ⟨_, tendsto_atTop_iSup (Finset.prod_mono_set_of_one_le fun _ ↦ hp)⟩
  exact fun p q hpq ↦ hasProd_le (fun _ ↦ hpq) (hmul p).hasProd (hmul q).hasProd

/-- The **offspring generating function** `p ↦ 𝔼[p ^ N]` of a family law, where `N` is the number
of children, read in `[0, ∞]`. The power `p ^ N` is the product of `p` over the occupied slots:
for a family with infinitely many children it is `0` when `p < 1` and `1` when `p = 1`. -/
noncomputable def offspringPGF (L : Measure Family) (p : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ f, ∏' _ : {i // f i ≠ none}, p ∂L

theorem offspringPGF_def (p : ℝ≥0∞) :
    offspringPGF L p = ∫⁻ f, ∏' _ : {i // f i ≠ none}, p ∂L := (rfl)

/-- The integrand of the offspring generating function is a measurable function of the family. -/
theorem measurable_tprod_occupied (p : ℝ≥0∞) :
    Measurable fun f : Family ↦ ∏' _ : {i // f i ≠ none}, p := by
  simp_rw [tprod_occupied_eq_ite]
  exact (measurable_of_countable
    fun N : ℕ∞ ↦ if N = ⊤ then ∏' _ : ℕ, p else p ^ N.toNat).comp measurable_numChildren

/-- The offspring generating function is monotone. -/
theorem monotone_offspringPGF : Monotone (offspringPGF L) := fun _ _ h ↦
  lintegral_mono fun f ↦ monotone_tprod_occupied f h

/-- At one, the offspring generating function is the total mass of the family law. -/
@[simp] theorem offspringPGF_one : offspringPGF L 1 = L univ := by
  simp [offspringPGF_def]

/-- At zero, the offspring generating function is the probability of having no children. -/
theorem offspringPGF_zero : offspringPGF L 0 = L {f | numChildren f = 0} := by
  rw [offspringPGF_def, ← lintegral_indicator_one (s := {f | numChildren f = 0})
    (measurable_numChildren (measurableSet_singleton 0))]
  refine lintegral_congr fun f ↦ ?_
  by_cases h : numChildren f = 0
  · rw [tprod_occupied_of_ne_top (h ▸ ENat.zero_ne_top), h]
    simp [h]
  · rw [Set.indicator_of_notMem (show f ∉ {f | numChildren f = 0} from h)]
    by_cases h' : numChildren f = ⊤
    · exact tprod_occupied_of_eq_top h' zero_lt_one
    · rw [tprod_occupied_of_ne_top h']
      exact zero_pow fun h'' ↦ h ((ENat.toNat_eq_zero.1 h'').resolve_right h')

/-- For a probability law, the offspring generating function maps `[0, 1]` to `[0, 1]`. -/
theorem offspringPGF_le_one [IsProbabilityMeasure L] {p : ℝ≥0∞} (hp : p ≤ 1) :
    offspringPGF L p ≤ 1 :=
  (monotone_offspringPGF hp).trans_eq (by simp)

/-- Below one, the offspring generating function is continuous along increasing sequences. -/
theorem offspringPGF_iSup_of_lt_one {p : ℕ → ℝ≥0∞} (hp : Monotone p) (h1 : ⨆ n, p n < 1) :
    offspringPGF L (⨆ n, p n) = ⨆ n, offspringPGF L (p n) := by
  simp_rw [offspringPGF_def]
  rw [← lintegral_iSup (fun n ↦ measurable_tprod_occupied (p n))
    fun _ _ h f ↦ monotone_tprod_occupied f (hp h)]
  refine lintegral_congr fun f ↦ ?_
  by_cases h : numChildren f = ⊤
  · rw [tprod_occupied_of_eq_top h h1]
    simp [tprod_occupied_of_eq_top h ((le_iSup p _).trans_lt h1)]
  · simp_rw [tprod_occupied_of_ne_top h]
    exact ENNReal.iSup_pow p _

/-! ### Conditioning on the root family -/

variable (L) in
/-- **Conditioning on the root family.** The probability that the field rooted at every child of
the root lies in a measurable set `D` of fields is the offspring generating function evaluated at
the probability of `D`. The root may have infinitely many children. -/
theorem fieldLaw_setOf_forall_subtree_mem [IsProbabilityMeasure L] {D : Set Environment}
    (hD : MeasurableSet D) :
    fieldLaw L {ω | ∀ i, ω [] i ≠ none → subtree ω [i + 1] ∈ D} =
      offspringPGF L (fieldLaw L D) := by
  set S : Set (Family × ({u : Address // u.length = 1} → Environment)) :=
    {x | ∀ i, x.1 i ≠ none → x.2 ⟨[i + 1], rfl⟩ ∈ D} with hS_def
  have hS : MeasurableSet S := by
    have : S = ⋂ i, ({x | x.1 i ≠ none}ᶜ ∪ {x | x.2 ⟨[i + 1], rfl⟩ ∈ D}) := by
      ext x
      simp [hS_def, imp_iff_not_or]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ ((measurableSet_slot i).preimage measurable_fst).compl.union
      (hD.preimage ((measurable_pi_apply _).comp measurable_snd))
  have hZ : Measurable[familyFiltration 1] fun ω : Environment ↦ ω [] :=
    measurable_eval_familyFiltration (by simp)
  have hpre : {ω : Environment | ∀ i, ω [] i ≠ none → subtree ω [i + 1] ∈ D} =
      (fun ω ↦ (ω [], subtrees 1 ω)) ⁻¹' S := by
    ext ω
    simp [hS_def]
  rw [hpre, ← Measure.map_apply ((hZ.mono (familyFiltration.le 1) le_rfl).prodMk
    (measurable_subtrees 1)) hS, fieldLaw_map_prodMk_subtrees L hZ, fieldLaw_map_eval,
    Measure.prod_apply hS, offspringPGF_def]
  refine lintegral_congr fun f ↦ ?_
  -- For a fixed root family, the condition constrains the subtree fields at the occupied slots.
  let g : {i // f i ≠ none} → {u : Address // u.length = 1} := fun i ↦ ⟨[i.val + 1], rfl⟩
  have hg : Function.Injective g := fun i j h ↦ Subtype.ext (by simpa [g] using h)
  have hsec : Prod.mk f ⁻¹' S = (range g).pi fun _ ↦ D := by
    ext τ
    simp [hS_def, g, Set.mem_pi]
  rw [hsec, Measure.infinitePi_pi_of_countable _ inferInstance fun _ _ ↦ hD]
  exact ((Equiv.ofInjective g hg).tprod_eq fun _ ↦ fieldLaw L D).symm

/-! ### Extinction -/

/-- A member of generation `n + 1` is a child `i + 1` of the root, at an occupied slot `i`,
followed by a member of generation `n` of the field rooted at that child. -/
theorem generation_succ (n : ℕ) (ω : Environment) :
    generation (n + 1) ω =
      ⋃ (i : ℕ) (_ : ω [] i ≠ none), List.cons (i + 1) '' generation n (subtree ω [i + 1]) := by
  ext u
  simp only [mem_generation, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨hl, hp⟩
    cases u with
    | nil => simp at hl
    | cons j v =>
      obtain ⟨hj, hocc, hv⟩ := (present_cons ω j v).1 hp
      refine ⟨j - 1, hocc, v, ⟨by simpa using hl, ?_⟩, ?_⟩ <;> rw [Nat.sub_add_cancel hj]
      exact hv
  · rintro ⟨i, hi, v, ⟨hl, hv⟩, rfl⟩
    exact ⟨by simp [hl], by simpa [present_cons] using ⟨hi, hv⟩⟩

/-- Generation `n + 1` is empty exactly when generation `n` of the field rooted at every child of
the root is empty. -/
theorem generation_succ_eq_empty_iff {n : ℕ} {ω : Environment} :
    generation (n + 1) ω = ∅ ↔ ∀ i, ω [] i ≠ none → generation n (subtree ω [i + 1]) = ∅ := by
  simp [generation_succ]

/-- Once a generation is empty, so are all later ones. -/
theorem generation_eq_empty_of_le {m n : ℕ} {ω : Environment} (h : generation m ω = ∅)
    (hmn : m ≤ n) : generation n ω = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
  have hm : u.take m ∈ generation m ω :=
    mem_generation.2 ⟨by simp [(mem_generation.1 hu).1, hmn],
      (mem_generation.1 hu).2.of_prefix (List.take_prefix m u)⟩
  simp [h] at hm

/-- The event that generation `n` is empty is measurable. -/
theorem measurableSet_generation_eq_empty (n : ℕ) :
    MeasurableSet {ω : Environment | generation n ω = ∅} := by
  simp_rw [Set.eq_empty_iff_forall_notMem, Set.ofPred_forall]
  exact MeasurableSet.iInter fun u ↦ (measurableSet_mem_generation n u).compl

/-- The extinction event: some generation is empty. -/
def extinction : Set Environment := {ω | ∃ n, generation n ω = ∅}

@[simp] theorem mem_extinction {ω : Environment} :
    ω ∈ extinction ↔ ∃ n, generation n ω = ∅ := Iff.rfl

theorem measurableSet_extinction : MeasurableSet extinction := by
  simp_rw [extinction, Set.ofPred_exists]
  exact MeasurableSet.iUnion measurableSet_generation_eq_empty

variable (L) in
/-- The probability that generation `n` is empty is the `n`-th iterate of the offspring generating
function at zero. -/
theorem fieldLaw_generation_eq_empty [IsProbabilityMeasure L] (n : ℕ) :
    fieldLaw L {ω | generation n ω = ∅} = (offspringPGF L)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := fieldLaw_setOf_forall_subtree_mem L (measurableSet_generation_eq_empty n)
    simp only [mem_ofPred_eq] at h
    simp_rw [generation_succ_eq_empty_iff]
    rw [h, ih, Function.iterate_succ_apply']

variable (L) in
/-- The extinction probability is the increasing limit of the probabilities that generation `n` is
empty. -/
theorem fieldLaw_extinction_eq_iSup [IsProbabilityMeasure L] :
    fieldLaw L extinction = ⨆ n, (offspringPGF L)^[n] 0 := by
  simp_rw [← fieldLaw_generation_eq_empty L]
  rw [extinction, Set.ofPred_exists]
  exact Monotone.measure_iUnion fun m n hmn ω hω ↦ generation_eq_empty_of_le hω hmn

/-- The extinction probability is at most every `s` with `offspringPGF L s ≤ s`. -/
theorem fieldLaw_extinction_le {s : ℝ≥0∞} (hs : offspringPGF L s ≤ s) :
    fieldLaw L extinction ≤ s := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  rw [fieldLaw_extinction_eq_iSup L]
  refine iSup_le fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (monotone_offspringPGF ih).trans hs

variable (L) in
/-- The extinction probability is a fixed point of the offspring generating function. -/
@[simp] theorem offspringPGF_fieldLaw_extinction [IsProbabilityMeasure L] :
    offspringPGF L (fieldLaw L extinction) = fieldLaw L extinction := by
  rcases (prob_le_one (μ := fieldLaw L) (s := extinction)).lt_or_eq with h | h
  · have hmono : Monotone fun n ↦ (offspringPGF L)^[n] 0 :=
      monotone_offspringPGF.monotone_iterate_of_le_map bot_le
    rw [fieldLaw_extinction_eq_iSup L] at h ⊢
    rw [offspringPGF_iSup_of_lt_one hmono h]
    refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun n ↦ (hmono n.le_succ).trans ?_)
    · rw [← Function.iterate_succ_apply' (offspringPGF L)]
      exact le_iSup (fun n ↦ (offspringPGF L)^[n] 0) _
    · exact (Function.iterate_succ_apply' _ n 0).le.trans
        (le_iSup (fun n ↦ offspringPGF L ((offspringPGF L)^[n] 0)) n)
  · rw [h, offspringPGF_one, measure_univ]

variable (L) in
/-- The extinction probability is the least fixed point of the offspring generating function. -/
theorem isLeast_fieldLaw_extinction [IsProbabilityMeasure L] :
    IsLeast {s | offspringPGF L s = s} (fieldLaw L extinction) :=
  ⟨offspringPGF_fieldLaw_extinction L, fun _ hs ↦ fieldLaw_extinction_le (le_of_eq hs)⟩

/-! ### Supercritical families

When the mean number of children exceeds one, the extinction probability `q` is less than one and
the offspring generating function `f` lies strictly below the diagonal on `(q, 1)`. On `[0, 1)`,
`f` is the generating function of the number of children on the event that it is finite, which is
convex. Truncating the number of children at a large `K` gives a law on `ℕ` of mean greater than
one, whose generating function dominates `f` and lies below the diagonal just to the left of one.
-/

/-- The law of the number of children on the event that it is finite, a finite measure on `ℕ`. -/
private noncomputable def finiteLaw (L : Measure Family) : Measure ℕ :=
  (L.restrict {f | numChildren f ≠ ⊤}).map fun f ↦ (numChildren f).toNat

/-- The law of the number of children truncated at `K`. -/
private noncomputable def truncatedLaw (L : Measure Family) (K : ℕ) : Measure ℕ :=
  L.map fun f ↦ (min (numChildren f) K).toNat

private theorem measurable_toNat_numChildren :
    Measurable fun f : Family ↦ (numChildren f).toNat :=
  (measurable_of_countable ENat.toNat).comp measurable_numChildren

private theorem measurable_toNat_min_numChildren (K : ℕ) :
    Measurable fun f : Family ↦ (min (numChildren f) K).toNat :=
  (measurable_of_countable fun N : ℕ∞ ↦ (min N K).toNat).comp measurable_numChildren

private theorem measurableSet_numChildren_ne_top :
    MeasurableSet {f : Family | numChildren f ≠ ⊤} :=
  (measurable_numChildren (measurableSet_singleton ⊤)).compl

private instance [IsProbabilityMeasure L] (K : ℕ) : IsProbabilityMeasure (truncatedLaw L K) := by
  unfold truncatedLaw
  infer_instance

private instance [IsFiniteMeasure L] : IsFiniteMeasure (finiteLaw L) := by
  unfold finiteLaw
  infer_instance

private theorem pgf_finiteLaw (s : ℝ) :
    TauCeti.Probability.pgf id (finiteLaw L) s =
      ∫ f in {f | numChildren f ≠ ⊤}, s ^ (numChildren f).toNat ∂L := by
  rw [TauCeti.Probability.pgf_def, finiteLaw, integral_map
    measurable_toNat_numChildren.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  rfl

private theorem pgf_truncatedLaw (K : ℕ) (s : ℝ) :
    TauCeti.Probability.pgf id (truncatedLaw L K) s =
      ∫ f, s ^ (min (numChildren f) K).toNat ∂L := by
  rw [TauCeti.Probability.pgf_def, truncatedLaw, integral_map
    (measurable_toNat_min_numChildren K).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

/-- On `[0, 1)`, the offspring generating function is the generating function of the number of
children on the event that it is finite. -/
private theorem offspringPGF_ofReal [IsFiniteMeasure L] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    offspringPGF L (ENNReal.ofReal s) =
      ENNReal.ofReal (TauCeti.Probability.pgf id (finiteLaw L) s) := by
  rw [pgf_finiteLaw, ofReal_integral_eq_lintegral_ofReal
    (TauCeti.Probability.integrable_pow_of_abs_le_one measurable_toNat_numChildren.aemeasurable
      (abs_le.2 ⟨by linarith, hs1.le⟩))
    (ae_of_all _ fun _ ↦ pow_nonneg hs0 _),
    ← lintegral_indicator measurableSet_numChildren_ne_top, offspringPGF_def]
  refine lintegral_congr fun f ↦ ?_
  by_cases h : numChildren f = ⊤
  · rw [tprod_occupied_of_eq_top h (ENNReal.ofReal_lt_one.2 hs1),
      indicator_of_notMem (by simpa using h)]
  · rw [tprod_occupied_of_ne_top h, indicator_of_mem (show f ∈ {f | numChildren f ≠ ⊤} from h),
      ENNReal.ofReal_pow hs0]

/-- On `[0, 1]`, the generating function of a truncation of the number of children dominates that
of the number of children on the event that it is finite. -/
private theorem pgf_finiteLaw_le_pgf_truncatedLaw [IsFiniteMeasure L] (K : ℕ) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    TauCeti.Probability.pgf id (finiteLaw L) s ≤
      TauCeti.Probability.pgf id (truncatedLaw L K) s := by
  have habs : |s| ≤ 1 := abs_le.2 ⟨by linarith, hs1⟩
  have hint := TauCeti.Probability.integrable_pow_of_abs_le_one
    (measurable_toNat_min_numChildren K).aemeasurable (μ := L) habs
  rw [pgf_finiteLaw, pgf_truncatedLaw]
  exact (setIntegral_mono_on (TauCeti.Probability.integrable_pow_of_abs_le_one
    measurable_toNat_numChildren.aemeasurable habs).integrableOn hint.integrableOn
    measurableSet_numChildren_ne_top fun f hf ↦
      pow_le_pow_of_le_one hs0 hs1 (ENat.toNat_le_toNat (min_le_left _ _) hf)).trans
    (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ pow_nonneg hs0 _))

/-- If the mean number of children exceeds one, so does the mean of some truncation of it, and the
corresponding Galton–Watson process survives with positive probability. -/
private theorem exists_extinctionProb_truncatedLaw_lt_one [IsProbabilityMeasure L]
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) :
    ∃ K, truncatedLaw L K {1} ≠ 1 ∧ (truncatedLaw L K).extinctionProb < 1 := by
  have hmean (K : ℕ) : (truncatedLaw L K).offspringMean =
      ∫⁻ f, ((min (numChildren f) K).toNat : ℝ≥0∞) ∂L := by
    rw [Measure.offspringMean_def, truncatedLaw,
      lintegral_map (measurable_of_countable _) (measurable_toNat_min_numChildren K)]
  have hsup : ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L = ⨆ K : ℕ, (truncatedLaw L K).offspringMean := by
    simp_rw [hmean]
    rw [← lintegral_iSup (f := fun (K : ℕ) f ↦ ((min (numChildren f) K).toNat : ℝ≥0∞))
      (fun K ↦ (measurable_of_countable fun N : ℕ∞ ↦ ((min N K).toNat : ℝ≥0∞)).comp
        measurable_numChildren) fun K K' hKK' f ↦ ?_]
    · refine lintegral_congr fun f ↦ ?_
      induction numChildren f using ENat.recTopCoe with
      | top => simp [ENNReal.iSup_natCast]
      | coe n =>
        refine le_antisymm (le_iSup_of_le n (by simp)) (iSup_le fun K ↦ ?_)
        exact Nat.cast_le.2 (ENat.toNat_le_of_le_natCast (min_le_left _ _))
    · exact Nat.cast_le.2 (ENat.toNat_le_toNat (min_le_min_left _ (Nat.cast_le.2 hKK'))
        (ne_top_of_le_ne_top (ENat.natCast_ne_top K') (min_le_right _ _)))
  obtain ⟨K, hK⟩ := lt_iSup_iff.1 (hsup ▸ hN)
  refine ⟨K, fun h1 ↦ ?_, ?_⟩
  · -- a point mass at `1` has mean one
    have hae : ∀ᵐ k ∂truncatedLaw L K, k = 1 := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton 1)).2 h1
    have hone : (truncatedLaw L K).offspringMean = 1 := by
      rw [Measure.offspringMean_def,
        lintegral_congr_ae (hae.mono fun k hk ↦ show (k : ℝ≥0∞) = 1 by simp [hk])]
      simp
    exact hK.ne' hone
  · refine Measure.extinctionProb_le_one.lt_of_ne fun h ↦ ?_
    exact (Measure.extinctionProb_eq_one_iff.1 h).1.not_gt hK

variable (L) in
/-- **Survival with positive probability.** If the mean number of children exceeds one, the
extinction probability is less than one. The mean may be infinite. -/
theorem fieldLaw_extinction_lt_one (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) :
    fieldLaw L extinction < 1 := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  obtain ⟨K, -, hq⟩ := exists_extinctionProb_truncatedLaw_lt_one hN
  have h0 := Measure.extinctionProb_nonneg (ν := truncatedLaw L K)
  refine (fieldLaw_extinction_le ?_).trans_lt (ENNReal.ofReal_lt_one.2 hq)
  rw [offspringPGF_ofReal h0 hq, ENNReal.ofReal_le_ofReal_iff h0]
  exact (pgf_finiteLaw_le_pgf_truncatedLaw K h0 hq.le).trans Measure.pgf_extinctionProb.le

/-- If the mean number of children exceeds one, the offspring generating function lies strictly
below the diagonal between the extinction probability and one. -/
theorem offspringPGF_lt_self [IsProbabilityMeasure L]
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) {s : ℝ≥0∞} (hqs : fieldLaw L extinction < s)
    (hs1 : s < 1) : offspringPGF L s < s := by
  obtain ⟨K, h1, hqK⟩ := exists_extinctionProb_truncatedLaw_lt_one hN
  set qK := (truncatedLaw L K).extinctionProb
  -- Work in the reals, with the convex generating function `h` of the finite part.
  have hq1 := fieldLaw_extinction_lt_one L hN
  set q := (fieldLaw L extinction).toReal
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq_eq : fieldLaw L extinction = ENNReal.ofReal q :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hqr1 : q < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hq1
  set r := s.toReal
  have hs_eq : s = ENNReal.ofReal r := (ENNReal.ofReal_toReal hs1.ne_top).symm
  have hr1 : r < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hs1.ne_top ENNReal.one_ne_top).2 hs1
  have hqr : q < r := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) hs1.ne_top).2 hqs
  have hfix : TauCeti.Probability.pgf id (finiteLaw L) q = q := by
    have := offspringPGF_fieldLaw_extinction L
    rw [hq_eq, offspringPGF_ofReal hq0 hqr1] at this
    refine (ENNReal.ofReal_eq_ofReal_iff ?_ hq0).1 this
    rw [TauCeti.Probability.pgf_def]
    exact integral_nonneg fun k ↦ pow_nonneg hq0 _
  rw [hs_eq, offspringPGF_ofReal (hq0.trans hqr.le) hr1,
    ENNReal.ofReal_lt_ofReal_iff (hq0.trans_lt hqr)]
  by_contra! hle
  -- By convexity of `h - id`, which vanishes at `q` and is nonnegative at `r`, every `t` in
  -- `(r, 1)` has `t ≤ h t`; close to one this contradicts the truncated comparison.
  set t := (max r qK + 1) / 2 with ht
  have hmax : max r qK < 1 := max_lt hr1 hqK
  have hrt : r < t := by have := le_max_left r qK; linarith
  have hqKt : qK < t := by have := le_max_right r qK; linarith
  have ht1 : t < 1 := by linarith
  have hconv : ConvexOn ℝ (Icc 0 1) fun x ↦ TauCeti.Probability.pgf id (finiteLaw L) x - x :=
    (TauCeti.Probability.convexOn_pgf _).sub (concaveOn_id (convex_Icc 0 1))
  have hseg : r ∈ openSegment ℝ q t := by
    rw [openSegment_eq_Ioo (hqr.trans hrt)]
    exact ⟨hqr, hrt⟩
  have hrt' := hconv.le_right_of_left_le ⟨hq0, hqr1.le⟩ ⟨by linarith, ht1.le⟩ hseg
    (by simp only [hfix, sub_self]; linarith)
  have htg : t ≤ TauCeti.Probability.pgf id (truncatedLaw L K) t := by
    have := pgf_finiteLaw_le_pgf_truncatedLaw (L := L) K (by linarith : 0 ≤ t) ht1.le
    linarith
  rcases Measure.eq_extinctionProb_or_eq_one_of_le_pgf h1 hqKt.le ht1.le htg with h | h <;>
    linarith

/-- If the mean number of children exceeds one, the extinction probability is the only fixed point
of the offspring generating function below one. -/
theorem eq_fieldLaw_extinction_of_offspringPGF_eq_self [IsProbabilityMeasure L]
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) {s : ℝ≥0∞} (hs : offspringPGF L s = s)
    (hs1 : s < 1) : s = fieldLaw L extinction :=
  (eq_of_le_of_not_lt (fieldLaw_extinction_le hs.le) fun h ↦
    (offspringPGF_lt_self hN h hs1).ne hs).symm

/-! ### Amplification on survival -/

/-- If a measurable event `A` almost surely implies that the field rooted at every child of the
root lies in `A`, then the probability `p` of `A` satisfies `p ≤ f p`, where `f` is the offspring
generating function. -/
theorem fieldLaw_le_offspringPGF_of_ae_forall_subtree_mem {A : Set Environment}
    (hA : MeasurableSet A)
    (h : ∀ᵐ ω ∂fieldLaw L, ω ∈ A → ∀ i, ω [] i ≠ none → subtree ω [i + 1] ∈ A) :
    fieldLaw L A ≤ offspringPGF L (fieldLaw L A) := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  rw [← fieldLaw_setOf_forall_subtree_mem L hA]
  exact measure_mono_ae (h.mono fun ω hω ↦ hω)

/-- **Amplification.** Suppose the mean number of children exceeds one. If a measurable event `A`
of probability less than one almost surely implies that the field rooted at every child of the
root lies in `A`, then `A` is at most as likely as extinction. -/
theorem fieldLaw_le_fieldLaw_extinction_of_ae_forall_subtree_mem
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) {A : Set Environment} (hA : MeasurableSet A)
    (hA1 : fieldLaw L A < 1)
    (h : ∀ᵐ ω ∂fieldLaw L, ω ∈ A → ∀ i, ω [] i ≠ none → subtree ω [i + 1] ∈ A) :
    fieldLaw L A ≤ fieldLaw L extinction := by
  by_cases hL : IsProbabilityMeasure L
  swap
  · simp [fieldLaw_eq_zero hL]
  exact not_lt.1 fun hlt ↦ (offspringPGF_lt_self hN hlt hA1).not_ge
    (fieldLaw_le_offspringPGF_of_ae_forall_subtree_mem hA h)

/-- **Amplification on survival.** Suppose the mean number of children exceeds one. If a
measurable event `A` of probability less than one contains extinction up to a null set and almost
surely implies that the field rooted at every child of the root lies in `A`, then `A` agrees with
extinction up to a null set. -/
theorem ae_eq_extinction_of_ae_forall_subtree_mem
    (hN : 1 < ∫⁻ f, (numChildren f : ℝ≥0∞) ∂L) {A : Set Environment} (hA : MeasurableSet A)
    (hA1 : fieldLaw L A < 1)
    (h : ∀ᵐ ω ∂fieldLaw L, ω ∈ A → ∀ i, ω [] i ≠ none → subtree ω [i + 1] ∈ A)
    (hE : extinction ≤ᵐ[fieldLaw L] A) : A =ᵐ[fieldLaw L] extinction :=
  (ae_eq_of_ae_subset_of_measure_ge hE
    (fieldLaw_le_fieldLaw_extinction_of_ae_forall_subtree_mem hN hA hA1 h)
    measurableSet_extinction.nullMeasurableSet (hA1.trans ENNReal.one_lt_top).ne).symm

end TauCeti.BranchingRandomWalk
