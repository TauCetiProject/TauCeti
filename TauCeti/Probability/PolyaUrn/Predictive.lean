/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.PolyaUrn.Basic

/-!
# Pólya urns: the predictive rule and the martingale of proportions

For a process `X : ℕ → Ω → ι` with measurable draws, `drawFiltration X hX n` is the σ-algebra
`σ(X 0, …, X (n - 1))` of the draws strictly before time `n`; it is the preimage of the product
σ-algebra under the prefix map `ω ↦ (X 0 ω, …, X (n - 1) ω)` (`drawFiltration_eq_comap`).
`urnProportion a X c n` is the proportion `(a c + #{i < n | X i = c}) / (∑ j, a j + n)` of colour
`c` in an urn with initial weights `a` after the draws `X 0, …, X (n - 1)`.

For a Pólya urn, given the first `n` draws, the next draw has colour `c` with conditional
probability `urnProportion a X c n` (the predictive rule). Conversely, a process under a
probability measure, with positive initial weights `a`, whose one-step predictive probabilities,
for some filtration to which the draws are adapted with one step of delay, are these proportions
is a Pólya urn. The proportion of
each colour is a martingale for the filtration of past draws.

## Main definitions

* `TauCeti.Probability.drawFiltration X hX`: the filtration of the draws strictly before `n`.
* `TauCeti.Probability.urnProportion a X c n`: the proportion of colour `c` after `n` draws.

## Main results

* `TauCeti.Probability.IsPolyaUrn.condExp_indicator_eq`: the predictive rule
  `P(X n = c | X 0, …, X (n - 1)) = urnProportion a X c n` almost surely.
* `TauCeti.Probability.isPolyaUrn_of_condExp_indicator`: recognition of a Pólya urn from its
  one-step predictive probabilities.
* `TauCeti.Probability.IsPolyaUrn.martingale_urnProportion`: the proportion of each colour is a
  martingale for `drawFiltration X`.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.1, the construction before Theorem 2.1, pp. 4–5.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2, p. 226.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Probability

/-! ### The filtration of past draws -/

section Filtration

variable {ι Ω : Type*} [MeasurableSpace ι] [mΩ : MeasurableSpace Ω]

/-- The filtration of the draws strictly before time `n`: `σ(X 0, …, X (n - 1))`, trivial at
`n = 0`. -/
def drawFiltration (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ where
  seq n := ⨆ i < n, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (hX i).comap_le

/-- The σ-algebra of `drawFiltration X hX` at time `n` is `⨆ i < n, σ(X i)`. -/
theorem drawFiltration_apply (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n = ⨆ i < n, MeasurableSpace.comap (X i) inferInstance :=
  (rfl)

/-- At time `0` no draw has been seen: the filtration is trivial. -/
@[simp]
theorem drawFiltration_zero (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) :
    drawFiltration X hX 0 = ⊥ := by
  simp [drawFiltration_apply]

/-- The σ-algebra of the first `n` draws is the preimage of the product σ-algebra under the
prefix map `ω ↦ (X 0 ω, …, X (n - 1) ω)`. -/
theorem drawFiltration_eq_comap (X : ℕ → Ω → ι) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    drawFiltration X hX n =
      MeasurableSpace.comap (fun ω (i : Fin n) => X i ω) MeasurableSpace.pi := by
  rw [drawFiltration_apply, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  exact le_antisymm (iSup₂_le fun i hi => le_iSup_of_le ⟨i, hi⟩ le_rfl)
    (iSup_le fun i => le_iSup₂_of_le i.val i.isLt le_rfl)

/-- The draw `X i` is measurable for the σ-algebra of the draws before any time `n > i`. -/
theorem measurable_drawFiltration {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i)) {i n : ℕ}
    (hin : i < n) : Measurable[drawFiltration X hX n] (X i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hin le_rfl)

/-- The filtration of past draws is the least filtration in which each draw at time `i`
is measurable at time `i + 1`. -/
theorem drawFiltration_le_iff {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i))
    {𝓖 : Filtration ℕ mΩ} :
    drawFiltration X hX ≤ 𝓖 ↔ ∀ i, Measurable[𝓖 (i + 1)] (X i) := by
  constructor
  · exact fun h i => (measurable_drawFiltration hX (Nat.lt_succ_self i)).mono (h _) le_rfl
  · intro h n
    rw [drawFiltration_apply]
    exact iSup₂_le fun i hi => (h i).comap_le.trans (𝓖.mono (Nat.succ_le_of_lt hi))

end Filtration

/-! ### The proportions -/

section Proportion

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- The proportion of colour `c` in the urn after `n` draws:
`(a c + #{i < n | X i = c}) / (∑ j, a j + n)`. -/
def urnProportion (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (n : ℕ) (ω : Ω) : ℝ :=
  (a c + (#{i ∈ range n | X i ω = c} : ℕ)) / (∑ j, a j + (n : ℝ))

/-- The defining formula of `urnProportion`. -/
theorem urnProportion_def (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (n : ℕ) (ω : Ω) :
    urnProportion a X c n ω = (a c + (#{i ∈ range n | X i ω = c} : ℕ)) / (∑ j, a j + (n : ℝ)) :=
  (rfl)

/-- Before any draw, the proportion of colour `c` is its initial share `a c / ∑ j, a j`. -/
@[simp]
theorem urnProportion_zero (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (ω : Ω) :
    urnProportion a X c 0 ω = a c / ∑ j, a j := by
  simp [urnProportion_def]

/-- The proportions are nonnegative for nonnegative weights. -/
theorem urnProportion_nonneg {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (X : ℕ → Ω → ι) (c : ι) (n : ℕ)
    (ω : Ω) : 0 ≤ urnProportion a X c n ω :=
  div_nonneg (add_nonneg (ha c) (Nat.cast_nonneg _))
    (add_nonneg (sum_nonneg fun j _ => ha j) n.cast_nonneg)

/-- The proportions are at most `1` for nonnegative weights. -/
theorem urnProportion_le_one {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (X : ℕ → Ω → ι) (c : ι) (n : ℕ)
    (ω : Ω) : urnProportion a X c n ω ≤ 1 := by
  refine div_le_one_of_le₀ (add_le_add (single_le_sum (fun j _ => ha j) (mem_univ c)) ?_)
    (add_nonneg (sum_nonneg fun j _ => ha j) n.cast_nonneg)
  exact_mod_cast (card_filter_le _ _).trans (card_range n).le

/-- The proportions of all colours sum to `1`, provided the total weight `∑ j, a j + n` is
nonzero. -/
theorem sum_urnProportion (a : ι → ℝ) (X : ℕ → Ω → ι) {n : ℕ} (hn : ∑ j, a j + (n : ℝ) ≠ 0)
    (ω : Ω) : ∑ c, urnProportion a X c n ω = 1 := by
  simp_rw [urnProportion_def, ← sum_div, sum_add_distrib]
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_univ (X i ω), card_range,
    div_self hn]

/-- If the first `n` draws spell the word `w`, the proportion of colour `c` after them is
`(a c + #{i | w i = c}) / (∑ j, a j + n)`. -/
theorem urnProportion_eq_of_forall_eq (a : ι → ℝ) {X : ℕ → Ω → ι} (c : ι) {n : ℕ}
    {w : Fin n → ι} {ω : Ω} (hω : ∀ i : Fin n, X i ω = w i) :
    urnProportion a X c n ω = (a c + (#{i | w i = c} : ℕ)) / (∑ j, a j + (n : ℝ)) := by
  rw [urnProportion_def, card_filter, card_filter, ← Fin.sum_univ_eq_sum_range]
  simp only [hω]

/-- The proportion after `n + 1` draws in terms of the proportion after `n` draws and the colour
of the draw `X n`, provided the total weight `∑ j, a j + n` is nonzero. -/
theorem urnProportion_succ (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) {n : ℕ}
    (hn : ∑ j, a j + (n : ℝ) ≠ 0) (ω : Ω) :
    urnProportion a X c (n + 1) ω =
      ((∑ j, a j + n) * urnProportion a X c n ω + {ω | X n ω = c}.indicator (fun _ => 1) ω) /
        (∑ j, a j + n + 1) := by
  rw [urnProportion_def, urnProportion_def, mul_div_cancel₀ _ hn, range_add_one,
    filter_insert]
  by_cases hc : X n ω = c
  · simp [hc, Set.indicator_of_mem, add_assoc]
  · simp [hc, add_assoc]

end Proportion

/-- The draws `X n = c` within the prefix event of a word `w` of length `n` form the prefix event
of the word `Fin.snoc w c`. -/
theorem setOf_eq_inter_prefix {ι Ω : Type*} (X : ℕ → Ω → ι) {n : ℕ} (w : Fin n → ι)
    (c : ι) :
    {ω | X n ω = c} ∩ {ω | ∀ i : Fin n, X i ω = w i} =
      {ω | ∀ i : Fin (n + 1), X i ω = (Fin.snoc w c : Fin (n + 1) → ι) i} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  exact and_comm

/-- The prefix events of the draws are measurable. -/
theorem measurableSet_setOf_forall_fin_eq {ι Ω : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} {m : MeasurableSpace Ω} {n : ℕ}
    (hX : ∀ i : Fin n, Measurable[m] (X i)) (w : Fin n → ι) :
    MeasurableSet[m] {ω | ∀ i : Fin n, X i ω = w i} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => hX i (measurableSet_singleton (w i))

/-- The event that the first `n` draws form the word `w` is measurable at time `n`
in the filtration of past draws. -/
theorem measurableSet_drawFiltration_prefix {ι Ω : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] {X : ℕ → Ω → ι}
    (hX : ∀ i, Measurable (X i)) {n : ℕ} (w : Fin n → ι) :
    MeasurableSet[drawFiltration X hX n] {ω | ∀ i : Fin n, X i ω = w i} :=
  measurableSet_setOf_forall_fin_eq (fun i => measurable_drawFiltration hX i.isLt) w

section Measurable

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [mΩ : MeasurableSpace Ω]

/-- The proportions are adapted to the filtration of past draws. -/
theorem stronglyAdapted_urnProportion (a : ι → ℝ) {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i))
    (c : ι) : StronglyAdapted (drawFiltration X hX) (urnProportion a X c) := by
  intro n
  have hcount : Measurable[drawFiltration X hX n] fun ω => #{i ∈ range n | X i ω = c} := by
    simp_rw [card_filter]
    exact Finset.measurable_sum _ fun i hi => Measurable.ite
      (measurable_drawFiltration hX (mem_range.1 hi) (measurableSet_singleton c))
      measurable_const measurable_const
  rw [funext (urnProportion_def a X c n)]
  exact ((measurable_from_nat.comp hcount).const_add _).div_const _ |>.stronglyMeasurable

/-! ### The predictive rule -/

variable {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- On the prefix event of a word `w` of length `n`, the indicator of `X n = c` integrates to the
probability of the prefix event of `Fin.snoc w c`. -/
private theorem setIntegral_indicator_prefix {n : ℕ} (hX : Measurable (X n)) (w : Fin n → ι)
    (c : ι) :
    ∫ ω in {ω | ∀ i : Fin n, X i ω = w i}, {ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) ω ∂μ =
      μ.real {ω | ∀ i : Fin (n + 1), X i ω = (Fin.snoc w c : Fin (n + 1) → ι) i} := by
  have hm : MeasurableSet {ω | X n ω = c} := hX (measurableSet_singleton c)
  rw [integral_indicator_const _ hm, measureReal_restrict_apply hm, setOf_eq_inter_prefix,
    smul_eq_mul, mul_one]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- On the prefix event of a word `w` of length `n`, the proportion of colour `c` integrates to
the probability of the event times `(a c + #{i | w i = c}) / (∑ j, a j + n)`. -/
private theorem setIntegral_urnProportion_prefix {n : ℕ} {w : Fin n → ι}
    (hE : MeasurableSet {ω | ∀ i : Fin n, X i ω = w i}) (c : ι) :
    ∫ ω in {ω | ∀ i : Fin n, X i ω = w i}, urnProportion a X c n ω ∂μ =
      μ.real {ω | ∀ i : Fin n, X i ω = w i} *
        ((a c + (#{i | w i = c} : ℕ)) / (∑ j, a j + (n : ℝ))) := by
  rw [setIntegral_congr_fun hE fun ω hω => urnProportion_eq_of_forall_eq a c hω,
    setIntegral_const, smul_eq_mul]

/-- The proportions are integrable for a finite measure: they are measurable and bounded by
`(|a c| + n) / |∑ j, a j + n|`. -/
theorem integrable_urnProportion [IsFiniteMeasure μ] (a : ι → ℝ) (hX : ∀ i, Measurable (X i))
    (c : ι) (n : ℕ) : Integrable (urnProportion a X c n) μ := by
  refine Integrable.of_bound (((stronglyAdapted_urnProportion a hX c n).mono
    ((drawFiltration X hX).le n)).aestronglyMeasurable) ((|a c| + n) / |∑ j, a j + n|)
    (ae_of_all _ fun ω => ?_)
  rw [urnProportion_def, Real.norm_eq_abs, abs_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [Nat.abs_cast]
  gcongr
  exact (card_filter_le _ _).trans (card_range n).le

/-- **The predictive rule of a Pólya urn.** Given the first `n` draws, the next draw has colour
`c` with conditional probability `urnProportion a X c n = (a c + #{i < n | X i = c}) /
(∑ j, a j + n)`. -/
theorem IsPolyaUrn.condExp_indicator_eq (h : IsPolyaUrn μ X a) (c : ι) (n : ℕ) :
    μ[{ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) | drawFiltration X h.measurable n]
      =ᵐ[μ] urnProportion a X c n := by
  have := h.isProbabilityMeasure
  have hE := measurableSet_setOf_forall_fin_eq (m := mΩ) fun i : Fin n => h.measurable i
  have hint : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (h.measurable n (measurableSet_singleton c))
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((drawFiltration X h.measurable).le n) hint
    (fun s _ _ => (integrable_urnProportion a h.measurable c n).integrableOn) (fun s hs _ => ?_)
    (stronglyAdapted_urnProportion a h.measurable c n).aestronglyMeasurable).symm
  -- A set of the filtration is a finite disjoint union of prefix events.
  rw [drawFiltration_eq_comap] at hs
  obtain ⟨S, -, rfl⟩ := hs
  classical
  have hpre (w : Fin n → ι) :
      (fun ω (i : Fin n) => X i ω) ⁻¹' {w} = {ω | ∀ i : Fin n, X i ω = w i} := by
    ext ω
    simp [funext_iff]
  have hdisj := Set.pairwiseDisjoint_fiber (fun ω (i : Fin n) => X i ω) ↑S.toFinset
  rw [← Set.biUnion_preimage_singleton, ← Set.coe_toFinset S, Finset.set_biUnion_coe,
    integral_biUnion_finset _ (fun w _ => hpre w ▸ hE w) hdisj
      fun w _ => (integrable_urnProportion a h.measurable c n).integrableOn,
    integral_biUnion_finset _ (fun w _ => hpre w ▸ hE w) hdisj fun w _ => hint.integrableOn]
  refine sum_congr rfl fun w _ => ?_
  rw [hpre, setIntegral_urnProportion_prefix (hE w), setIntegral_indicator_prefix (h.measurable n),
    h.word, h.word, polyaWordProb_snoc]

/-- **Recognition of a Pólya urn from its predictive probabilities.** Let `μ` be a probability
measure, `a` positive weights and `𝓖` a filtration such that each draw `X i` is measurable for
`𝓖 (i + 1)`. If, given `𝓖 n`, the draw `X n` has colour `c` with conditional probability
`urnProportion a X c n` for all `n` and `c`, then `X` is the draw sequence of a Pólya urn with
weights `a`. -/
theorem isPolyaUrn_of_condExp_indicator [IsProbabilityMeasure μ] (ha : ∀ c, 0 < a c)
    (𝓖 : Filtration ℕ mΩ) (hX : ∀ i, Measurable[𝓖 (i + 1)] (X i))
    (hpred : ∀ n c, μ[{ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) | 𝓖 n]
      =ᵐ[μ] urnProportion a X c n) :
    IsPolyaUrn μ X a where
  pos := ha
  measurable i := (hX i).mono (𝓖.le _) le_rfl
  word n w := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨w, c, rfl⟩ : ∃ (v : Fin n → ι) (c : ι), Fin.snoc v c = w :=
        ⟨Fin.init w, w (Fin.last n), Fin.snoc_init_self w⟩
      have hE := measurableSet_setOf_forall_fin_eq (m := 𝓖 n)
        (fun i : Fin n => (hX i).mono (𝓖.mono (Nat.succ_le_of_lt i.isLt)) le_rfl) w
      have hint : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
        (integrable_const 1).indicator ((hX n).mono (𝓖.le _) le_rfl (measurableSet_singleton c))
      rw [← setIntegral_indicator_prefix ((hX n).mono (𝓖.le _) le_rfl),
        ← setIntegral_condExp (𝓖.le n) hint hE,
        setIntegral_congr_ae (𝓖.le n _ hE) ((hpred n c).mono fun ω hω _ => hω),
        setIntegral_urnProportion_prefix (𝓖.le n _ hE), ih, polyaWordProb_snoc]

/-- **The proportions of a Pólya urn are martingales.** For each colour `c`, the proportion
`urnProportion a X c n` is a martingale for the filtration of past draws. -/
theorem IsPolyaUrn.martingale_urnProportion (h : IsPolyaUrn μ X a) (c : ι) :
    Martingale (urnProportion a X c) (drawFiltration X h.measurable) μ := by
  have := h.isProbabilityMeasure
  refine martingale_nat (stronglyAdapted_urnProportion a h.measurable c)
    (integrable_urnProportion a h.measurable c) fun n => ?_
  have hA : 0 < ∑ j, a j + (n : ℝ) :=
    add_pos_of_pos_of_nonneg (sum_pos (fun j _ => h.pos j) ⟨c, mem_univ c⟩) n.cast_nonneg
  have hg : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (h.measurable n (measurableSet_singleton c))
  have hf := integrable_urnProportion (μ := μ) a h.measurable c n
  -- One step of the urn: the new proportion is an affine combination of the old one and the
  -- indicator of `X n = c`.
  have heq : urnProportion a X c (n + 1) =
      ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)) • urnProportion a X c n +
        (1 / (∑ j, a j + (n : ℝ) + 1)) • {ω | X n ω = c}.indicator fun _ => (1 : ℝ) := by
    ext ω
    rw [urnProportion_succ a X c hA.ne', Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  have h1 := condExp_of_stronglyMeasurable ((drawFiltration X h.measurable).le n)
      ((stronglyAdapted_urnProportion a h.measurable c n).const_smul
        ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
      (hf.smul ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
  filter_upwards [condExp_add (hf.smul ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
      (hg.smul (1 / (∑ j, a j + (n : ℝ) + 1)))
      (drawFiltration X h.measurable n),
    condExp_smul (μ := μ) (1 / (∑ j, a j + (n : ℝ) + 1))
      ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) (drawFiltration X h.measurable n),
    h.condExp_indicator_eq c n] with ω hadd hsmul hpred
  rw [heq, hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, Pi.smul_apply, hpred, smul_eq_mul,
    smul_eq_mul, ← add_mul]
  field_simp

end Measurable

end TauCeti.Probability
