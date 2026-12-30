/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, Claude Opus 5,
  qwen3.8-27b-dbirks-hyperqwen-huge, GPT-6
-/
/-
Adapted in part from: Spectra (https://github.com/adambornemann-glitch/Spectra),
  `Spectra/ProjValMeasure/Basic.lean` at commit
  `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
Copyright (c) 2026 Spectra Formalization Project.
Authors: Adam Bornemann
Released under the Apache 2.0 license.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
public import TauCeti.Analysis.InnerProductSpace.PolarizedMeasure
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.RCLike.Basic

/-!
# Positive operator-valued measures (POVMs)

A **positive operator-valued measure** (POVM) on a measurable outcome space `(X, Σ)` acting on a
complex inner product space `H` assigns to each measurable set `B` a bounded operator
`E(B) : H →L[ℂ] H` such that `E(X) = 1` and each diagonal set function `B ↦ ⟪ξ, E(B) ξ⟫_ℂ` is a
finite positive measure `E.diag ξ`.

As in `TauCeti.ProjValMeasure`, the diagonal scalar measures are carried as data and determine the
effects uniquely (`inner_effect`); this structure pattern follows
`TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`. From these axioms follow
positivity, finite additivity on disjoint sets, complementation `E(Bᶜ) = 1 - E(B)`, the effect
bounds `0 ≤ E(B) ≤ 1` and contractivity `‖E(B)‖ ≤ 1`, and weak-operator countable additivity
(`hasSum_inner_effect_of_pairwise_disjoint`) via the four-term polarized complex measure
`TauCeti.polarizedMeasure E.diag ψ ξ`. When `H` is complete, effects are also self-adjoint and
POVMs admit compression along isometries.

## Main declarations

* `TauCeti.PosOpValMeasure X H`: the POVM structure.
* `TauCeti.PosOpValMeasure.ofEffect`, `ofEffect_effect`, `ofEffect_diag_apply`: constructor from
  normalized positive effects with diagonal weak-operator countable additivity.
* `TauCeti.PosOpValMeasure.ofFintype`, `ofFintype_effect`, `ofFintype_effect_singleton`,
  `ofFintype_diag`, `ofFintype_diag_singleton`: constructor from a finite family of positive
  operators summing to `1`.
* `TauCeti.PosOpValMeasure.effect_empty`, `effect_union`, `effect_compl`, `isSelfAdjoint_effect`,
  `isPositive_effect`, `effect_nonneg`, `effect_le_one`, `effect_mono`, `norm_effect_le_one`:
  the basic effect laws and contractivity.
* `TauCeti.PosOpValMeasure.diag_real_univ`, `diag_univ`, `diag_zero`, `diag_smul`: properties of
  the diagonal outcome measures.
* `TauCeti.PosOpValMeasure.polarizedComplexMeasure`, `polarizedComplexMeasure_def`,
  `polarizedComplexMeasure_diag`, `polarizedComplexMeasure_self_eq_withDensityᵥ`,
  `polarizedComplexMeasure_zero_left`, `polarizedComplexMeasure_zero_right`,
  `polarizedComplexMeasure_add_left`, `polarizedComplexMeasure_add_right`,
  `polarizedComplexMeasure_smul_left`, `polarizedComplexMeasure_smul_right`,
  `variation_polarizedComplexMeasure_univ_le`, and
  `TauCeti.PosOpValMeasure.hasSum_inner_effect_of_pairwise_disjoint`: sesquilinearity, variation
  bound, and weak-operator countable additivity.
* `TauCeti.PosOpValMeasure.ext_of_diag`, `ext`, `ext_iff_diag`: extensionality.
* `TauCeti.PosOpValMeasure.compress`, `isometry_of_effect_eq_compression`: compression
  `B ↦ V† E(B) V` along an isometry `V`, and automatic isometry of a compressing operator.
* `TauCeti.PosOpValMeasure.map`: pushforward along a measurable map.

## Provenance

The diagonal-measure structure, polarization proofs, and pushforward API generalize and are
adapted from:

* `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`,
* `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Polarization.lean`, and
* `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Map.lean`,

which in turn were adapted from the AIQ-Kitware DKPS formalization (Copyright (c) 2026 Kitware,
Inc., Apache-2.0) and Adam Bornemann's Spectra formalization (Copyright (c) 2026 Spectra
Formalization Project, Apache-2.0).

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Chapter 4.
* E. B. Davies, *Quantum Theory of Open Systems*, Academic Press (1976), Chapter 3.
* Adam Bornemann, *Spectra*, `Spectra/ProjValMeasure/Basic.lean`,
  https://github.com/adambornemann-glitch/Spectra
  (commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`).
* AIQ-Kitware, *DKPS formalization*,
  `ForTauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean` and
  `ForTauCeti/Analysis/InnerProductSpace/BorelCalculus/Polarization.lean`,
  https://github.com/AIQ-Kitware/aiq-dkps-formalization.
-/

public section

open MeasureTheory Filter Function
open scoped InnerProduct InnerProductSpace ENNReal Topology ComplexOrder

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A **positive operator-valued measure** (POVM) on the measurable sets of `X`, acting on a
complex inner product space `H`.

The diagonal scalar measures `diag ξ` are supplied as finite measures related to the effects by
`inner_effect`. They are uniquely determined by `effect` (see `ext`). Positivity, finite
additivity, effect bounds `0 ≤ E(B) ≤ 1`, contractivity, and weak-operator countable additivity
all follow from these laws. When `H` is complete, effects are also self-adjoint and POVMs admit
compression along isometries. -/
structure PosOpValMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The effect operator assigned to each measurable set. -/
  effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- The diagonal scalar outcome measures, carried as data. -/
  diag : H → Measure X
  /-- Each diagonal measure is finite (its total mass is `‖ξ‖ ^ 2`, by `diag_real_univ`). -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements of the effects are the diagonal measures. -/
  inner_effect : ∀ (B : Set X) (hB : MeasurableSet B) (ξ : H),
    ⟪ξ, effect B hB ξ⟫_ℂ = (((diag ξ) B).toReal : ℂ)
  /-- The whole outcome space carries the identity operator. -/
  effect_univ : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H

attribute [simp] PosOpValMeasure.effect_univ

namespace PosOpValMeasure

/-- Each scalar diagonal measure of a POVM is finite. -/
instance instIsFiniteMeasureDiag (E : PosOpValMeasure X H) (ξ : H) :
    IsFiniteMeasure (E.diag ξ) :=
  E.diag_finite ξ

/-- Construct a `PosOpValMeasure` from normalized positive effects satisfying diagonal
weak-operator countable additivity. -/
noncomputable def ofEffect (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos : ∀ (B : Set X) (hB : MeasurableSet B), 0 ≤ effect B hB)
    (huniv : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (hsum : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)), Pairwise (Disjoint on f) →
      ∀ ξ : H, HasSum (fun n => ⟪ξ, effect (f n) (hf n) ξ⟫_ℂ)
        ⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :
    PosOpValMeasure X H :=
  have hpos' (B : Set X) (hB : MeasurableSet B) : (effect B hB).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (hpos B hB)
  have hre_nonneg (B : Set X) (hB : MeasurableSet B) (ξ : H) :
      0 ≤ (⟪ξ, effect B hB ξ⟫_ℂ).re :=
    (hpos' B hB).re_inner_nonneg_right ξ
  { effect := effect
    diag := fun ξ => Measure.ofMeasurable
      (fun B hB => ENNReal.ofReal (⟪ξ, effect B hB ξ⟫_ℂ).re)
      (by
        have h0 := hsum (fun _ => ∅) (fun _ => MeasurableSet.empty)
          (fun _ _ _ => Set.disjoint_empty _) ξ
        have hzero : ⟪ξ, effect ∅ MeasurableSet.empty ξ⟫_ℂ = 0 :=
          tendsto_nhds_unique tendsto_const_nhds h0.summable.tendsto_atTop_zero
        simp [hzero])
      (fun f hf hd => by
        have hs : HasSum (fun n => (⟪ξ, effect (f n) (hf n) ξ⟫_ℂ).re)
            (⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re :=
          Complex.reCLM.hasSum (hsum f hf hd ξ)
        rw [← hs.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun n => hre_nonneg (f n) (hf n) ξ) hs.summable])
    diag_finite := fun ξ => ⟨by
      rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
      exact ENNReal.ofReal_lt_top⟩
    inner_effect := fun B hB ξ => by
      rw [Measure.ofMeasurable_apply B hB, ENNReal.toReal_ofReal (hre_nonneg B hB ξ)]
      exact (RCLike.re_eq_self_of_nonneg ((hpos' B hB).inner_nonneg_right ξ)).symm
    effect_univ := huniv }

/-- Evaluating `ofEffect` recovers the supplied effect operator. -/
@[simp]
theorem ofEffect_effect (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos : ∀ (B : Set X) (hB : MeasurableSet B), 0 ≤ effect B hB)
    (huniv : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (hsum : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)), Pairwise (Disjoint on f) →
      ∀ ξ : H, HasSum (fun n => ⟪ξ, effect (f n) (hf n) ξ⟫_ℂ)
        ⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ)
    (B : Set X) (hB : MeasurableSet B) :
    (ofEffect effect hpos huniv hsum).effect B hB = effect B hB :=
  (rfl)

/-- On measurable sets, the diagonal measure of `ofEffect` is
`ENNReal.ofReal (⟪ξ, E(B) ξ⟫_ℂ).re`. -/
theorem ofEffect_diag_apply (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos : ∀ (B : Set X) (hB : MeasurableSet B), 0 ≤ effect B hB)
    (huniv : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (hsum : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)), Pairwise (Disjoint on f) →
      ∀ ξ : H, HasSum (fun n => ⟪ξ, effect (f n) (hf n) ξ⟫_ℂ)
        ⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ)
    (ξ : H) (B : Set X) (hB : MeasurableSet B) :
    (ofEffect effect hpos huniv hsum).diag ξ B =
      ENNReal.ofReal (⟪ξ, effect B hB ξ⟫_ℂ).re := by
  dsimp only [ofEffect]
  exact Measure.ofMeasurable_apply B hB

/-- Construct a `PosOpValMeasure` on a finite measurable space `ι` from a family of positive
operators `A : ι → H →L[ℂ] H` summing to `1`. -/
noncomputable def ofFintype {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (A : ι → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1) :
    PosOpValMeasure ι H where
  effect B _ :=
    letI := Classical.decPred (· ∈ B)
    ∑ i ∈ Finset.univ.filter (· ∈ B), A i
  diag ξ := ∑ i : ι, ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re • Measure.dirac i
  diag_finite ξ := by
    have (i : ι) : IsFiniteMeasure (ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re • Measure.dirac i) :=
      (Measure.dirac i).smul_finite ENNReal.ofReal_ne_top
    infer_instance
  inner_effect B hB ξ := by
    classical
    have hquad (i : ι) : 0 ≤ ⟪ξ, A i ξ⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (hpos i)).inner_nonneg_right ξ
    have hmeas :
        (∑ i : ι, ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re • Measure.dirac i) B =
        ∑ i ∈ Finset.univ.filter (· ∈ B), ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re := by
      simp [Measure.dirac_apply' _ hB, Set.indicator_apply, Finset.sum_filter]
    rw [hmeas, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (Complex.nonneg_iff.mp (hquad _)).1]
    rw [sum_apply, inner_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ => (RCLike.re_eq_self_of_nonneg (hquad i)).symm
  effect_univ := by
    classical
    simp only [Set.mem_univ, Finset.filter_true, hsum, ContinuousLinearMap.one_def]

/-- Evaluating `ofFintype` on a measurable set sums the corresponding operators. -/
theorem ofFintype_effect {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (A : ι → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1)
    (B : Set ι) (hB : MeasurableSet B) [DecidablePred (· ∈ B)] :
    (ofFintype A hpos hsum).effect B hB = ∑ i ∈ Finset.univ.filter (· ∈ B), A i := by
  classical
  simpa only [ofFintype] using
    Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl

/-- Evaluating `ofFintype` on a measurable singleton recovers that outcome's operator. -/
@[simp]
theorem ofFintype_effect_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (A : ι → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1)
    (i : ι) (h : MeasurableSet ({i} : Set ι)) :
    (ofFintype A hpos hsum).effect {i} h = A i := by
  classical
  simp [ofFintype_effect, Finset.sum_filter]

/-- The diagonal measure of `ofFintype` at `ξ` is the weighted sum of Dirac measures. -/
theorem ofFintype_diag {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (A : ι → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1) (ξ : H) :
    (ofFintype A hpos hsum).diag ξ =
      ∑ i : ι, ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re • Measure.dirac i :=
  (rfl)

/-- The diagonal measure of `ofFintype` on a measurable singleton `{i}` is the outcome weight
`ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re`. -/
@[simp]
theorem ofFintype_diag_singleton {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (A : ι → H →L[ℂ] H) (hpos : ∀ i, 0 ≤ A i) (hsum : ∑ i, A i = 1)
    (ξ : H) (i : ι) (h : MeasurableSet ({i} : Set ι)) :
    (ofFintype A hpos hsum).diag ξ {i} = ENNReal.ofReal (⟪ξ, A i ξ⟫_ℂ).re := by
  classical
  rw [ofFintype_diag]
  simp [Measure.dirac_apply' _ h, Pi.single_apply]

/-- The effects do not depend on the measurability witness. -/
lemma effect_congr (E : PosOpValMeasure X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) :
    E.effect B₁ h₁ = E.effect B₂ h₂ := by
  subst h; rfl

/-- The diagonal identity with the effect in the first inner-product slot. -/
lemma inner_effect_apply_left (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) (ξ : H) :
    ⟪E.effect B hB ξ, ξ⟫_ℂ = (((E.diag ξ) B).toReal : ℂ) := by
  rw [← inner_conj_symm (E.effect B hB ξ) ξ, E.inner_effect, Complex.conj_ofReal]

/-- The effect of the empty measurable set is zero. -/
@[simp]
lemma effect_empty (E : PosOpValMeasure X H) : E.effect ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  simp [E.inner_effect]

/-- Every effect of a POVM is a positive operator. -/
theorem isPositive_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    (E.effect B hB).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex _).mpr fun ξ => ?_
  rw [E.inner_effect_apply_left B hB ξ]
  exact ⟨by simp, by simp⟩

/-- Every effect of a POVM on a complete inner product space is self-adjoint. -/
lemma isSelfAdjoint_effect [CompleteSpace H] (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) :
    IsSelfAdjoint (E.effect B hB) :=
  (E.isPositive_effect B hB).isSelfAdjoint

/-- Every effect of a POVM is nonnegative in the Loewner order. -/
theorem effect_nonneg (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    0 ≤ E.effect B hB :=
  (ContinuousLinearMap.nonneg_iff_isPositive).mpr (E.isPositive_effect B hB)

/-- For disjoint measurable sets, the effect of their union is the sum of their effects. -/
lemma effect_union (E : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.effect (B₁ ∪ B₂) (hB₁.union hB₂) = E.effect B₁ hB₁ + E.effect B₂ hB₂ := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  simp only [add_apply, inner_add_right, E.inner_effect, ← measureReal_def]
  rw [measureReal_union hd hB₂, Complex.ofReal_add]

/-- **Complementation**: the effect of a complement is `1 - E(B)`. -/
@[simp]
lemma effect_compl (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect Bᶜ hB.compl = ContinuousLinearMap.id ℂ H - E.effect B hB := by
  have hsum := E.effect_union hB hB.compl disjoint_compl_right
  rw [E.effect_congr (Set.union_compl_self B) (hB.union hB.compl) MeasurableSet.univ,
    E.effect_univ] at hsum
  linear_combination (norm := module) -hsum

/-- **Contractivity in the Loewner order**: every effect satisfies `E(B) ≤ 1`. -/
theorem effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect B hB ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.one_def, ← E.effect_compl B hB]
  exact E.effect_nonneg Bᶜ hB.compl

/-- Monotonicity of effects under inclusion of measurable sets. -/
theorem effect_mono (E : PosOpValMeasure X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    E.effect B₁ hB₁ ≤ E.effect B₂ hB₂ := by
  have hsum : E.effect B₂ hB₂ = E.effect B₁ hB₁ + E.effect (B₂ \ B₁) (hB₂.diff hB₁) := by
    rw [← E.effect_union hB₁ (hB₂.diff hB₁) Set.disjoint_sdiff_right]
    exact E.effect_congr (Set.union_sdiff_cancel hsub).symm _ _
  rw [hsum]
  exact le_add_of_nonneg_right (E.effect_nonneg _ _)

/-- **Contractivity**: every effect of a POVM has operator norm at most `1`. -/
lemma norm_effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    ‖E.effect B hB‖ ≤ 1 :=
  (ContinuousLinearMap.norm_le_norm_of_nonneg_of_le (E.effect_nonneg B hB)
    (E.effect_le_one B hB)).trans ContinuousLinearMap.norm_id_le

/-- The total mass of the diagonal measure as a real number. -/
@[simp]
theorem diag_real_univ (E : PosOpValMeasure X H) (ξ : H) :
    (E.diag ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  have h := congrArg Complex.re (E.inner_effect Set.univ MeasurableSet.univ ξ)
  rw [E.effect_univ, ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h.symm

/-- The total mass of the diagonal measure in `ℝ≥0∞`. -/
@[simp]
theorem diag_univ (E : PosOpValMeasure X H) (ξ : H) :
    E.diag ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  rw [← ofReal_measureReal (μ := E.diag ξ) (s := Set.univ), E.diag_real_univ,
    ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

/-- The diagonal measure of the zero vector is the zero measure. -/
@[simp]
theorem diag_zero (E : PosOpValMeasure X H) : E.diag 0 = 0 :=
  Measure.measure_univ_eq_zero.mp (by simp)

/-- Scaling a vector by `c` scales its diagonal measure by `‖c‖ₑ ^ 2`. -/
theorem diag_smul (E : PosOpValMeasure X H) (c : ℂ) (ξ : H) :
    E.diag (c • ξ) = (‖c‖ₑ ^ 2) • E.diag ξ := by
  have : IsFiniteMeasure ((‖c‖ₑ ^ 2) • E.diag ξ) := (E.diag ξ).smul_finite (by finiteness)
  refine Measure.ext fun B hB => (measureReal_eq_measureReal_iff
    (μ := E.diag (c • ξ)) (ν := (‖c‖ₑ ^ 2) • E.diag ξ) (s := B) (t := B)).mp ?_
  have h := (E.effect B hB).reApplyInnerSelf_smul ξ (c := c)
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, E.inner_effect_apply_left,
    RCLike.re_eq_complex_re, Complex.ofReal_re, ← measureReal_def] at h
  simpa only [measureReal_ennreal_smul_apply, ENNReal.toReal_pow, toReal_eNorm] using h

/-! ## Weak-operator countable additivity -/

/-- The polarized complex measure `B ↦ ⟪ψ, E(B) ξ⟫_ℂ` of a POVM. -/
noncomputable def polarizedComplexMeasure (E : PosOpValMeasure X H) (ψ ξ : H) :
    ComplexMeasure X :=
  polarizedMeasure E.diag ψ ξ

/-- The polarized complex measure of `E` is `polarizedMeasure E.diag ψ ξ`. -/
theorem polarizedComplexMeasure_def (E : PosOpValMeasure X H) (ψ ξ : H) :
    E.polarizedComplexMeasure ψ ξ = polarizedMeasure E.diag ψ ξ :=
  (rfl)

/-- Complex polarization of a matrix element of a POVM effect through the diagonal measures. -/
theorem inner_effect_eq_polarization (E : PosOpValMeasure X H) (ψ ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    ⟪ψ, E.effect B hB ξ⟫_ℂ =
      (1 / 4 : ℂ) * ((E.diag (ξ + ψ)).real B + Complex.I * (E.diag (ξ + Complex.I • ψ)).real B -
        (E.diag (ξ - ψ)).real B - Complex.I * (E.diag (ξ - Complex.I • ψ)).real B) := by
  have hpol := LinearMap.inner_polarization (E.effect B hB) ψ ξ
  simp only [ContinuousLinearMap.coe_coe, E.inner_effect, ← measureReal_def] at hpol
  exact hpol.symm

/-- The polarized complex measure evaluates to the matrix element `⟪ψ, E(B) ξ⟫_ℂ`. -/
@[simp]
theorem polarizedComplexMeasure_apply (E : PosOpValMeasure X H) (ψ ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    E.polarizedComplexMeasure ψ ξ B = ⟪ψ, E.effect B hB ξ⟫_ℂ := by
  rw [E.inner_effect_eq_polarization ψ ξ B hB]
  exact polarizedMeasure_apply _ ψ ξ hB

/-- On the diagonal, the polarized measure recovers the POVM's positive scalar measure. -/
theorem polarizedComplexMeasure_diag (E : PosOpValMeasure X H) (ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    E.polarizedComplexMeasure ξ ξ B = (((E.diag ξ) B).toReal : ℂ) := by
  rw [E.polarizedComplexMeasure_apply ξ ξ B hB, E.inner_effect B hB ξ]

/-- On the diagonal, the polarized measure is `E.diag ξ` with constant complex density `1`. -/
theorem polarizedComplexMeasure_self_eq_withDensityᵥ (E : PosOpValMeasure X H) (ξ : H) :
    E.polarizedComplexMeasure ξ ξ = (E.diag ξ).withDensityᵥ fun _ => (1 : ℂ) := by
  ext B hB
  rw [E.polarizedComplexMeasure_diag ξ B hB, MeasureTheory.withDensityᵥ_one_apply hB,
    measureReal_def]
  rfl

/-- Polarizing against the zero vector in the first argument yields zero. -/
@[simp]
theorem polarizedComplexMeasure_zero_left (E : PosOpValMeasure X H) (v : H) :
    E.polarizedComplexMeasure 0 v = 0 := by
  ext B hB
  simp [E.polarizedComplexMeasure_apply (0 : H) v B hB]

/-- Polarizing against the zero vector in the second argument yields zero. -/
@[simp]
theorem polarizedComplexMeasure_zero_right (E : PosOpValMeasure X H) (u : H) :
    E.polarizedComplexMeasure u 0 = 0 := by
  ext B hB
  simp [E.polarizedComplexMeasure_apply u (0 : H) B hB]

/-- The polarized complex measure is additive in its first (conjugate-linear) argument. -/
theorem polarizedComplexMeasure_add_left (E : PosOpValMeasure X H) (ψ ψ' ξ : H) :
    E.polarizedComplexMeasure (ψ + ψ') ξ =
      E.polarizedComplexMeasure ψ ξ + E.polarizedComplexMeasure ψ' ξ := by
  ext B hB
  simp [E.polarizedComplexMeasure_apply _ _ B hB, inner_add_left]

/-- The polarized complex measure is additive in its second (linear) argument. -/
theorem polarizedComplexMeasure_add_right (E : PosOpValMeasure X H) (ψ ξ ξ' : H) :
    E.polarizedComplexMeasure ψ (ξ + ξ') =
      E.polarizedComplexMeasure ψ ξ + E.polarizedComplexMeasure ψ ξ' := by
  ext B hB
  simp [E.polarizedComplexMeasure_apply _ _ B hB, map_add, inner_add_right]

/-- The first argument of the polarized complex measure is conjugate-homogeneous. -/
theorem polarizedComplexMeasure_smul_left (E : PosOpValMeasure X H) (c : ℂ) (ψ ξ : H) :
    E.polarizedComplexMeasure (c • ψ) ξ = (star c) • E.polarizedComplexMeasure ψ ξ := by
  ext B hB
  rw [E.polarizedComplexMeasure_apply _ _ B hB, _root_.smul_apply,
    E.polarizedComplexMeasure_apply _ _ B hB, inner_smul_left, starRingEnd_apply, smul_eq_mul]

/-- The second argument of the polarized complex measure is homogeneous. -/
theorem polarizedComplexMeasure_smul_right (E : PosOpValMeasure X H) (c : ℂ) (ψ ξ : H) :
    E.polarizedComplexMeasure ψ (c • ξ) = c • E.polarizedComplexMeasure ψ ξ := by
  ext B hB
  simp [E.polarizedComplexMeasure_apply _ _ B hB, map_smul, inner_smul_right]

/-- The total variation of the polarized complex measure is at most `2 ‖ψ‖ ‖ξ‖`. -/
theorem variation_polarizedComplexMeasure_univ_le (E : PosOpValMeasure X H) (ψ ξ : H) :
    (E.polarizedComplexMeasure ψ ξ).variation Set.univ ≤ ENNReal.ofReal (2 * ‖ψ‖ * ‖ξ‖) :=
  TauCeti.variation_polarizedMeasure_univ_le E.diag E.diag_real_univ
    E.polarizedComplexMeasure_smul_left E.polarizedComplexMeasure_smul_right ψ ξ

/-- **Weak-operator countable additivity**: for a countable pairwise disjoint family of
measurable sets `f i` and any vectors `ψ, ξ`, the series `∑ i, ⟪ψ, E(f i) ξ⟫_ℂ` converges
unconditionally to `⟪ψ, E(⋃ i, f i) ξ⟫_ℂ`. -/
theorem hasSum_inner_effect_of_pairwise_disjoint (E : PosOpValMeasure X H)
    {ι : Type*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f)) (ψ ξ : H) :
    HasSum (fun i => ⟪ψ, E.effect (f i) (hf i) ξ⟫_ℂ)
      ⟪ψ, E.effect (⋃ i, f i) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  have h := (E.polarizedComplexMeasure ψ ξ).hasSum_of_disjoint_iUnion hf hdisj
  have hfun : (fun i => (E.polarizedComplexMeasure ψ ξ) (f i)) =
      fun i => ⟪ψ, E.effect (f i) (hf i) ξ⟫_ℂ :=
    funext fun i => E.polarizedComplexMeasure_apply ψ ξ (f i) (hf i)
  rw [hfun, E.polarizedComplexMeasure_apply ψ ξ (⋃ i, f i) (MeasurableSet.iUnion hf)] at h
  exact h

/-! ## Extensionality -/

private lemma ext_fields {E F : PosOpValMeasure X H} (heff : E.effect = F.effect)
    (hdiag : E.diag = F.diag) : E = F := by
  obtain ⟨p, d, _, _, _⟩ := E
  obtain ⟨q, e, _, _, _⟩ := F
  obtain rfl : p = q := heff
  obtain rfl : d = e := hdiag
  rfl

/-- Two POVMs with the same diagonal scalar measures are equal. -/
theorem ext_of_diag {E F : PosOpValMeasure X H} (h : ∀ ξ : H, E.diag ξ = F.diag ξ) : E = F := by
  refine ext_fields ?_ (funext h)
  funext B hB
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [E.inner_effect, F.inner_effect, h ξ]

/-- Two POVMs agreeing on all measurable-set effects are equal. -/
@[ext]
theorem ext {E F : PosOpValMeasure X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), E.effect B hB = F.effect B hB) : E = F := by
  refine ext_of_diag fun ξ => Measure.ext fun B hB => (measureReal_eq_measureReal_iff
    (μ := E.diag ξ) (ν := F.diag ξ) (s := B) (t := B)).mp ?_
  have hr : ((E.diag ξ).real B : ℂ) = ((F.diag ξ).real B : ℂ) := by
    rw [measureReal_def, measureReal_def, ← E.inner_effect B hB ξ, ← F.inner_effect B hB ξ,
      h B hB]
  exact Complex.ofReal_injective hr

/-- Equality of POVMs is equivalent to equality of all diagonal scalar measures. -/
theorem ext_iff_diag {E F : PosOpValMeasure X H} :
    E = F ↔ ∀ ξ : H, E.diag ξ = F.diag ξ :=
  ⟨fun h ξ => by rw [h], ext_of_diag⟩

/-! ## Compression and pushforward -/

section Compression

variable [CompleteSpace H]

/-- **Compression** of a POVM along an isometry `V : H →ₗᵢ[ℂ] K`: the effect on `B` is
`V† E(B) V`, and the diagonal measure at `ξ` is `E.diag (V ξ)`. -/
noncomputable def compress {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) : PosOpValMeasure X H where
  effect B hB := (E.effect B hB).compression V.toContinuousLinearMap
  diag ξ := E.diag (V ξ)
  diag_finite ξ := E.diag_finite (V ξ)
  inner_effect B hB ξ := by
    rw [ContinuousLinearMap.inner_compression_apply]
    exact E.inner_effect B hB (V ξ)
  effect_univ := by
    rw [E.effect_univ, ← ContinuousLinearMap.one_def, ContinuousLinearMap.compression_one V,
      ContinuousLinearMap.one_def]

/-- Evaluating the compressed POVM gives `V† E(B) V`. -/
@[simp]
theorem compress_effect {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (B : Set X) (hB : MeasurableSet B) :
    (E.compress V).effect B hB = (E.effect B hB).compression V.toContinuousLinearMap :=
  (rfl)

/-- The diagonal measure of the compressed POVM at `ξ` is `E.diag (V ξ)`. -/
@[simp]
theorem compress_diag {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X K) (V : H →ₗᵢ[ℂ] K) (ξ : H) :
    (E.compress V).diag ξ = E.diag (V ξ) :=
  (rfl)

/-- Compressing by the identity isometry leaves the POVM unchanged. -/
@[simp]
theorem compress_id (E : PosOpValMeasure X H) :
    E.compress (LinearIsometry.id : H →ₗᵢ[ℂ] H) = E :=
  PosOpValMeasure.ext fun B hB => by
    simp [compress_effect]

/-- Compressing along a composite isometry is iterated compression. -/
theorem compress_comp {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (E : PosOpValMeasure X L) (W : K →ₗᵢ[ℂ] L) (V : H →ₗᵢ[ℂ] K) :
    E.compress (W.comp V) = (E.compress W).compress V :=
  PosOpValMeasure.ext_of_diag fun ξ => by
    simp [LinearIsometry.coe_comp]

/-- Any bounded linear operator compressing one POVM onto another is automatically an
isometry. -/
theorem isometry_of_effect_eq_compression {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : PosOpValMeasure X H) (Q : PosOpValMeasure X K) (V : H →L[ℂ] K)
    (h : ∀ B hB, E.effect B hB = (Q.effect B hB).compression V) : Isometry V := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
  have hu := h Set.univ MeasurableSet.univ
  rw [ContinuousLinearMap.compression_def, E.effect_univ, Q.effect_univ] at hu
  simpa [ContinuousLinearMap.one_def] using hu.symm

end Compression

/-- Push a POVM forward along a measurable map. -/
noncomputable def map {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) : PosOpValMeasure Y H where
  effect B hB := E.effect (f ⁻¹' B) (hf hB)
  diag ξ := Measure.map f (E.diag ξ)
  diag_finite _ := inferInstance
  inner_effect B hB ξ := by
    simpa only [Measure.map_apply hf hB] using E.inner_effect (f ⁻¹' B) (hf hB) ξ
  effect_univ := by simpa only [Set.preimage_univ] using E.effect_univ

/-- Evaluating the pushed-forward POVM evaluates the preimage. -/
@[simp]
theorem map_effect {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) (B : Set Y) (hB : MeasurableSet B) :
    (E.map f hf).effect B hB = E.effect (f ⁻¹' B) (hf hB) :=
  (rfl)

/-- Diagonal measures push forward along the same measurable map. -/
@[simp]
theorem map_diag {Y : Type*} [MeasurableSpace Y] (E : PosOpValMeasure X H)
    (f : X → Y) (hf : Measurable f) (ξ : H) :
    (E.map f hf).diag ξ = Measure.map f (E.diag ξ) :=
  (rfl)

/-- Pushing forward along the identity leaves the POVM unchanged. -/
@[simp]
theorem map_id (E : PosOpValMeasure X H) : E.map (id : X → X) measurable_id = E := by
  ext B hB
  simp

/-- Pushing forward along a composition is iterated pushforward. -/
@[simp]
theorem map_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] (E : PosOpValMeasure X H)
    (f : X → Y) (g : Y → Z) (hf : Measurable f) (hg : Measurable g) :
    (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) := by
  ext B hB
  simp [Set.preimage_comp]

end PosOpValMeasure

end TauCeti
