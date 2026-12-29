/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted from: Spectra (https://github.com/adambornemann-glitch/Spectra),
  `Spectra/ProjValMeasure/Basic.lean` at commit
  `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`.
Copyright (c) 2026 Spectra Formalization Project.
Authors: Adam Bornemann
Released under the Apache 2.0 license.
-/
/-
Adapted from: `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`
  (carrier structure, effect/additivity laws, diagonal measure laws, and extensionality).
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Opus 5, qwen3.8-27b-dbirks-hyperqwen-huge
-/
/-
Adapted from: `TauCeti/Analysis/InnerProductSpace/ProjValMeasure/Map.lean`
  (measurable pushforward `map`, `map_effect`, `map_diag`, `map_id`, and `map_map`).
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities

/-!
# Positive operator-valued measures

A positive operator-valued measure (POVM) on a measurable space `X`, acting on a complex Hilbert
space `H`, assigns to each measurable set `B ⊆ X` a bounded operator `effect B hB : H →L[ℂ] H`
such that `effect univ = 1` and each vector `ξ : H` has a finite scalar measure `diag ξ` with
`⟪ξ, effect B hB ξ⟫_ℂ = ((diag ξ B).toReal : ℂ)`.

The structure, API, and many proofs adapt `TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic`
(itself adapted from Spectra and the AIQ-Kitware DKPS formalization), omitting the multiplicativity
axiom `proj_inter`; the measurable pushforward (`map`, `map_effect`, `map_diag`, `map_id`,
`map_map`) adapts `TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map`.
Positivity, self-adjointness, contractivity (`0 ≤ effect B hB ≤ 1` and `‖effect B hB‖ ≤ 1`),
monotonicity, finite additivity, complementation, and weak-operator countable additivity follow
from the structure's laws. Conversely, `PosOpValMeasure.mkOfEffect` constructs a POVM from the
classical weak-operator countably additive axioms.

## Main declarations

* `TauCeti.PosOpValMeasure X H`: the structure carrying `effect` and the diagonal measures `diag`.
* `TauCeti.PosOpValMeasure.mkOfEffect`: constructs a POVM from positive operators summing weakly
  to the identity on countable measurable partitions.
* `TauCeti.PosOpValMeasure.isSelfAdjoint_effect`, `isPositive_effect`, `effect_nonneg`,
  `effect_le_one`, `effect_mono`, `norm_effect_le_one`, `effect_union`, `effect_biUnion_finset`,
  `effect_compl`, `effect_empty`: the classical effect and additivity laws.
* `TauCeti.PosOpValMeasure.diag_real_univ`, `diag_univ`, `diag_zero`, `diag_smul`, `diag_neg`,
  `diag_add_add_diag_sub`: diagonal scalar measure properties.
* `TauCeti.PosOpValMeasure.hasSum_inner_effect_self_of_pairwise_disjoint` and
  `hasSum_inner_effect_of_pairwise_disjoint`: weak-operator countable additivity.
* `TauCeti.PosOpValMeasure.ext_of_diag`, `ext`, `ext_iff_diag`: extensionality from either data
  field.
* `TauCeti.PosOpValMeasure.map`: measurable pushforward (outcome-label transport), with
  `map_id` and `map_map`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Chapter 4.
* M. A. Naimark, *On a representation of additive operator set functions*, C. R. (Doklady) Acad.
  Sci. URSS 41 (1943), 359–361.
* Adam Bornemann, *Spectra*, `Spectra/ProjValMeasure/Basic.lean`,
  https://github.com/adambornemann-glitch/Spectra
  (commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`).
* AIQ-Kitware, *DKPS formalization*,
  `ForTauCeti/Analysis/InnerProductSpace/ProjValMeasure/Basic.lean`,
  https://github.com/AIQ-Kitware/aiq-dkps-formalization.
* `TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic` and
  `TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map`.
-/

public section

open MeasureTheory Filter Function
open scoped ComplexOrder InnerProduct InnerProductSpace ENNReal Topology

namespace TauCeti

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The structure -/

/-- A **positive operator-valued measure** (POVM) on the measurable sets of `X`, acting on a
complex Hilbert space `H`.

The diagonal scalar measures `diag ξ` are carried as finite measures related to the effects by
`inner_effect`, and are uniquely determined by `effect` (see `ext`). Positivity, self-adjointness,
contractivity, finite additivity, and weak-operator countable additivity follow from these laws. -/
structure PosOpValMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The effect operator assigned to each measurable set. -/
  effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- The diagonal scalar measures, carried as data. -/
  diag : H → Measure X
  /-- Each diagonal measure is finite (its mass is `‖ξ‖ ^ 2`, by `diag_real_univ`). -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements of the effects are the diagonal measures. -/
  inner_effect : ∀ (B : Set X) (hB : MeasurableSet B) (ξ : H),
    ⟪ξ, effect B hB ξ⟫_ℂ = (((diag ξ) B).toReal : ℂ)
  /-- The whole space carries the identity. -/
  effect_univ : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H

attribute [simp] PosOpValMeasure.effect_univ

namespace PosOpValMeasure

/-! ## Classical axioms recovered as theorems -/

/-- Each scalar diagonal measure is finite. -/
instance instIsFiniteMeasureDiag (E : PosOpValMeasure X H) (ξ : H) :
    IsFiniteMeasure (E.diag ξ) :=
  E.diag_finite ξ

/-- The diagonal identity with the effect in the first inner-product slot. -/
lemma inner_effect_apply_left (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) (ξ : H) :
    ⟪E.effect B hB ξ, ξ⟫_ℂ = (((E.diag ξ) B).toReal : ℂ) := by
  rw [← inner_conj_symm (E.effect B hB ξ) ξ, E.inner_effect, Complex.conj_ofReal]

/-- The effects do not depend on the measurability witness. -/
lemma effect_congr (E : PosOpValMeasure X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) :
    E.effect B₁ h₁ = E.effect B₂ h₂ := by
  subst h; rfl

/-- The effect of the empty measurable set is zero. -/
@[simp]
lemma effect_empty (E : PosOpValMeasure X H) : E.effect ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  simp [E.inner_effect]

/-- Every effect is self-adjoint. -/
lemma isSelfAdjoint_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    IsSelfAdjoint (E.effect B hB) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, E.inner_effect_apply_left, E.inner_effect]

/-- Every effect is a positive operator. -/
theorem isPositive_effect (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    (E.effect B hB).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).mpr ⟨E.isSelfAdjoint_effect B hB, fun ξ => ?_⟩
  rw [E.inner_effect_apply_left]
  exact_mod_cast ENNReal.toReal_nonneg

/-- Every effect is nonnegative in the Loewner order. -/
theorem effect_nonneg (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    0 ≤ E.effect B hB :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (E.isPositive_effect B hB)

/-- For disjoint measurable sets, the effect of their union is the sum of their effects. -/
lemma effect_union (E : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.effect (B₁ ∪ B₂) (hB₁.union hB₂) = E.effect B₁ hB₁ + E.effect B₂ hB₂ := by
  refine ContinuousLinearMap.eq_of_diagonal _ _ fun ξ => ?_
  simp only [add_apply, inner_add_right, E.inner_effect,
    measure_union hd hB₂,
    ENNReal.toReal_add (measure_ne_top (μ := E.diag ξ) (s := B₁))
      (measure_ne_top (μ := E.diag ξ) (s := B₂))]
  push_cast
  ring

/-- For a finite pairwise disjoint family of measurable sets, the effect of their union is the
sum of their effects. -/
lemma effect_biUnion_finset {ι : Type*} (E : PosOpValMeasure X H) (s : Finset ι)
    {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : (s : Set ι).Pairwise (Disjoint on f)) :
    E.effect (⋃ i ∈ s, f i) (Finset.measurableSet_biUnion s fun i _ => hf i) =
      ∑ i ∈ s, E.effect (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (E.effect_congr (by simp) _ MeasurableSet.empty).trans E.effect_empty
  | @insert a t hat ih =>
    have hdt : (t : Set ι).Pairwise (Disjoint on f) :=
      hdisj.mono (by simp [Finset.coe_insert])
    have hd : Disjoint (f a) (⋃ i ∈ t, f i) :=
      Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr fun hi =>
        hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi hat).symm
    rw [Finset.sum_insert hat, ← ih hdt,
      ← E.effect_union (hf a) (Finset.measurableSet_biUnion t fun i _ => hf i) hd]
    exact E.effect_congr (by simp) _ _

/-- The effect of a complement is the complementary effect `1 - E(B)`. -/
@[simp]
lemma effect_compl (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect Bᶜ hB.compl = ContinuousLinearMap.id ℂ H - E.effect B hB := by
  have hsum := E.effect_union hB hB.compl disjoint_compl_right
  rw [E.effect_congr (Set.union_compl_self B) (hB.union hB.compl) MeasurableSet.univ,
    E.effect_univ] at hsum
  linear_combination (norm := module) -hsum

/-- Every effect is bounded above by the identity in the Loewner order. -/
theorem effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    E.effect B hB ≤ 1 := by
  rw [← sub_nonneg, ContinuousLinearMap.one_def, ← E.effect_compl B hB]
  exact E.effect_nonneg Bᶜ hB.compl

/-- Effects are monotone under inclusion of measurable sets. -/
theorem effect_mono (E : PosOpValMeasure X H) {B C : Set X}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    E.effect B hB ≤ E.effect C hC := by
  have hsplit : E.effect C hC = E.effect B hB + E.effect (C \ B) (hC.diff hB) := by
    rw [← E.effect_union hB (hC.diff hB) Set.disjoint_sdiff_right]
    exact E.effect_congr (Set.union_sdiff_cancel hBC).symm _ _
  rw [hsplit]
  exact le_add_of_nonneg_right (E.effect_nonneg (C \ B) (hC.diff hB))

/-- Every effect is a contraction in operator norm. -/
theorem norm_effect_le_one (E : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    ‖E.effect B hB‖ ≤ 1 :=
  (CStarAlgebra.norm_le_one_iff_of_nonneg _ (E.effect_nonneg B hB)).mpr (E.effect_le_one B hB)

/-! ## Diagonal scalar measures -/

/-- The total real mass of the diagonal measure `E.diag ξ` is `‖ξ‖ ^ 2`. -/
@[simp]
theorem diag_real_univ (E : PosOpValMeasure X H) (ξ : H) :
    (E.diag ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  have h : (((E.diag ξ) Set.univ).toReal : ℂ) = (‖ξ‖ ^ 2 : ℂ) := by
    rw [← E.inner_effect Set.univ MeasurableSet.univ ξ, E.effect_univ,
      ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [measureReal_def]
  exact_mod_cast h

/-- The total extended-real mass of the diagonal measure `E.diag ξ` is `‖ξ‖ₑ ^ 2`. -/
@[simp]
theorem diag_univ (E : PosOpValMeasure X H) (ξ : H) :
    E.diag ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  calc E.diag ξ Set.univ
      = ENNReal.ofReal ((E.diag ξ).real Set.univ) := by
          rw [measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top (μ := E.diag ξ) (s := Set.univ))]
    _ = ENNReal.ofReal (‖ξ‖ ^ 2) := by rw [E.diag_real_univ]
    _ = ‖ξ‖ₑ ^ 2 := by rw [ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

/-- The diagonal scalar measure of the zero vector is the zero measure. -/
@[simp]
theorem diag_zero (E : PosOpValMeasure X H) : E.diag 0 = 0 := by
  refine Measure.ext fun B hB => ?_
  have h : (((E.diag 0) B).toReal : ℂ) = 0 := by
    rw [← E.inner_effect B hB 0, inner_zero_left]
  have hr : ((E.diag 0) B).toReal = 0 := by exact_mod_cast h
  have hne : (E.diag 0) B ≠ ⊤ := measure_ne_top (μ := E.diag 0) (s := B)
  simp [(ENNReal.toReal_eq_zero_iff _).mp hr |>.resolve_right hne]

private lemma diag_real_eq_re_inner_effect (E : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) (ξ : H) :
    (E.diag ξ).real B = (⟪ξ, E.effect B hB ξ⟫_ℂ).re := by
  rw [measureReal_def, E.inner_effect B hB ξ, Complex.ofReal_re]

private lemma measure_eq_of_real_eq {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (B : Set X), MeasurableSet B → μ.real B = ν.real B) : μ = ν :=
  Measure.ext fun B hB =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ B) (measure_ne_top ν B)).mp (h B hB)

/-- Scaling a vector by `c` scales its diagonal scalar measure by `‖c‖ₑ ^ 2`. -/
theorem diag_smul (E : PosOpValMeasure X H) (c : ℂ) (ξ : H) :
    E.diag (c • ξ) = (‖c‖ₑ ^ 2) • E.diag ξ := by
  have : IsFiniteMeasure ((‖c‖ₑ ^ 2) • E.diag ξ) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_lt_top) (measure_lt_top _ _)⟩
  refine measure_eq_of_real_eq fun B hB => ?_
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_pow, toReal_eNorm,
    E.diag_real_eq_re_inner_effect B hB, E.diag_real_eq_re_inner_effect B hB,
    map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul]
  simp [sq, Complex.mul_re, mul_assoc]

/-- Negating a vector leaves its diagonal scalar measure unchanged. -/
@[simp]
theorem diag_neg (E : PosOpValMeasure X H) (ξ : H) : E.diag (-ξ) = E.diag ξ := by
  simpa using E.diag_smul (-1 : ℂ) ξ

/-- **Parallelogram law for diagonal measures**: the sum of the diagonal measures of `ξ + η` and
`ξ - η` equals twice the sum of the diagonal measures of `ξ` and `η`. -/
theorem diag_add_add_diag_sub (E : PosOpValMeasure X H) (ξ η : H) :
    E.diag (ξ + η) + E.diag (ξ - η) = (2 : ℝ≥0∞) • E.diag ξ + (2 : ℝ≥0∞) • E.diag η := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • E.diag ξ) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((2 : ℝ≥0∞) • E.diag η) :=
    ⟨by rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  refine measure_eq_of_real_eq fun B hB => ?_
  rw [measureReal_add_apply, measureReal_add_apply, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofNat]
  simp only [E.diag_real_eq_re_inner_effect B hB, map_add, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
  ring

/-! ## Weak-operator countable additivity -/

/-- Diagonal weak-operator countable additivity on countable pairwise disjoint measurable
families. -/
theorem hasSum_inner_effect_self_of_pairwise_disjoint {ι : Type*} [Countable ι]
    (E : PosOpValMeasure X H) {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Disjoint on f)) (ξ : H) :
    HasSum (fun i => ⟪ξ, E.effect (f i) (hf i) ξ⟫_ℂ)
      ⟪ξ, E.effect (⋃ i, f i) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  simp_rw [E.inner_effect]
  have htsum : ∑' i, E.diag ξ (f i) = E.diag ξ (⋃ i, f i) :=
    (measure_iUnion hdisj hf).symm
  have hne : ∑' i, E.diag ξ (f i) ≠ ⊤ := by
    rw [htsum]; exact measure_ne_top (μ := E.diag ξ) (s := ⋃ i, f i)
  have hreal : HasSum (fun i => (E.diag ξ (f i)).toReal) ((E.diag ξ (⋃ i, f i)).toReal) := by
    rw [← htsum, ENNReal.tsum_toReal_eq fun i => measure_ne_top (μ := E.diag ξ) (s := f i)]
    exact ENNReal.hasSum_toReal hne
  exact Complex.ofRealCLM.hasSum hreal

/-- Weak-operator countable additivity of a POVM on countable pairwise disjoint measurable
families. -/
theorem hasSum_inner_effect_of_pairwise_disjoint {ι : Type*} [Countable ι]
    (E : PosOpValMeasure X H) {f : ι → Set X} (hf : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Disjoint on f)) (η ξ : H) :
    HasSum (fun i => ⟪η, E.effect (f i) (hf i) ξ⟫_ℂ)
      ⟪η, E.effect (⋃ i, f i) (MeasurableSet.iUnion hf) ξ⟫_ℂ := by
  have h1 := E.hasSum_inner_effect_self_of_pairwise_disjoint hf hdisj (ξ + η)
  have h2 := E.hasSum_inner_effect_self_of_pairwise_disjoint hf hdisj (ξ + Complex.I • η)
  have h3 := E.hasSum_inner_effect_self_of_pairwise_disjoint hf hdisj (ξ - η)
  have h4 := E.hasSum_inner_effect_self_of_pairwise_disjoint hf hdisj (ξ - Complex.I • η)
  have hcomb := (((h1.add (h2.mul_left Complex.I)).sub h3).sub (h4.mul_left Complex.I)).mul_left
    (1 / 4 : ℂ)
  have hpol (B : Set X) (hB : MeasurableSet B) :
      (1 / 4 : ℂ) *
        (⟪ξ + η, E.effect B hB (ξ + η)⟫_ℂ +
          Complex.I * ⟪ξ + Complex.I • η, E.effect B hB (ξ + Complex.I • η)⟫_ℂ -
          ⟪ξ - η, E.effect B hB (ξ - η)⟫_ℂ -
          Complex.I * ⟪ξ - Complex.I • η, E.effect B hB (ξ - Complex.I • η)⟫_ℂ) =
        ⟪η, E.effect B hB ξ⟫_ℂ :=
    LinearMap.inner_polarization (E.effect B hB).toLinearMap η ξ
  simpa only [hpol] using hcomb

/-! ## Constructor from weak-operator countable additivity -/

/-- Construct a `PosOpValMeasure` from positive operators satisfying `effect univ = 1` and
countable additivity of diagonal matrix elements on pairwise disjoint measurable sequences. -/
noncomputable def mkOfEffect
    (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos : ∀ (B : Set X) (hB : MeasurableSet B), (effect B hB).IsPositive)
    (huniv : effect Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (hadd : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)), Pairwise (Disjoint on f) →
      ∀ ξ : H,
        HasSum (fun n => ⟪ξ, effect (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :
    PosOpValMeasure X H where
  effect := effect
  diag ξ := Measure.ofMeasurable
    (fun B hB => ENNReal.ofReal (⟪ξ, effect B hB ξ⟫_ℂ).re)
    (by
      have h0 : ⟪ξ, effect ∅ MeasurableSet.empty ξ⟫_ℂ = 0 :=
        tendsto_nhds_unique tendsto_const_nhds
          (hadd (fun _ => ∅) (fun _ => MeasurableSet.empty) (fun _ _ _ => Set.empty_disjoint _)
            ξ).summable.tendsto_atTop_zero
      simp [h0])
    (fun f hf hdisj => by
      have hre : HasSum (fun n => (⟪ξ, effect (f n) (hf n) ξ⟫_ℂ).re)
          (⟪ξ, effect (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re :=
        Complex.reCLM.hasSum (hadd f hf hdisj ξ)
      have hnn (B : Set X) (hB : MeasurableSet B) : 0 ≤ (⟪ξ, effect B hB ξ⟫_ℂ).re :=
        (Complex.nonneg_iff.mp ((hpos B hB).inner_nonneg_right ξ)).1
      rw [← hre.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => hnn (f n) (hf n)) hre.summable])
  diag_finite ξ := ⟨by
    rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩
  inner_effect B hB ξ := by
    rw [Measure.ofMeasurable_apply B hB]
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp ((hpos B hB).inner_nonneg_right ξ)
    rw [ENNReal.toReal_ofReal hre]
    exact Complex.ext rfl him.symm
  effect_univ := huniv

/-- Evaluating `mkOfEffect` recovers the supplied effect operators. -/
@[simp]
theorem mkOfEffect_effect
    (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos huniv hadd) (B : Set X) (hB : MeasurableSet B) :
    (mkOfEffect effect hpos huniv hadd).effect B hB = effect B hB :=
  (rfl)

/-- Evaluating the diagonal measure of `mkOfEffect` on a measurable set gives the real part of the
diagonal matrix element as an extended nonnegative real. -/
@[simp]
theorem mkOfEffect_diag_apply
    (effect : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (hpos huniv hadd) (ξ : H) (B : Set X) (hB : MeasurableSet B) :
    (mkOfEffect effect hpos huniv hadd).diag ξ B =
      ENNReal.ofReal (⟪ξ, effect B hB ξ⟫_ℂ).re := by
  have h := (mkOfEffect effect hpos huniv hadd).inner_effect B hB ξ
  rw [mkOfEffect_effect] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  rw [hre, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ## Extensionality -/

private lemma ext_fields {E F : PosOpValMeasure X H} (heff : E.effect = F.effect)
    (hdiag : E.diag = F.diag) : E = F := by
  obtain ⟨e, d, _, _, _⟩ := E
  obtain ⟨f, g, _, _, _⟩ := F
  obtain rfl : e = f := heff
  obtain rfl : d = g := hdiag
  rfl

/-- Two POVMs with the same diagonal scalar measures are equal. -/
theorem ext_of_diag {E F : PosOpValMeasure X H} (h : ∀ ξ : H, E.diag ξ = F.diag ξ) :
    E = F := by
  refine ext_fields ?_ (funext h)
  funext B hB
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  rw [E.inner_effect, F.inner_effect, h ξ]

/-- Two POVMs agreeing on all measurable-set effects are equal. -/
@[ext]
theorem ext {E F : PosOpValMeasure X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), E.effect B hB = F.effect B hB) :
    E = F := by
  refine ext_of_diag fun ξ => Measure.ext fun B hB => ?_
  have hr : (((E.diag ξ) B).toReal : ℂ) = (((F.diag ξ) B).toReal : ℂ) := by
    rw [← E.inner_effect B hB ξ, ← F.inner_effect B hB ξ, h B hB]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (μ := E.diag ξ) (s := B))
      (measure_ne_top (μ := F.diag ξ) (s := B))).mp
    (by exact_mod_cast hr)

/-- Equality of POVMs is equivalent to equality of all diagonal scalar measures. -/
theorem ext_iff_diag {E F : PosOpValMeasure X H} :
    E = F ↔ ∀ ξ : H, E.diag ξ = F.diag ξ :=
  ⟨fun h ξ => by rw [h], ext_of_diag⟩

/-! ## Measurable pushforward -/

/-- Push a positive operator-valued measure forward along a measurable map. -/
noncomputable def map (E : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f) :
    PosOpValMeasure Y H where
  effect B hB := E.effect (f ⁻¹' B) (hf hB)
  diag ξ := Measure.map f (E.diag ξ)
  diag_finite _ := inferInstance
  inner_effect B hB ξ := by
    simpa only [Measure.map_apply hf hB] using E.inner_effect (f ⁻¹' B) (hf hB) ξ
  effect_univ := by
    simpa only [Set.preimage_univ] using E.effect_univ

/-- Evaluating the transported POVM on a measurable set evaluates its preimage. -/
@[simp]
theorem map_effect (E : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f)
    (B : Set Y) (hB : MeasurableSet B) :
    (E.map f hf).effect B hB = E.effect (f ⁻¹' B) (hf hB) :=
  (rfl)

/-- Diagonal scalar measures are pushed forward by the same measurable map. -/
@[simp]
theorem map_diag (E : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f) (ξ : H) :
    (E.map f hf).diag ξ = Measure.map f (E.diag ξ) :=
  (rfl)

/-- Transport along the identity measurable map leaves the POVM unchanged. -/
@[simp]
theorem map_id (E : PosOpValMeasure X H) :
    E.map (id : X → X) measurable_id = E := by
  ext B hB
  simp only [map_effect, Set.preimage_id]

/-- Transport along two measurable maps equals transport along their composition. -/
@[simp]
theorem map_map (E : PosOpValMeasure X H) (f : X → Y) (g : Y → Z)
    (hf : Measurable f) (hg : Measurable g) :
    (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) := by
  ext B hB
  simp only [map_effect, Set.preimage_comp]

end PosOpValMeasure

end TauCeti
