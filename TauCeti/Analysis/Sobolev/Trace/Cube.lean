/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Marginal
import TauCeti.Analysis.Sobolev.Trace.Interval
import TauCeti.Data.ENNReal.Mul
import TauCeti.Logic.Function.Update

/-!
# Parameterized and cube pointwise `L²` Sobolev inequalities

Building on the one-dimensional interval inequality
`TauCeti.eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq` in
`TauCeti.Analysis.Sobolev.Trace.Interval`, this file proves the parameterized one-dimensional
inequality over an arbitrary `SFinite` measure space `(Ω, σ)` via Tonelli's theorem
(`TauCeti.lintegral_eNorm_sq_le_setLIntegral_mul_lintegral_eNorm_sq_add_lintegral`), and iterates
it over the coordinates of an axis-aligned cube `Icc x₀ (fun d ↦ x₀ d + ε)` via Cauchy–Schwarz and
marginal Lebesgue integrals (`lmarginal`) to obtain the pointwise cube bound
(`TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc`).

## Main results

* `TauCeti.lintegral_eNorm_sq_le_setLIntegral_mul_lintegral_eNorm_sq_add_lintegral`: parameterized
  1D pointwise `L²` inequality integrated over an `SFinite` measure space `(Ω, σ)`.
* `TauCeti.lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc`: iterated pointwise `L²` inequality at
  any point `x` of a cube `Icc x₀ (fun d ↦ x₀ d + ε)` (`0 < ε`) for a word-indexed family of
  measurable functions.

## Provenance

Adapted from `New.lintegral_sobolev_trace` and `New.sobolev_trace_cube` in
`src/Lib/General/Analysis/PackingAndSobolev.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory Function Set ENNReal Fintype Measure

namespace TauCeti

/-! ### Parameterized 1D pointwise `L²` inequality -/

private theorem lintegral_mul_add_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c₁ c₂ : ℝ} {f g : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal c₁ * (f x + ENNReal.ofReal c₂ * g x) ∂μ =
      ENNReal.ofReal c₁ * ((∫⁻ x, f x ∂μ) + ENNReal.ofReal c₂ * ∫⁻ x, g x ∂μ) := by
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_left hf,
    lintegral_const_mul' _ _ ofReal_ne_top]

/-- **Parameterized 1D pointwise `L²` Sobolev inequality.** Let `(Ω, σ)` be an `SFinite` measure
space, `E` a real seminormed space with `[OpensMeasurableSpace E]`, `a < b`, and `t ∈ [a, b]`.
Assume that `↿g` and `↿B` are measurable, and that for `σ`-almost all `ω`, `s ↦ g s ω` is
continuous on `[a, b]` and has a derivative at every `s ∈ (a, b)` of norm at most `B s ω`. Then
`∫⁻ ω, ‖g t ω‖ₑ ^ 2 ∂σ` is at most
`∫⁻ s in Icc a b, ENNReal.ofReal (2 / (b - a)) * (∫⁻ ω, ‖g s ω‖ₑ ^ 2 ∂σ +`
`ENNReal.ofReal ((b - a) ^ 2) * ∫⁻ ω, ENNReal.ofReal (B s ω ^ 2) ∂σ)`. -/
theorem lintegral_eNorm_sq_le_setLIntegral_mul_lintegral_eNorm_sq_add_lintegral {Ω E : Type*}
    [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {g : ℝ → Ω → E} {B : ℝ → Ω → ℝ} (hg : Measurable ↿g) (hB : Measurable ↿B)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hderiv : ∀ᵐ ω : Ω ∂σ, ContinuousOn (fun s : ℝ ↦ g s ω) (Icc a b) ∧
      ∀ s ∈ Ioo a b, ∃ c : E, HasDerivAt (fun r : ℝ ↦ g r ω) c s ∧ ‖c‖ ≤ B s ω) :
    ∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ ≤
      ∫⁻ s : ℝ in Icc a b, ENNReal.ofReal (2 / (b - a)) *
        (∫⁻ ω : Ω, ‖g s ω‖ₑ ^ 2 ∂σ +
          ENNReal.ofReal ((b - a) ^ 2) * ∫⁻ ω : Ω, ENNReal.ofReal (B s ω ^ 2) ∂σ) := by
  have : 0 < b - a := sub_pos.mpr hab
  have hswap : Measurable fun p : Ω × ℝ ↦
      ENNReal.ofReal (2 / (b - a) * (‖g p.2 p.1‖ ^ 2 + (b - a) ^ 2 * B p.2 p.1 ^ 2)) := by
    have : Measurable fun p : Ω × ℝ ↦ g p.2 p.1 := hg.comp measurable_swap
    have : Measurable fun p : Ω × ℝ ↦ B p.2 p.1 := hB.comp measurable_swap
    fun_prop
  calc ∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ
      ≤ ∫⁻ ω, (∫⁻ s in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (‖g s ω‖ ^ 2 + (b - a) ^ 2 * B s ω ^ 2))) ∂σ :=
        lintegral_mono_ae (hderiv.mono fun ω hω ↦
          eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq hab hω.1 hω.2 ht)
    _ = ∫⁻ s in Icc a b, ∫⁻ ω,
          ENNReal.ofReal (2 / (b - a) * (‖g s ω‖ ^ 2 + (b - a) ^ 2 * B s ω ^ 2)) ∂σ :=
        lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        have hpt (ω : Ω) :
            ENNReal.ofReal (2 / (b - a) * (‖g s ω‖ ^ 2 + (b - a) ^ 2 * B s ω ^ 2)) =
              ENNReal.ofReal (2 / (b - a)) *
                (‖g s ω‖ₑ ^ 2 + ENNReal.ofReal ((b - a) ^ 2) * ENNReal.ofReal (B s ω ^ 2)) := by
          rw [ENNReal.ofReal_mul_add_mul (sq_nonneg _) (sq_nonneg _) (sq_nonneg _),
            ofReal_pow (norm_nonneg _), ofReal_norm]
        simp_rw [hpt]
        have hg_s : Measurable fun ω : Ω ↦ ‖g s ω‖ₑ ^ 2 := by
          have : Measurable fun ω : Ω ↦ g s ω := hg.comp measurable_prodMk_left
          fun_prop
        exact lintegral_mul_add_mul hg_s

/-! ### Iterated pointwise `L²` inequality on a cube -/

private theorem lintegral_mul_add_mul_sum {α L : Type*} [MeasurableSpace α] [Fintype L]
    {μ : Measure α} {c₁ c₂ : ℝ} {f : α → ℝ≥0∞} {g : L → α → ℝ≥0∞}
    (hf : Measurable f) (hg : ∀ l : L, Measurable (g l)) :
    ∫⁻ x, ENNReal.ofReal c₁ * (f x + ENNReal.ofReal c₂ * ∑ l : L, g l x) ∂μ =
      ENNReal.ofReal c₁ * ((∫⁻ x, f x ∂μ) + ENNReal.ofReal c₂ * ∑ l : L, ∫⁻ x, g l x ∂μ) := by
  rw [lintegral_mul_add_mul hf, lintegral_finsetSum _ fun l _ ↦ hg l]

private theorem lintegral_ofReal_sum_mul_norm_sq_le {Ω E L : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [Fintype L] {h : L → Ω → E} (hh : ∀ l : L, Measurable (h l)) {ε Λ : ℝ} :
    ENNReal.ofReal (ε ^ 2) * ∫⁻ ω : Ω, ENNReal.ofReal ((∑ l : L, Λ * ‖h l ω‖) ^ 2) ∂σ ≤
      ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) * ∑ l : L, ∫⁻ ω : Ω, ‖h l ω‖ₑ ^ 2 ∂σ := by
  have hpt (ω : Ω) : ENNReal.ofReal ((∑ l : L, Λ * ‖h l ω‖) ^ 2) ≤
      ENNReal.ofReal (Fintype.card L * Λ ^ 2) * ∑ l : L, ‖h l ω‖ₑ ^ 2 := by
    have hsq : (∑ l : L, Λ * ‖h l ω‖) ^ 2 ≤ (Fintype.card L * Λ ^ 2) * ∑ l : L, ‖h l ω‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : L ↦ Λ * ‖h l ω‖)
      simpa only [Finset.card_univ, mul_pow, ← Finset.mul_sum, mul_assoc] using this
    refine (ofReal_mono hsq).trans_eq ?_
    have hcard_nonneg : (0 : ℝ) ≤ Fintype.card L * Λ ^ 2 := by positivity
    simp [ofReal_mul hcard_nonneg,
      ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), ofReal_pow (norm_nonneg _), ofReal_norm]
  have hf_meas (l : L) : Measurable fun ω : Ω ↦ ‖h l ω‖ₑ ^ 2 := by
    have := hh l
    fun_prop
  calc ENNReal.ofReal (ε ^ 2) * ∫⁻ ω, ENNReal.ofReal ((∑ l : L, Λ * ‖h l ω‖) ^ 2) ∂σ
      ≤ ENNReal.ofReal (ε ^ 2) *
          (ENNReal.ofReal (Fintype.card L * Λ ^ 2) * ∑ l : L, ∫⁻ ω, ‖h l ω‖ₑ ^ 2 ∂σ) := by
        gcongr
        exact (lintegral_mono hpt).trans_eq (by
          rw [lintegral_const_mul' _ _ ofReal_ne_top,
            lintegral_finsetSum _ fun l _ ↦ hf_meas l])
    _ = _ := by rw [← mul_assoc, ← ofReal_mul (sq_nonneg ε), mul_assoc]

private theorem lmarginal_eNorm_sq_step {L D : Type*} [Fintype L] [DecidableEq D]
    {μ : D → Measure ℝ} {normSq : List L → (D → ℝ) → ℝ≥0∞}
    (hmeas : ∀ i : List L, Measurable (normSq i))
    {x₀ x : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (d : D) (s : Finset D) (i : List L) {M : ℝ≥0∞}
    (hstep : ∀ y : s → ℝ, (∀ j : s, y j ∈ Icc (x₀ j) (x₀ j + ε)) →
      normSq i (updateFinset x s y) ≤ ∫⁻ t, ENNReal.ofReal (2 / ε) *
        (normSq i (update (updateFinset x s y) d t) +
          ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
            ∑ l : L, normSq (l :: i) (update (updateFinset x s y) d t)) ∂μ d)
    (hi : (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq i (update z d t) ∂μ d) ∂μ) x ≤ M)
    (hcons : ∀ l : L, (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq (l :: i) (update z d t) ∂μ d) ∂μ) x ≤ M)
    (hμ : ∀ j : D, μ j = volume.restrict (Icc (x₀ j) (x₀ j + ε))) :
    (∫⋯∫⁻_s, normSq i ∂μ) x ≤
      ENNReal.ofReal (2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) * M := by
  have : SFinite (μ d) := hμ d ▸ inferInstance
  have hslice (j : List L) : Measurable fun y : s → ℝ ↦
      ∫⁻ t, normSq j (update (updateFinset x s y) d t) ∂μ d :=
    (((hmeas j).comp measurable_update').lintegral_prod_right').comp measurable_updateFinset
  have hpi : (Measure.pi fun j : s ↦ μ j) = (Measure.pi fun _ : s ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun j : s ↦ Icc (x₀ j) (x₀ j + ε)) := by simp_rw [hμ, ← restrict_pi_pi]
  calc (∫⋯∫⁻_s, normSq i ∂μ) x
      ≤ ENNReal.ofReal (2 / ε) *
          ((∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq i (update z d t) ∂μ d) ∂μ) x +
            ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
              ∑ l : L, (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq (l :: i) (update z d t) ∂μ d) ∂μ) x) := by
        simp only [lmarginal]
        rw [← lintegral_mul_add_mul_sum (hslice i) (fun l ↦ hslice (l :: i)), hpi]
        refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y hy ↦ ?_
        refine (hstep y fun j ↦ hy j (mem_univ j)).trans_eq ?_
        exact lintegral_mul_add_mul_sum ((hmeas i).comp (measurable_update _))
          (fun l ↦ (hmeas (l :: i)).comp (measurable_update _))
    _ ≤ ENNReal.ofReal (2 / ε) *
          (M + ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) * ∑ _l : L, M) := by
        gcongr with l; exact hcons l
    _ = ENNReal.ofReal (2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) * M := by
        have hcoeff : ENNReal.ofReal (2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) =
            ENNReal.ofReal (2 / ε) * (1 + ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
              Fintype.card L) := by
          have hreal : 2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2) =
              2 / ε * (1 + (ε ^ 2 * Fintype.card L * Λ ^ 2) * Fintype.card L) := by ring
          rw [hreal, ENNReal.ofReal_mul_add_mul zero_le_one (by positivity) (by positivity),
            ofReal_one, ofReal_natCast]
        rw [hcoeff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem lintegral_eNorm_sq_le_lmarginal_ofReal_pow_mul {Ω E L D : Type*}
    [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [Fintype L] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (hmeas : ∀ i : List L, Measurable ↿(f i))
    {x₀ x : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (hx : x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε)) (s : Finset D)
    (hderiv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L), i.length < s.card →
      ∀ (d : D) (z : D → ℝ), z ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) →
      ContinuousOn (fun r : ℝ ↦ f i (update z d r) ω) (Icc (x₀ d) (x₀ d + ε)) ∧
      ∀ t ∈ Ioo (x₀ d) (x₀ d + ε), ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (update z d r) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update z d t) ω‖)
    {M : ℝ≥0∞}
    (hM : ∀ i : List L, i.length ≤ s.card →
      (∫⋯∫⁻_s, (fun z ↦ ∫⁻ ω : Ω, ‖f i z ω‖ₑ ^ 2 ∂σ)
        ∂fun d : D ↦ volume.restrict (Icc (x₀ d) (x₀ d + ε))) x ≤ M) :
    ∫⁻ ω : Ω, ‖f [] x ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ s.card) * M := by
  let normSq (i : List L) (z : D → ℝ) : ℝ≥0∞ := ∫⁻ ω, ‖f i z ω‖ₑ ^ 2 ∂σ
  let μ (d : D) : Measure ℝ := volume.restrict (Icc (x₀ d) (x₀ d + ε))
  have hnormSq_meas (i : List L) : Measurable (normSq i) :=
    ((continuous_eNorm.measurable.comp (hmeas i)).pow_const 2).lintegral_prod_right'
  induction s using Finset.induction generalizing M with
  | empty =>
    simpa only [Finset.card_empty, pow_zero, ofReal_one, one_mul, lmarginal_empty] using
      hM [] (Nat.zero_le 0)
  | insert d s hd ih =>
    rw [Finset.card_insert_of_notMem hd] at hderiv hM ⊢
    rw [pow_succ, ofReal_mul (by positivity), mul_assoc]
    refine ih (hderiv.mono fun ω hω i hi ↦ hω i (Nat.lt_succ_of_lt hi)) fun i hi ↦ ?_
    have hM' (j : List L) (hj : j.length ≤ s.card + 1) :
        (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq j (update z d t) ∂μ d) ∂μ) x ≤ M := by
      rw [← lmarginal_insert' _ (hnormSq_meas j) hd]
      exact hM j hj
    refine lmarginal_eNorm_sq_step hnormSq_meas hε d s i (fun y hy ↦ ?_)
      (hM' i (Nat.le_succ_of_le hi))
      (fun l ↦ hM' (l :: i) (by simpa [List.length_cons] using Nat.succ_le_succ hi)) (fun _ ↦ rfl)
    set z : D → ℝ := updateFinset x s y with hz_def
    have hz : z ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) := updateFinset_mem_Icc hx hy
    have hupd : update z d (x d) = z :=
      update_eq_self_iff.mpr (by simp only [hz_def, updateFinset_def, hd, ↓reduceDIte])
    have hslice_meas (k : List L) : Measurable (uncurry fun r ω ↦ f k (update z d r) ω) := by
      have hup : Measurable fun p : ℝ × Ω ↦ (update z d p.1, p.2) := by fun_prop
      exact (hmeas k).comp hup
    have hB_meas : Measurable (uncurry fun r ω ↦ ∑ l : L, Λ * ‖f (l :: i) (update z d r) ω‖) := by
      have (l : L) : Measurable fun p : ℝ × Ω ↦ f (l :: i) (update z d p.1) p.2 :=
        hslice_meas (l :: i)
      fun_prop
    have h := lintegral_eNorm_sq_le_setLIntegral_mul_lintegral_eNorm_sq_add_lintegral
      (hslice_meas i) hB_meas (lt_add_of_pos_right (x₀ d) hε) ⟨hx.1 d, hx.2 d⟩
      (hderiv.mono fun ω hω ↦ hω i (Nat.lt_succ_of_le hi) d z hz)
    have htrace : normSq i z ≤ ∫⁻ r : ℝ in Icc (x₀ d) (x₀ d + ε),
        ENNReal.ofReal (2 / ε) * (normSq i (update z d r) +
          ENNReal.ofReal (ε ^ 2) *
            ∫⁻ ω : Ω, ENNReal.ofReal ((∑ l : L, Λ * ‖f (l :: i) (update z d r) ω‖) ^ 2) ∂σ) := by
      simpa only [normSq, hupd, add_sub_cancel_left] using h
    refine htrace.trans (setLIntegral_mono' measurableSet_Icc fun r _ ↦
      mul_le_mul_right (add_le_add_right
        (lintegral_ofReal_sum_mul_norm_sq_le
          (fun l ↦ (hslice_meas (l :: i)).comp (measurable_prodMk_left (x := r)))) _) _)

/-- **Pointwise `L²` Sobolev inequality on a cube.** Let `D` and `L` be finite types, `σ` an
`SFinite` measure on `Ω`, and `E` a real seminormed space with `[OpensMeasurableSpace E]`. For
every word `i : List L`, let `f i z ω` be measurable in `(z, ω)`. Let `x₀ : D → ℝ`, `0 < ε`, and
`x ∈ Icc x₀ (fun j ↦ x₀ j + ε)`. Assume that for `σ`-almost all `ω`, every word `i` of length
`< Fintype.card D`, every coordinate `d : D`, and every `z` in the cube
`Icc x₀ (fun j ↦ x₀ j + ε)`, the slice `r ↦ f i (update z d r) ω` is continuous on
`[x₀ d, x₀ d + ε]` and has a derivative on `(x₀ d, x₀ d + ε)` of norm at most
`∑ l, Λ * ‖f (l :: i) (update z d t) ω‖`, and that the `L²` integral of `f i` over the cube and `Ω`
is at most `K` for all words `i` of length at most `Fintype.card D`. Then for the empty word `[]`,
`∫⁻ ω, ‖f [] x ω‖ₑ ^ 2 ∂σ` is at most
`ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K`. -/
theorem lintegral_eNorm_sq_le_ofReal_pow_mul_of_mem_Icc {Ω E L D : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype L] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (hmeas : ∀ i : List L, Measurable ↿(f i))
    {x₀ x : D → ℝ} {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε) (hx : x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε))
    (hderiv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L), i.length < Fintype.card D →
      ∀ (d : D) (z : D → ℝ), z ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) →
      ContinuousOn (fun r : ℝ ↦ f i (update z d r) ω) (Icc (x₀ d) (x₀ d + ε)) ∧
      ∀ t ∈ Ioo (x₀ d) (x₀ d + ε), ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (update z d r) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update z d t) ω‖)
    (hcube : ∀ i : List L, i.length ≤ Fintype.card D →
      ∫⁻ z : D → ℝ in Icc x₀ (fun j : D ↦ x₀ j + ε), ∫⁻ ω : Ω, ‖f i z ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] x ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K := by
  have hM : ∀ i : List L, i.length ≤ (Finset.univ : Finset D).card →
      (∫⋯∫⁻_(Finset.univ : Finset D), (fun z ↦ ∫⁻ ω : Ω, ‖f i z ω‖ₑ ^ 2 ∂σ)
        ∂fun d : D ↦ volume.restrict (Icc (x₀ d) (x₀ d + ε))) x ≤ K := by
    intro i hi
    rw [← lintegral_eq_lmarginal_univ x, ← restrict_pi_pi, pi_univ_Icc, ← volume_pi]
    exact hcube i (by simpa only [Finset.card_univ] using hi)
  simpa only [Finset.card_univ] using
    lintegral_eNorm_sq_le_lmarginal_ofReal_pow_mul f hmeas hε hx Finset.univ
      (by simpa only [Finset.card_univ] using hderiv) hM

end TauCeti
