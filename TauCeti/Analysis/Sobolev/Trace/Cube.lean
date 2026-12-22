/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Marginal
import TauCeti.Analysis.Sobolev.Trace.Interval
import TauCeti.Data.ENNReal.Mul
import TauCeti.Data.Finset.Update
import TauCeti.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm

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
        rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_left' hg_s.aemeasurable,
          lintegral_const_mul' _ _ ofReal_ne_top]

/-! ### Iterated pointwise `L²` inequality on a cube -/

private theorem lmarginal_eNorm_sq_step {L D : Type*} [Fintype L] [DecidableEq D]
    {μ : D → Measure ℝ} {normSq : List L → (D → ℝ) → ℝ≥0∞}
    {x₀ x : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (d : D) (s : Finset D) (i : List L) {M : ℝ≥0∞}
    (hmeas_i : Measurable (normSq i)) (hmeas_cons : ∀ l : L, Measurable (normSq (l :: i)))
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
  have hslice {j : List L} (hj : Measurable (normSq j)) : Measurable fun y : s → ℝ ↦
      ∫⁻ t, normSq j (update (updateFinset x s y) d t) ∂μ d :=
    ((hj.comp measurable_update').lintegral_prod_right').comp measurable_updateFinset
  have hpi : (Measure.pi fun j : s ↦ μ j) = (Measure.pi fun _ : s ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun j : s ↦ Icc (x₀ j) (x₀ j + ε)) := by simp_rw [hμ, ← restrict_pi_pi]
  calc (∫⋯∫⁻_s, normSq i ∂μ) x
      ≤ ENNReal.ofReal (2 / ε) *
          ((∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq i (update z d t) ∂μ d) ∂μ) x +
            ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
              ∑ l : L, (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq (l :: i) (update z d t) ∂μ d) ∂μ) x) := by
        simp only [lmarginal]
        rw [← lintegral_mul_add_mul_finsetSum (hslice hmeas_i).aemeasurable
          (fun l _ ↦ (hslice (hmeas_cons l)).aemeasurable), hpi]
        refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y hy ↦ ?_
        refine (hstep y fun j ↦ hy j (mem_univ j)).trans_eq ?_
        exact lintegral_mul_add_mul_finsetSum
          (hmeas_i.comp (measurable_update _)).aemeasurable
          (fun l _ ↦ ((hmeas_cons l).comp (measurable_update _)).aemeasurable)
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
    (f : List L → (D → ℝ) → Ω → E)
    {x₀ x : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (hx : x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε)) (s : Finset D)
    (hmeas : ∀ i : List L, i.length ≤ s.card → Measurable ↿(f i))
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
  induction s using Finset.induction generalizing M with
  | empty =>
    simpa only [Finset.card_empty, pow_zero, ofReal_one, one_mul, lmarginal_empty] using
      hM [] (Nat.zero_le 0)
  | insert d s hd ih =>
    rw [Finset.card_insert_of_notMem hd] at hmeas hderiv hM ⊢
    have hnormSq_meas (j : List L) (hj : j.length ≤ s.card + 1) : Measurable (normSq j) :=
      ((continuous_eNorm.measurable.comp (hmeas j hj)).pow_const 2).lintegral_prod_right'
    rw [pow_succ, ofReal_mul (by positivity), mul_assoc]
    refine ih (fun i hi ↦ hmeas i (Nat.le_succ_of_le hi))
      (hderiv.mono fun ω hω i hi ↦ hω i (Nat.lt_succ_of_lt hi)) fun i hi ↦ ?_
    have hM' (j : List L) (hj : j.length ≤ s.card + 1) :
        (∫⋯∫⁻_s, (fun z ↦ ∫⁻ t, normSq j (update z d t) ∂μ d) ∂μ) x ≤ M := by
      rw [← lmarginal_insert' _ (hnormSq_meas j hj) hd]
      exact hM j hj
    refine lmarginal_eNorm_sq_step hε d s i (hnormSq_meas i (Nat.le_succ_of_le hi))
      (fun l ↦ hnormSq_meas (l :: i) (Nat.succ_le_succ hi)) (fun y hy ↦ ?_)
      (hM' i (Nat.le_succ_of_le hi)) (fun l ↦ hM' (l :: i) (Nat.succ_le_succ hi)) (fun _ ↦ rfl)
    set z : D → ℝ := updateFinset x s y with hz_def
    have hz : z ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) := updateFinset_mem_Icc hx hy
    have hupd : update z d (x d) = z :=
      update_eq_self_iff.mpr (by simp only [hz_def, updateFinset_def, hd, ↓reduceDIte])
    have hslice_meas (k : List L) (hk : k.length ≤ s.card + 1) :
        Measurable (uncurry fun r ω ↦ f k (update z d r) ω) := by
      have hup : Measurable fun p : ℝ × Ω ↦ (update z d p.1, p.2) := by fun_prop
      exact (hmeas k hk).comp hup
    have hB_meas : Measurable (uncurry fun r ω ↦ ∑ l : L, Λ * ‖f (l :: i) (update z d r) ω‖) :=
      Finset.measurable_sum _ fun l _ ↦
        measurable_const.mul
          (continuous_norm.measurable.comp (hslice_meas (l :: i) (Nat.succ_le_succ hi)))
    have h := lintegral_eNorm_sq_le_setLIntegral_mul_lintegral_eNorm_sq_add_lintegral
      (hslice_meas i (Nat.le_succ_of_le hi)) hB_meas (lt_add_of_pos_right (x₀ d) hε)
      ⟨hx.1 d, hx.2 d⟩
      (hderiv.mono fun ω hω ↦ hω i (Nat.lt_succ_of_le hi) d z hz)
    have htrace : normSq i z ≤ ∫⁻ r : ℝ in Icc (x₀ d) (x₀ d + ε),
        ENNReal.ofReal (2 / ε) * (normSq i (update z d r) +
          ENNReal.ofReal (ε ^ 2) *
            ∫⁻ ω : Ω, ENNReal.ofReal ((∑ l : L, Λ * ‖f (l :: i) (update z d r) ω‖) ^ 2) ∂σ) := by
      simpa only [normSq, hupd, add_sub_cancel_left] using h
    refine htrace.trans (setLIntegral_mono' measurableSet_Icc fun r _ ↦
      mul_le_mul_right (add_le_add_right ?_ _) _)
    rw [mul_assoc (ε ^ 2), ofReal_mul (sq_nonneg ε), mul_assoc]
    gcongr
    simpa only [Finset.card_univ] using lintegral_ofReal_finsetSum_mul_norm_sq_le (μ := σ)
      (s := Finset.univ) (h := fun l ω ↦ f (l :: i) (update z d r) ω) (fun l _ ↦
        ((continuous_eNorm.measurable.comp ((hslice_meas (l :: i) (Nat.succ_le_succ hi)).comp
          measurable_prodMk_left)).pow_const 2).aemeasurable) Λ

/-- **Pointwise `L²` Sobolev inequality on a cube.** Let `D` and `L` be finite types, `σ` an
`SFinite` measure on `Ω`, and `E` a real seminormed space with `[OpensMeasurableSpace E]`. For
every word `i : List L` of length at most `Fintype.card D`, let `f i z ω` be measurable in
`(z, ω)`. Let `x₀ : D → ℝ`, `0 < ε`, and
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
    (f : List L → (D → ℝ) → Ω → E)
    (hmeas : ∀ i : List L, i.length ≤ Fintype.card D → Measurable ↿(f i))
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
    lintegral_eNorm_sq_le_lmarginal_ofReal_pow_mul f hε hx Finset.univ
      (by simpa only [Finset.card_univ] using hmeas)
      (by simpa only [Finset.card_univ] using hderiv) hM

end TauCeti
