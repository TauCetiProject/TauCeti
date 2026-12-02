/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# Pointwise Sobolev trace inequalities on intervals and cubes

This file proves elementary pointwise `L²` Sobolev trace inequalities for functions valued in an
arbitrary real seminormed space `E`, first on a closed interval `[a, b]` and then iterated over the
coordinates of an axis-aligned cube `Icc x₀ (fun d ↦ x₀ d + ε)` with an arbitrary `SFinite`
parameter measure `σ`.

For a real-valued function `g : ℝ → ℝ` continuous on `[a, b]` (`a < b`) with derivative on `(a, b)`
bounded in absolute value by `b_deriv`, applying the intermediate value theorem and the
one-dimensional area formula (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`) on `(a, b)`
to `φ(t) = g t ^ 2 * (t - b) / (b - a)` bounds `‖g a‖ₑ²` by the integral over `[a, b]` of
`2 / (b - a) * (‖g t‖² + (b - a)² * b_deriv t²)`. Composing with a unit norming functional from the
Hahn–Banach theorem (`exists_dual_vector`) extends this immediately to any real seminormed space `E`
(`TauCeti.eNorm_sq_le_setLIntegral_sobolevTrace_Icc`).

Integrating against an `SFinite` measure `σ` via Tonelli's theorem and Cauchy–Schwarz yields the
parameterized trace inequality (`TauCeti.lintegral_eNorm_sq_le_setLIntegral_sobolevTrace`), and
iterating over a finite coordinate set `D` via marginal Lebesgue integrals (`lmarginal`) yields the
cube-corner Sobolev trace inequality (`TauCeti.lintegral_eNorm_sq_le_sobolevTrace_cube`).

## Main results

* `TauCeti.eNorm_sq_le_setLIntegral_sobolevTrace_Icc`: one-dimensional scale-invariant Sobolev
  trace inequality on `[a, b]` (`a < b`) for functions into any real seminormed space `E`.
* `TauCeti.lintegral_eNorm_sq_le_setLIntegral_sobolevTrace`: parameterized 1D Sobolev trace
  inequality integrated over an `SFinite` measure space `(Ω, σ)`.
* `TauCeti.lintegral_eNorm_sq_le_sobolevTrace_cube`: iterated Sobolev trace inequality at any
  corner `x₀` of a cube `Icc x₀ (fun d ↦ x₀ d + ε)` (`0 < ε`) for a word-indexed family of
  measurable functions.

## Provenance

Adapted from `New.sobolev_trace`, `New.lintegral_sobolev_trace`, and `New.sobolev_trace_cube` in
`src/Lib/General/Analysis/PackingAndSobolev.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open MeasureTheory Function Set ENNReal Fintype Measure

namespace TauCeti

/-! ### One-dimensional Sobolev trace on `[a, b]` -/

private theorem eNorm_sq_le_setLIntegral_sobolevTrace_Icc_real {g b_deriv : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ c : ℝ, HasDerivAt g c t ∧ |c| ≤ b_deriv t) :
    ‖g a‖ₑ ^ 2 ≤ ∫⁻ t : ℝ in Icc a b,
      ENNReal.ofReal (2 / (b - a) * (g t ^ 2 + (b - a) ^ 2 * b_deriv t ^ 2)) := by
  choose! g' hg' norm_g'_le using hderiv
  set L : ℝ := b - a
  have hL : 0 < L := sub_pos.mpr hab
  let φ (t : ℝ) : ℝ := g t ^ 2 * (t - b) / L
  let φ' (t : ℝ) : ℝ := (2 * g t * g' t * (t - b) + g t ^ 2) / L
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    ((hcont.pow 2).mul (continuousOn_id.sub continuousOn_const)).div_const L
  have hφ_deriv (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt φ (φ' t) t :=
    ((((hg' t ht).pow 2).mul ((hasDerivAt_id t).sub_const b)).div_const L).congr_deriv
      (by simp only [φ', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq,
        Pi.pow_apply])
  have hφ'_le (t : ℝ) (ht : t ∈ Ioo a b) :
      |φ' t| ≤ 2 / L * (g t ^ 2 + L ^ 2 * b_deriv t ^ 2) := by
    have htb : |t - b| ≤ L := by rw [abs_of_nonpos (sub_nonpos.mpr ht.2.le)]; linarith [ht.1]
    have hnum : |2 * g t * g' t * (t - b) + g t ^ 2| ≤ (|g t| + L * |g' t|) ^ 2 := by
      calc |2 * g t * g' t * (t - b) + g t ^ 2|
          ≤ 2 * |g t| * |g' t| * |t - b| + g t ^ 2 :=
            (abs_add_le _ _).trans (by simp [abs_mul])
        _ ≤ 2 * |g t| * |g' t| * L + g t ^ 2 := by gcongr
        _ ≤ (|g t| + L * |g' t|) ^ 2 := by nlinarith [sq_abs (g t), sq_nonneg (L * |g' t|)]
    calc |φ' t| = |2 * g t * g' t * (t - b) + g t ^ 2| / L := by
          simp [φ', abs_div, abs_of_pos hL]
      _ ≤ 2 * (g t ^ 2 + (L * |g' t|) ^ 2) / L := by
          gcongr; exact hnum.trans (by nlinarith [sq_abs (g t), sq_nonneg (|g t| - L * |g' t|)])
      _ ≤ 2 / L * (g t ^ 2 + L ^ 2 * b_deriv t ^ 2) := by
          rw [mul_pow, mul_div_right_comm]; gcongr; exact norm_g'_le t ht
  have hvol : ‖g a‖ₑ ^ 2 = volume (Icc (φ a) (φ b)) := by
    rw [Real.volume_Icc]
    have hsub : φ b - φ a = g a ^ 2 := by
      simp only [φ, sub_self, mul_zero, zero_div, zero_sub, L]; field_simp [hL.ne']; ring
    rw [hsub, ← sq_abs (g a), ← Real.norm_eq_abs, ← ofReal_norm, ← ofReal_pow (norm_nonneg _)]
  have hsub : Icc (φ a) (φ b) ⊆ φ '' Ioo a b ∪ {φ a, φ b} := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab.le hφ_cont hy
    rcases eq_or_lt_of_le ht.1 with rfl | hta; · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le ht.2 with rfl | htb; · exact Or.inr (Or.inr rfl)
    exact Or.inl ⟨t, ⟨hta, htb⟩, rfl⟩
  calc ‖g a‖ₑ ^ 2 = volume (Icc (φ a) (φ b)) := hvol
    _ ≤ volume (φ '' Ioo a b ∪ {φ a, φ b}) := measure_mono hsub
    _ ≤ volume (φ '' Ioo a b) + volume ({φ a, φ b} : Set ℝ) := measure_union_le _ _
    _ = volume (φ '' Ioo a b) := by
      rw [Set.Finite.measure_zero (Set.toFinite ({φ a, φ b} : Set ℝ)), add_zero]
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal |φ' t| := by
      simpa using addHaar_image_le_lintegral_abs_det_fderiv volume measurableSet_Ioo
        fun t ht ↦ (hφ_deriv t ht).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ t in Ioo a b, ENNReal.ofReal (2 / L * (g t ^ 2 + L ^ 2 * b_deriv t ^ 2)) :=
      setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ofReal_mono (hφ'_le t ht)
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (2 / L * (g t ^ 2 + L ^ 2 * b_deriv t ^ 2)) :=
      setLIntegral_congr Ioo_ae_eq_Icc

/-- **One-dimensional Sobolev trace inequality.** Let `g : ℝ → E` take values in a real seminormed
space `E`, let `a < b`, assume `g` is continuous on `[a, b]`, and suppose that at every
`t ∈ (a, b)`, `g` has a derivative of norm at most `b_deriv t`. Then `‖g a‖ₑ ^ 2` is at most
`∫⁻ t in Icc a b, ENNReal.ofReal (2 / (b - a) * (‖g t‖ ^ 2 + (b - a) ^ 2 * b_deriv t ^ 2))`. -/
theorem eNorm_sq_le_setLIntegral_sobolevTrace_Icc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {b_deriv : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ c : E, HasDerivAt g c t ∧ ‖c‖ ≤ b_deriv t) :
    ‖g a‖ₑ ^ 2 ≤ ∫⁻ t : ℝ in Icc a b,
      ENNReal.ofReal (2 / (b - a) * (‖g t‖ ^ 2 + (b - a) ^ 2 * b_deriv t ^ 2)) := by
  by_cases hga : ‖g a‖ = 0
  · simp [← ofReal_norm, hga]
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector ℝ (g a) hga
  have hreal : ∀ t ∈ Ioo a b,
      ∃ c : ℝ, HasDerivAt (fun s ↦ φ (g s)) c t ∧ |c| ≤ b_deriv t := by
    intro t ht
    obtain ⟨c, hc, hcb⟩ := hderiv t ht
    have hφc : HasFDerivAt (φ ∘ g) (φ ∘L ContinuousLinearMap.toSpanSingleton ℝ c) t :=
      .of_isLittleOTVS <| by
        simpa [Function.comp_def] using φ.isBigOTVS_comp.trans_isLittleOTVS hc.isLittleOTVS
    refine ⟨φ c, by simpa [Function.comp_def] using hφc.hasDerivAt, ?_⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm c)).trans (by simpa [hφ_norm] using hcb)
  have : 0 < b - a := sub_pos.mpr hab
  calc ‖g a‖ₑ ^ 2 = ‖φ (g a)‖ₑ ^ 2 := by simp [hφ_apply]
    _ ≤ ∫⁻ t : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (φ (g t) ^ 2 + (b - a) ^ 2 * b_deriv t ^ 2)) :=
        eNorm_sq_le_setLIntegral_sobolevTrace_Icc_real hab
          (φ.continuous.comp_continuousOn hcont) hreal
    _ ≤ ∫⁻ t : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (‖g t‖ ^ 2 + (b - a) ^ 2 * b_deriv t ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Icc fun t _ ↦ ofReal_mono ?_
        rw [← sq_abs (φ (g t))]; gcongr; simpa [hφ_norm] using φ.le_opNorm (g t)

/-! ### Parameterized 1D Sobolev trace -/

private theorem lintegral_mul_add_mul_sum {α L : Type*} [MeasurableSpace α] [Fintype L]
    {μ : Measure α} {c₁ c₂ : ℝ} {f : α → ℝ≥0∞} {g : L → α → ℝ≥0∞}
    (hf : Measurable f) (hg : ∀ l : L, Measurable (g l)) :
    ∫⁻ x, ENNReal.ofReal c₁ * (f x + ENNReal.ofReal c₂ * ∑ l : L, g l x) ∂μ =
      ENNReal.ofReal c₁ * ((∫⁻ x, f x ∂μ) + ENNReal.ofReal c₂ * ∑ l : L, ∫⁻ x, g l x ∂μ) := by
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_left hf,
    lintegral_const_mul' _ _ ofReal_ne_top, lintegral_finsetSum _ fun l _ ↦ hg l]

/-- **Parameterized 1D Sobolev trace inequality.** Let `(Ω, σ)` be an `SFinite` measure space, `E`
a real seminormed space with `[OpensMeasurableSpace E]`, `L` a finite type, and `a < b`. Assume
that `↿g` and each `↿(h l)` are measurable, and that for `σ`-almost all `ω`, `s ↦ g s ω` is
continuous on `[a, b]` and has a derivative at every `t ∈ (a, b)` of norm at most
`∑ l, Λ * ‖h l t ω‖`. Then `∫⁻ ω, ‖g a ω‖ₑ ^ 2 ∂σ` is at most
`∫⁻ t in Icc a b, ENNReal.ofReal (2 / (b - a)) * (∫⁻ ω, ‖g t ω‖ₑ ^ 2 ∂σ +`
`ENNReal.ofReal ((b - a) ^ 2 * Fintype.card L * Λ ^ 2) * ∑ l, ∫⁻ ω, ‖h l t ω‖ₑ ^ 2 ∂σ)`. -/
theorem lintegral_eNorm_sq_le_setLIntegral_sobolevTrace {Ω E L : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype L]
    {g : ℝ → Ω → E} {h : L → ℝ → Ω → E}
    (hg : Measurable ↿g) (hh : ∀ l : L, Measurable ↿(h l))
    {a b Λ : ℝ} (hab : a < b)
    (hderiv : ∀ᵐ ω : Ω ∂σ, ContinuousOn (fun s : ℝ ↦ g s ω) (Icc a b) ∧
      ∀ t ∈ Ioo a b, ∃ c : E, HasDerivAt (fun s : ℝ ↦ g s ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖h l t ω‖) :
    ∫⁻ ω : Ω, ‖g a ω‖ₑ ^ 2 ∂σ ≤
      ∫⁻ t : ℝ in Icc a b, ENNReal.ofReal (2 / (b - a)) *
        (∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ +
          ENNReal.ofReal ((b - a) ^ 2 * Fintype.card L * Λ ^ 2) *
            ∑ l : L, ∫⁻ ω : Ω, ‖h l t ω‖ₑ ^ 2 ∂σ) := by
  have : 0 < b - a := sub_pos.mpr hab
  have hswap : Measurable fun p : Ω × ℝ ↦
      ENNReal.ofReal (2 / (b - a) * (‖g p.2 p.1‖ ^ 2 +
        (b - a) ^ 2 * (∑ l : L, Λ * ‖h l p.2 p.1‖) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (((continuous_norm.measurable.comp (hg.comp measurable_swap)).pow_const 2).add
        (measurable_const.mul ((Finset.measurable_sum _ fun l _ ↦ measurable_const.mul
          (continuous_norm.measurable.comp ((hh l).comp measurable_swap))).pow_const 2))))
  calc ∫⁻ ω : Ω, ‖g a ω‖ₑ ^ 2 ∂σ
      ≤ ∫⁻ ω, (∫⁻ t in Icc a b, ENNReal.ofReal (2 / (b - a) *
          (‖g t ω‖ ^ 2 + (b - a) ^ 2 * (∑ l : L, Λ * ‖h l t ω‖) ^ 2))) ∂σ :=
        lintegral_mono_ae (hderiv.mono fun ω hω ↦
          eNorm_sq_le_setLIntegral_sobolevTrace_Icc hab hω.1 hω.2)
    _ = ∫⁻ t in Icc a b, ∫⁻ ω, ENNReal.ofReal (2 / (b - a) *
          (‖g t ω‖ ^ 2 + (b - a) ^ 2 * (∑ l : L, Λ * ‖h l t ω‖) ^ 2)) ∂σ :=
        lintegral_lintegral_swap hswap.aemeasurable
    _ ≤ ∫⁻ t in Icc a b, ∫⁻ ω, ENNReal.ofReal (2 / (b - a) *
          (‖g t ω‖ ^ 2 + (b - a) ^ 2 * (Fintype.card L * ∑ l : L, (Λ * ‖h l t ω‖) ^ 2))) ∂σ := by
        refine setLIntegral_mono' measurableSet_Icc fun t _ ↦ lintegral_mono fun ω ↦ ofReal_mono ?_
        gcongr
        simpa only [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l : L ↦ Λ * ‖h l t ω‖)
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
        have hstep (ω : Ω) :
            ENNReal.ofReal (2 / (b - a) * (‖g t ω‖ ^ 2 +
                (b - a) ^ 2 * (Fintype.card L * ∑ l : L, (Λ * ‖h l t ω‖) ^ 2))) =
              ENNReal.ofReal (2 / (b - a)) * (‖g t ω‖ₑ ^ 2 +
                ENNReal.ofReal ((b - a) ^ 2 * Fintype.card L * Λ ^ 2) *
                  ∑ l : L, ‖h l t ω‖ₑ ^ 2) := by
          have hmul : (b - a) ^ 2 * (Fintype.card L * ∑ l : L, (Λ * ‖h l t ω‖) ^ 2) =
              ((b - a) ^ 2 * Fintype.card L * Λ ^ 2) * ∑ l : L, ‖h l t ω‖ ^ 2 := by
            simp only [mul_pow, ← Finset.mul_sum]; ring
          rw [hmul, ofReal_mul (by positivity), ofReal_add (sq_nonneg _) (by positivity),
            ofReal_mul (by positivity), ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
          simp only [ofReal_pow (norm_nonneg _), ofReal_norm]
        simp_rw [hstep]
        exact lintegral_mul_add_mul_sum
          ((continuous_eNorm.measurable.comp (hg.comp measurable_prodMk_left)).pow_const 2)
          (fun l ↦ (continuous_eNorm.measurable.comp
            ((hh l).comp measurable_prodMk_left)).pow_const 2)

/-! ### Iterated Sobolev trace at the corner of a cube -/

private theorem lmarginal_sobolevTrace_step {L D : Type*} [Fintype L] [DecidableEq D]
    {μ : D → Measure ℝ} {normSq : List L → (D → ℝ) → ℝ≥0∞}
    (hmeas : ∀ i : List L, Measurable (normSq i))
    {x₀ : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (d : D) (s : Finset D) (i : List L) {M : ℝ≥0∞}
    (hstep : ∀ y : s → ℝ, (∀ j : s, y j ∈ Icc (x₀ j) (x₀ j + ε)) →
      normSq i (updateFinset x₀ s y) ≤ ∫⁻ t, ENNReal.ofReal (2 / ε) *
        (normSq i (update (updateFinset x₀ s y) d t) +
          ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
            ∑ l : L, normSq (l :: i) (update (updateFinset x₀ s y) d t)) ∂μ d)
    (hi : (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq i (update x d t) ∂μ d) ∂μ) x₀ ≤ M)
    (hcons : ∀ l : L, (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq (l :: i) (update x d t) ∂μ d) ∂μ) x₀ ≤ M)
    (hμ : ∀ j : D, μ j = volume.restrict (Icc (x₀ j) (x₀ j + ε))) :
    (∫⋯∫⁻_s, normSq i ∂μ) x₀ ≤
      ENNReal.ofReal (2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) * M := by
  have : SFinite (μ d) := hμ d ▸ inferInstance
  have hslice (j : List L) : Measurable fun y : s → ℝ ↦
      ∫⁻ t, normSq j (update (updateFinset x₀ s y) d t) ∂μ d :=
    (((hmeas j).comp measurable_update').lintegral_prod_right').comp measurable_updateFinset
  have hpi : (Measure.pi fun j : s ↦ μ j) = (Measure.pi fun _ : s ↦ (volume : Measure ℝ)).restrict
      (Set.univ.pi fun j : s ↦ Icc (x₀ j) (x₀ j + ε)) := by simp_rw [hμ, ← restrict_pi_pi]
  calc (∫⋯∫⁻_s, normSq i ∂μ) x₀
      ≤ ENNReal.ofReal (2 / ε) *
          ((∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq i (update x d t) ∂μ d) ∂μ) x₀ +
            ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2) *
              ∑ l : L, (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq (l :: i) (update x d t) ∂μ d) ∂μ) x₀) := by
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
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ← ofReal_natCast (Fintype.card L), ← ofReal_mul (by positivity)]
        have h1 : M + ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2 * Fintype.card L) * M =
            (1 + ENNReal.ofReal (ε ^ 2 * Fintype.card L * Λ ^ 2 * Fintype.card L)) * M := by
          rw [add_mul, one_mul]
        rw [h1, ← ofReal_one, ← ofReal_add zero_le_one (by positivity), ← mul_assoc,
          ← ofReal_mul (by positivity)]
        congr 2; ring

private theorem lintegral_eNorm_sq_le_lmarginal_sobolevTrace_cube {Ω E L D : Type*}
    [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [Fintype L] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (hmeas : ∀ i : List L, Measurable ↿(f i))
    {x₀ : D → ℝ} {ε Λ : ℝ} (hε : 0 < ε) (s : Finset D)
    (hderiv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L), i.length < s.card →
      ∀ (d : D) (x : D → ℝ), x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) →
      ContinuousOn (fun r : ℝ ↦ f i (update x d r) ω) (Icc (x₀ d) (x₀ d + ε)) ∧
      ∀ t ∈ Ioo (x₀ d) (x₀ d + ε), ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (update x d r) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    {M : ℝ≥0∞}
    (hM : ∀ i : List L, i.length ≤ s.card →
      (∫⋯∫⁻_s, (fun x ↦ ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ)
        ∂fun d : D ↦ volume.restrict (Icc (x₀ d) (x₀ d + ε))) x₀ ≤ M) :
    ∫⁻ ω : Ω, ‖f [] x₀ ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ s.card) * M := by
  let normSq (i : List L) (x : D → ℝ) : ℝ≥0∞ := ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ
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
        (∫⋯∫⁻_s, (fun x ↦ ∫⁻ t, normSq j (update x d t) ∂μ d) ∂μ) x₀ ≤ M := by
      rw [← lmarginal_insert' _ (hnormSq_meas j) hd]
      exact hM j hj
    refine lmarginal_sobolevTrace_step hnormSq_meas hε d s i (fun y hy ↦ ?_)
      (hM' i (Nat.le_succ_of_le hi))
      (fun l ↦ hM' (l :: i) (by simpa [List.length_cons] using Nat.succ_le_succ hi)) (fun _ ↦ rfl)
    set x : D → ℝ := updateFinset x₀ s y with hx_def
    have hx : x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) :=
      ⟨fun j ↦ by
        simp only [hx_def, updateFinset_def]
        split_ifs with hj
        · exact (hy ⟨j, hj⟩).1
        · exact le_rfl,
       fun j ↦ by
        simp only [hx_def, updateFinset_def]
        split_ifs with hj
        · exact (hy ⟨j, hj⟩).2
        · linarith⟩
    have hupd : update x d (x₀ d) = x :=
      update_eq_self_iff.mpr (by simp only [hx_def, updateFinset_def, hd, ↓reduceDIte])
    have h := lintegral_eNorm_sq_le_setLIntegral_sobolevTrace
      ((hmeas i).comp (((measurable_update x).comp measurable_fst).prodMk measurable_snd))
      (fun l ↦ (hmeas (l :: i)).comp
        (((measurable_update x).comp measurable_fst).prodMk measurable_snd))
      (lt_add_of_pos_right (x₀ d) hε) (hderiv.mono fun ω hω ↦ hω i (Nat.lt_succ_of_le hi) d x hx)
    simpa only [normSq, μ, hupd, add_sub_cancel_left] using h

/-- **Sobolev trace at the corner of a cube.** Let `D` and `L` be finite types, `σ` an `SFinite`
measure on `Ω`, and `E` a real seminormed space with `[OpensMeasurableSpace E]`. For every word
`i : List L`, let `f i x ω` be measurable in `(x, ω)`. Let `x₀ : D → ℝ` and `0 < ε`. Assume that
for `σ`-almost all `ω`, every word `i` of length `< Fintype.card D`, every coordinate `d : D`, and
every `x` in the cube `Icc x₀ (fun j ↦ x₀ j + ε)`, the slice `r ↦ f i (update x d r) ω` is
continuous on `[x₀ d, x₀ d + ε]` and has a derivative on `(x₀ d, x₀ d + ε)` of norm at most
`∑ l, Λ * ‖f (l :: i) (update x d t) ω‖`, and that the `L²` integral of `f i` over the cube and `Ω`
is at most `K` for all words `i` of length at most `Fintype.card D`. Then for the empty word `[]`,
`∫⁻ ω, ‖f [] x₀ ω‖ₑ ^ 2 ∂σ` is at most
`ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K`. -/
theorem lintegral_eNorm_sq_le_sobolevTrace_cube {Ω E L D : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [Fintype L] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → E) (hmeas : ∀ i : List L, Measurable ↿(f i))
    {x₀ : D → ℝ} {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε)
    (hderiv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L), i.length < Fintype.card D →
      ∀ (d : D) (x : D → ℝ), x ∈ Icc x₀ (fun j : D ↦ x₀ j + ε) →
      ContinuousOn (fun r : ℝ ↦ f i (update x d r) ω) (Icc (x₀ d) (x₀ d + ε)) ∧
      ∀ t ∈ Ioo (x₀ d) (x₀ d + ε), ∃ f' : E,
        HasDerivAt (fun r : ℝ ↦ f i (update x d r) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    (hcube : ∀ i : List L, i.length ≤ Fintype.card D →
      ∫⁻ x : D → ℝ in Icc x₀ (fun j : D ↦ x₀ j + ε), ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] x₀ ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K := by
  have hM : ∀ i : List L, i.length ≤ (Finset.univ : Finset D).card →
      (∫⋯∫⁻_(Finset.univ : Finset D), (fun x ↦ ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ)
        ∂fun d : D ↦ volume.restrict (Icc (x₀ d) (x₀ d + ε))) x₀ ≤ K := by
    intro i hi
    rw [← lintegral_eq_lmarginal_univ x₀, ← restrict_pi_pi, pi_univ_Icc, ← volume_pi]
    exact hcube i (by simpa only [Finset.card_univ] using hi)
  simpa only [Finset.card_univ] using
    lintegral_eNorm_sq_le_lmarginal_sobolevTrace_cube f hmeas hε Finset.univ
      (by simpa only [Finset.card_univ] using hderiv) hM

end TauCeti
