/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Pointwise Sobolev trace inequalities on intervals and cubes

This file proves elementary pointwise `L²` Sobolev trace inequalities for functions valued in an
arbitrary real seminormed space `E`, first at any point `t` of a closed interval `[a, b]` and then
iterated over the coordinates of an axis-aligned cube `Icc x₀ (fun d ↦ x₀ d + ε)` with an arbitrary
`SFinite` parameter measure `σ`.

For a real-valued function `g : ℝ → ℝ` continuous on `[a, b]` (`a < b`) with derivative on `(a, b)`
bounded in absolute value by `b_deriv`, applying the intermediate value theorem and the
one-dimensional area formula (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`) to
`s ↦ g s ^ 2 * (s - a) / (b - a)` on `[a, t]` and `s ↦ g s ^ 2 * (s - b) / (b - a)` on `[t, b]`
bounds `‖g t‖ₑ²` at every `t ∈ [a, b]` by the integral over `[a, b]` of
`2 / (b - a) * (‖g s‖² + (b - a)² * b_deriv s²)`. Composing with a unit norming functional from the
Hahn–Banach theorem (`exists_dual_vector`) extends this immediately to any real seminormed space `E`
(`TauCeti.eNorm_sq_le_setLIntegral_sobolevTrace_Icc`).

Integrating against an `SFinite` measure `σ` via Tonelli's theorem yields the parameterized trace
inequality (`TauCeti.lintegral_eNorm_sq_le_setLIntegral_sobolevTrace`), and iterating over a finite
coordinate set `D` via Cauchy–Schwarz and marginal Lebesgue integrals (`lmarginal`) yields the
pointwise cube Sobolev trace inequality (`TauCeti.lintegral_eNorm_sq_le_sobolevTrace_cube`).

## Main results

* `TauCeti.eNorm_sq_le_setLIntegral_sobolevTrace_Icc`: one-dimensional scale-invariant Sobolev
  trace inequality at any point `t ∈ [a, b]` (`a < b`) for functions into any real seminormed
  space `E`.
* `TauCeti.lintegral_eNorm_sq_le_setLIntegral_sobolevTrace`: parameterized 1D Sobolev trace
  inequality integrated over an `SFinite` measure space `(Ω, σ)`.
* `TauCeti.lintegral_eNorm_sq_le_sobolevTrace_cube`: iterated Sobolev trace inequality at any
  point `x` of a cube `Icc x₀ (fun d ↦ x₀ d + ε)` (`0 < ε`) for a word-indexed family of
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

/-- Chain rule for a continuous linear map composed with a `HasDerivAt` function into a seminormed
space (where Mathlib's `HasFDerivAt.comp_hasDerivAt` requires `[NormedAddCommGroup E]`). -/
private theorem hasDerivAt_comp_clm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E} {c : E} {t : ℝ}
    (φ : E →L[ℝ] F) (hg : HasDerivAt g c t) :
    HasDerivAt (fun s ↦ φ (g s)) (φ c) t := by
  have h : HasFDerivAt (φ ∘ g) (φ ∘L ContinuousLinearMap.toSpanSingleton ℝ c) t :=
    .of_isLittleOTVS <| by
      simpa [Function.comp_def] using φ.isBigOTVS_comp.trans_isLittleOTVS hg.isLittleOTVS
  simpa [Function.comp_def] using h.hasDerivAt

private theorem ofReal_div_mul_eNorm_sq_le_setLIntegral_Icc_real {g b_deriv : ℝ → ℝ}
    {u v L : ℝ} (huv : u ≤ v) (hL : 0 < L) (hvL : v - u ≤ L)
    (hcont : ContinuousOn g (Icc u v))
    (hderiv : ∀ s ∈ Ioo u v, ∃ c : ℝ, HasDerivAt g c s ∧ |c| ≤ b_deriv s) :
    ENNReal.ofReal ((v - u) / L) * ‖g u‖ₑ ^ 2 ≤ ∫⁻ s : ℝ in Icc u v,
      ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  choose! g' hg' norm_g'_le using hderiv
  let φ (s : ℝ) : ℝ := g s ^ 2 * (s - v) / L
  let φ' (s : ℝ) : ℝ := (2 * g s * g' s * (s - v) + g s ^ 2) / L
  have hφ_cont : ContinuousOn φ (Icc u v) :=
    ((hcont.pow 2).mul (continuousOn_id.sub continuousOn_const)).div_const L
  have hφ_deriv (s : ℝ) (hs : s ∈ Ioo u v) : HasDerivAt φ (φ' s) s :=
    ((((hg' s hs).pow 2).mul ((hasDerivAt_id s).sub_const v)).div_const L).congr_deriv
      (by simp [φ'])
  have hφ'_le (s : ℝ) (hs : s ∈ Ioo u v) :
      |φ' s| ≤ 2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2) := by
    have hsv : |s - v| ≤ L := by rw [abs_of_nonpos (sub_nonpos.mpr hs.2.le)]; linarith [hs.1]
    have hnum : |2 * g s * g' s * (s - v) + g s ^ 2| ≤ (|g s| + L * |g' s|) ^ 2 := by
      calc |2 * g s * g' s * (s - v) + g s ^ 2|
          ≤ 2 * |g s| * |g' s| * |s - v| + g s ^ 2 := (abs_add_le _ _).trans (by simp [abs_mul])
        _ ≤ 2 * |g s| * |g' s| * L + g s ^ 2 := by gcongr
        _ ≤ (|g s| + L * |g' s|) ^ 2 := by nlinarith [sq_abs (g s), sq_nonneg (L * |g' s|)]
    calc |φ' s| = |2 * g s * g' s * (s - v) + g s ^ 2| / L := by simp [φ', abs_div, abs_of_pos hL]
      _ ≤ 2 * (g s ^ 2 + (L * |g' s|) ^ 2) / L := by
          gcongr; exact hnum.trans (by nlinarith [sq_abs (g s), sq_nonneg (|g s| - L * |g' s|)])
      _ ≤ 2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2) := by
          rw [mul_pow, mul_div_right_comm]; gcongr; exact norm_g'_le s hs
  have hvol : ENNReal.ofReal ((v - u) / L) * ‖g u‖ₑ ^ 2 = volume (Icc (φ u) (φ v)) := by
    have hsub : φ v - φ u = (v - u) / L * g u ^ 2 := by simp only [φ]; ring
    rw [Real.volume_Icc, hsub, ofReal_mul (by positivity), ← sq_abs (g u), ← Real.norm_eq_abs,
      ← ofReal_norm, ← ofReal_pow (norm_nonneg _)]
  have hsub : Icc (φ u) (φ v) ⊆ φ '' Ioo u v ∪ {φ u, φ v} := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hlt.le hφ_cont hy
    rcases eq_or_lt_of_le hs.1 with rfl | hsu; · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le hs.2 with rfl | hsv; · exact Or.inr (Or.inr rfl)
    exact Or.inl ⟨s, ⟨hsu, hsv⟩, rfl⟩
  calc ENNReal.ofReal ((v - u) / L) * ‖g u‖ₑ ^ 2 = volume (Icc (φ u) (φ v)) := hvol
    _ ≤ volume (φ '' Ioo u v ∪ {φ u, φ v}) := measure_mono hsub
    _ ≤ volume (φ '' Ioo u v) + volume ({φ u, φ v} : Set ℝ) := measure_union_le _ _
    _ = volume (φ '' Ioo u v) := by
        rw [Set.Finite.measure_zero (Set.toFinite ({φ u, φ v} : Set ℝ)), add_zero]
    _ ≤ ∫⁻ s in Ioo u v, ENNReal.ofReal |φ' s| := by
        simpa using addHaar_image_le_lintegral_abs_det_fderiv volume measurableSet_Ioo
          fun s hs ↦ (hφ_deriv s hs).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ s in Ioo u v, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) :=
        setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ofReal_mono (hφ'_le s hs)
    _ = ∫⁻ s in Icc u v, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) :=
        setLIntegral_congr Ioo_ae_eq_Icc

private theorem eNorm_sq_le_setLIntegral_sobolevTrace_Icc_real {g b_deriv : ℝ → ℝ} {a b t : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, ∃ c : ℝ, HasDerivAt g c s ∧ |c| ≤ b_deriv s) (ht : t ∈ Icc a b) :
    ‖g t‖ₑ ^ 2 ≤ ∫⁻ s : ℝ in Icc a b,
      ENNReal.ofReal (2 / (b - a) * (g s ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) := by
  set L : ℝ := b - a with hL_def
  have hL : 0 < L := sub_pos.mpr hab
  have hright : ENNReal.ofReal ((b - t) / L) * ‖g t‖ₑ ^ 2 ≤
      ∫⁻ s : ℝ in Icc t b, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) :=
    ofReal_div_mul_eNorm_sq_le_setLIntegral_Icc_real ht.2 hL (by linarith [ht.1])
      (hcont.mono (Icc_subset_Icc ht.1 le_rfl))
      (fun s hs ↦ hderiv s ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩)
  have hleft : ENNReal.ofReal ((t - a) / L) * ‖g t‖ₑ ^ 2 ≤
      ∫⁻ s : ℝ in Icc a t, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) := by
    have hneg := ofReal_div_mul_eNorm_sq_le_setLIntegral_Icc_real (g := fun s ↦ g (-s))
      (b_deriv := fun s ↦ b_deriv (-s)) (u := -t) (v := -a) (L := L)
      (neg_le_neg ht.1) hL (by linarith [ht.2])
      (hcont.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩)
      (fun s hs ↦ by
        obtain ⟨c, hc, hcb⟩ := hderiv (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
        exact ⟨-c, by simpa [Function.comp_def] using hc.comp s (hasDerivAt_neg' s),
          by simpa using hcb⟩)
    have hpre : Neg.neg ⁻¹' Icc a t = Icc (-t) (-a) := by ext s; simp
    have hmeas_eq : ∫⁻ s : ℝ in Icc (-t) (-a),
        ENNReal.ofReal (2 / L * (g (-s) ^ 2 + L ^ 2 * b_deriv (-s) ^ 2)) =
        ∫⁻ s : ℝ in Icc a t, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) := by
      simpa [hpre] using
        (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun s ↦ ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2))) (Icc a t)
    simpa [sub_neg_eq_add, neg_add_eq_sub, hmeas_eq] using hneg
  have hsum_coeff : ENNReal.ofReal ((t - a) / L) + ENNReal.ofReal ((b - t) / L) = 1 := by
    have hsum_len : t - a + (b - t) = L := by rw [hL_def]; ring
    rw [← ofReal_add (div_nonneg (sub_nonneg.mpr ht.1) hL.le)
      (div_nonneg (sub_nonneg.mpr ht.2) hL.le), ← add_div, hsum_len, div_self hL.ne', ofReal_one]
  calc ‖g t‖ₑ ^ 2 = (ENNReal.ofReal ((t - a) / L) + ENNReal.ofReal ((b - t) / L)) * ‖g t‖ₑ ^ 2 := by
        rw [hsum_coeff, one_mul]
    _ = ENNReal.ofReal ((t - a) / L) * ‖g t‖ₑ ^ 2 + ENNReal.ofReal ((b - t) / L) * ‖g t‖ₑ ^ 2 :=
        add_mul _ _ _
    _ ≤ (∫⁻ s in Icc a t, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2))) +
        (∫⁻ s in Icc t b, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2))) :=
        add_le_add hleft hright
    _ = ∫⁻ s in Icc a b, ENNReal.ofReal (2 / L * (g s ^ 2 + L ^ 2 * b_deriv s ^ 2)) := by
        have hdisj : Disjoint (Ico a t) (Icc t b) :=
          Set.disjoint_left.2 fun _ h₁ h₂ ↦ not_lt.2 h₂.1 h₁.2
        rw [← setLIntegral_congr Ico_ae_eq_Icc, ← lintegral_union measurableSet_Icc hdisj,
          Ico_union_Icc_eq_Icc ht.1 ht.2]

/-- **One-dimensional Sobolev trace inequality.** Let `g : ℝ → E` take values in a real seminormed
space `E`, let `a < b`, assume `g` is continuous on `[a, b]`, and suppose that at every
`s ∈ (a, b)`, `g` has a derivative of norm at most `b_deriv s`. Then at every `t ∈ [a, b]`,
`‖g t‖ₑ ^ 2` is at most
`∫⁻ s in Icc a b, ENNReal.ofReal (2 / (b - a) * (‖g s‖ ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2))`. -/
theorem eNorm_sq_le_setLIntegral_sobolevTrace_Icc {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {b_deriv : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, ∃ c : E, HasDerivAt g c s ∧ ‖c‖ ≤ b_deriv s) (ht : t ∈ Icc a b) :
    ‖g t‖ₑ ^ 2 ≤ ∫⁻ s : ℝ in Icc a b,
      ENNReal.ofReal (2 / (b - a) * (‖g s‖ ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) := by
  by_cases hgt : ‖g t‖ = 0
  · simp [← ofReal_norm, hgt]
  obtain ⟨φ, hφ_norm, hφ_apply⟩ := exists_dual_vector ℝ (g t) hgt
  have hreal : ∀ s ∈ Ioo a b,
      ∃ c : ℝ, HasDerivAt (fun r ↦ φ (g r)) c s ∧ |c| ≤ b_deriv s := by
    intro s hs
    obtain ⟨c, hc, hcb⟩ := hderiv s hs
    refine ⟨φ c, hasDerivAt_comp_clm φ hc, ?_⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm c)).trans (by simpa [hφ_norm] using hcb)
  have : 0 < b - a := sub_pos.mpr hab
  calc ‖g t‖ₑ ^ 2 = ‖φ (g t)‖ₑ ^ 2 := by simp [hφ_apply]
    _ ≤ ∫⁻ s : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (φ (g s) ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) :=
        eNorm_sq_le_setLIntegral_sobolevTrace_Icc_real hab
          (φ.continuous.comp_continuousOn hcont) hreal ht
    _ ≤ ∫⁻ s : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (‖g s‖ ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Icc fun s _ ↦ ofReal_mono ?_
        rw [← sq_abs (φ (g s))]; gcongr; simpa [hφ_norm] using φ.le_opNorm (g s)

/-! ### Parameterized 1D Sobolev trace -/

/-- **Parameterized 1D Sobolev trace inequality.** Let `(Ω, σ)` be an `SFinite` measure space, `E`
a real seminormed space with `[OpensMeasurableSpace E]`, `a < b`, and `t ∈ [a, b]`. Assume that
`↿g` and `↿B` are measurable, and that for `σ`-almost all `ω`, `s ↦ g s ω` is continuous on
`[a, b]` and has a derivative at every `s ∈ (a, b)` of norm at most `B s ω`. Then
`∫⁻ ω, ‖g t ω‖ₑ ^ 2 ∂σ` is at most
`∫⁻ s in Icc a b, ENNReal.ofReal (2 / (b - a)) * (∫⁻ ω, ‖g s ω‖ₑ ^ 2 ∂σ +`
`ENNReal.ofReal ((b - a) ^ 2) * ∫⁻ ω, ENNReal.ofReal (B s ω ^ 2) ∂σ)`. -/
theorem lintegral_eNorm_sq_le_setLIntegral_sobolevTrace {Ω E : Type*} [MeasurableSpace Ω]
    {σ : Measure Ω} [SFinite σ] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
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
          eNorm_sq_le_setLIntegral_sobolevTrace_Icc hab hω.1 hω.2 ht)
    _ = ∫⁻ s in Icc a b, ∫⁻ ω,
          ENNReal.ofReal (2 / (b - a) * (‖g s ω‖ ^ 2 + (b - a) ^ 2 * B s ω ^ 2)) ∂σ :=
        lintegral_lintegral_swap hswap.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        have hpt (ω : Ω) :
            ENNReal.ofReal (2 / (b - a) * (‖g s ω‖ ^ 2 + (b - a) ^ 2 * B s ω ^ 2)) =
              ENNReal.ofReal (2 / (b - a)) *
                (‖g s ω‖ₑ ^ 2 + ENNReal.ofReal ((b - a) ^ 2) * ENNReal.ofReal (B s ω ^ 2)) := by
          have h2L : (0 : ℝ) ≤ 2 / (b - a) := by positivity
          simp [ofReal_mul h2L,
            ofReal_add (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
            ofReal_mul (sq_nonneg (b - a)), ofReal_pow (norm_nonneg _), ofReal_norm]
        simp_rw [hpt]
        have hg_s : Measurable fun ω : Ω ↦ ‖g s ω‖ₑ ^ 2 := by
          have : Measurable fun ω : Ω ↦ g s ω := hg.comp measurable_prodMk_left
          fun_prop
        rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_left hg_s,
          lintegral_const_mul' _ _ ofReal_ne_top]

/-! ### Iterated Sobolev trace on a cube -/

private theorem lintegral_mul_add_mul_sum {α L : Type*} [MeasurableSpace α] [Fintype L]
    {μ : Measure α} {c₁ c₂ : ℝ} {f : α → ℝ≥0∞} {g : L → α → ℝ≥0∞}
    (hf : Measurable f) (hg : ∀ l : L, Measurable (g l)) :
    ∫⁻ x, ENNReal.ofReal c₁ * (f x + ENNReal.ofReal c₂ * ∑ l : L, g l x) ∂μ =
      ENNReal.ofReal c₁ * ((∫⁻ x, f x ∂μ) + ENNReal.ofReal c₂ * ∑ l : L, ∫⁻ x, g l x ∂μ) := by
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_add_left hf,
    lintegral_const_mul' _ _ ofReal_ne_top, lintegral_finsetSum _ fun l _ ↦ hg l]

private theorem updateFinset_mem_Icc {D : Type*} [DecidableEq D] {lo hi x : D → ℝ}
    {s : Finset D} {y : s → ℝ} (hx : x ∈ Icc lo hi) (hy : ∀ j : s, y j ∈ Icc (lo j) (hi j)) :
    updateFinset x s y ∈ Icc lo hi := by
  have hcoord (j : D) : updateFinset x s y j ∈ Icc (lo j) (hi j) := by
    simp only [updateFinset_def]
    split_ifs with hj
    · exact hy ⟨j, hj⟩
    · exact ⟨hx.1 j, hx.2 j⟩
  exact ⟨fun j ↦ (hcoord j).1, fun j ↦ (hcoord j).2⟩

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

private theorem lmarginal_sobolevTrace_step {L D : Type*} [Fintype L] [DecidableEq D]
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
          have h2ε : (0 : ℝ) ≤ 2 / ε := by positivity
          have hinner : (0 : ℝ) ≤ ε ^ 2 * Fintype.card L * Λ ^ 2 := by positivity
          have hprod : (0 : ℝ) ≤ ε ^ 2 * Fintype.card L * Λ ^ 2 * Fintype.card L := by positivity
          rw [hreal]
          simp [ofReal_mul h2ε, ofReal_add zero_le_one hprod, ofReal_mul hinner]
        rw [hcoeff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

private theorem lintegral_eNorm_sq_le_lmarginal_sobolevTrace_cube {Ω E L D : Type*}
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
    refine lmarginal_sobolevTrace_step hnormSq_meas hε d s i (fun y hy ↦ ?_)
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
    have h := lintegral_eNorm_sq_le_setLIntegral_sobolevTrace (hslice_meas i) hB_meas
      (lt_add_of_pos_right (x₀ d) hε) ⟨hx.1 d, hx.2 d⟩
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

/-- **Pointwise Sobolev trace on a cube.** Let `D` and `L` be finite types, `σ` an `SFinite`
measure on `Ω`, and `E` a real seminormed space with `[OpensMeasurableSpace E]`. For every word
`i : List L`, let `f i z ω` be measurable in `(z, ω)`. Let `x₀ : D → ℝ`, `0 < ε`, and
`x ∈ Icc x₀ (fun j ↦ x₀ j + ε)`. Assume that for `σ`-almost all `ω`, every word `i` of length
`< Fintype.card D`, every coordinate `d : D`, and every `z` in the cube
`Icc x₀ (fun j ↦ x₀ j + ε)`, the slice `r ↦ f i (update z d r) ω` is continuous on
`[x₀ d, x₀ d + ε]` and has a derivative on `(x₀ d, x₀ d + ε)` of norm at most
`∑ l, Λ * ‖f (l :: i) (update z d t) ω‖`, and that the `L²` integral of `f i` over the cube and `Ω`
is at most `K` for all words `i` of length at most `Fintype.card D`. Then for the empty word `[]`,
`∫⁻ ω, ‖f [] x ω‖ₑ ^ 2 ∂σ` is at most
`ENNReal.ofReal ((2 / ε * (1 + (ε * Fintype.card L * Λ) ^ 2)) ^ Fintype.card D) * K`. -/
theorem lintegral_eNorm_sq_le_sobolevTrace_cube {Ω E L D : Type*} [MeasurableSpace Ω]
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
    lintegral_eNorm_sq_le_lmarginal_sobolevTrace_cube f hmeas hε hx Finset.univ
      (by simpa only [Finset.card_univ] using hderiv) hM

end TauCeti
