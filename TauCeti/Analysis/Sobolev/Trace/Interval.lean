/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.Deriv.ContinuousLinearMap

/-!
# Pointwise `L²` Sobolev inequalities on closed intervals

This file proves the elementary one-dimensional scale-invariant pointwise `L²` inequality for
functions valued in an arbitrary real seminormed space `E` at any point `t` of a closed interval
`[a, b]` (`a < b`).

For a real-valued function `g : ℝ → ℝ` continuous on `[a, b]` with derivative on `(a, b)` bounded in
absolute value by `b_deriv`, applying the intermediate value theorem and the one-dimensional area
formula (`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`) to
`s ↦ g s ^ 2 * (s - b) / (b - a)` on `[t, b]` and symmetrically on `[a, t]` bounds `‖g t‖ₑ²` at
every `t ∈ [a, b]` by the integral over `[a, b]` of
`2 / (b - a) * (‖g s‖² + (b - a)² * b_deriv s²)`. Composing with a unit norming functional from the
Hahn–Banach theorem (`exists_dual_vector`) extends this to any real seminormed space `E`
(`TauCeti.eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq`).

## Main results

* `TauCeti.eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq`: one-dimensional scale-invariant
  pointwise `L²` bound at any point `t ∈ [a, b]` (`a < b`) for functions into any real seminormed
  space `E`.

## Provenance

Adapted from `New.sobolev_trace` in `src/Lib/General/Analysis/PackingAndSobolev.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
an endpoint in an inner product space to any interior point `t ∈ [a, b]` in any real seminormed
space `E`.
-/

public section

open MeasureTheory Function Set ENNReal Measure

namespace TauCeti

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
    rw [Real.volume_Icc, hsub]
    simp [ofReal_mul (by positivity : (0 : ℝ) ≤ (v - u) / L), ← ofReal_pow (abs_nonneg _),
      ← ofReal_norm]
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

private theorem eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq_real {g b_deriv : ℝ → ℝ}
    {a b t : ℝ} (hab : a < b) (hcont : ContinuousOn g (Icc a b))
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

/-- **One-dimensional pointwise `L²` Sobolev inequality on `[a, b]`.** Let `g : ℝ → E` take values
in a real seminormed space `E`, let `a < b`, assume `g` is continuous on `[a, b]`, and suppose that
at every `s ∈ (a, b)`, `g` has a derivative of norm at most `b_deriv s`. Then at every
`t ∈ [a, b]`, `‖g t‖ₑ ^ 2` is at most
`∫⁻ s in Icc a b, ENNReal.ofReal (2 / (b - a) * (‖g s‖ ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2))`. -/
theorem eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq {E : Type*} [SeminormedAddCommGroup E]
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
    refine ⟨φ c, φ.comp_hasDerivAt hc, ?_⟩
    exact ((Real.norm_eq_abs _).symm.trans_le (φ.le_opNorm c)).trans (by simpa [hφ_norm] using hcb)
  have : 0 < b - a := sub_pos.mpr hab
  calc ‖g t‖ₑ ^ 2 = ‖φ (g t)‖ₑ ^ 2 := by simp [hφ_apply]
    _ ≤ ∫⁻ s : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (φ (g s) ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) :=
        eNorm_sq_le_setLIntegral_Icc_norm_sq_add_mul_sq_real hab
          (φ.continuous.comp_continuousOn hcont) hreal ht
    _ ≤ ∫⁻ s : ℝ in Icc a b,
          ENNReal.ofReal (2 / (b - a) * (‖g s‖ ^ 2 + (b - a) ^ 2 * b_deriv s ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Icc fun s _ ↦ ofReal_mono ?_
        rw [← sq_abs (φ (g s))]; gcongr; simpa [hφ_norm] using φ.le_opNorm (g s)

end TauCeti
