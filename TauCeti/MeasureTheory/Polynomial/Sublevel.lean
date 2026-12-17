/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Separated
public import TauCeti.MeasureTheory.Measure.Lebesgue.IntervalEstimates
import Mathlib.Tactic.FieldSimp

/-!
# Small values of polynomial paths

A subset of a real interval with sufficiently large measure contains
enough separated points for interpolation. This applies to outer measure
and does not require measurability of the subset. A path that reaches a fixed size has a
small sublevel set at a sufficiently low threshold. It also reaches a uniform
positive threshold on each half of the interval.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Polynomial

variable {ε r ρ : ℝ}

/-- There is a `δ ∈ (0, r)` that depends only on `d`, `ε` and `r`.
Each subset `s` of `[a, b]` with volume greater than `ε (b - a)` contains a nonempty
finite sample `S` with the following property. If a polynomial path `Q` of degree
at most `d` satisfies `‖Q t‖ ≤ δ` on `S`, then `‖Q t‖ < r` on `[a, b]`. -/
theorem exists_interpolation_scale (d : ℕ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ {a b : ℝ}, ∀ s ⊆ Icc a b,
      ENNReal.ofReal (ε * (b - a)) < volume s →
      ∃ S : Finset ℝ, S.Nonempty ∧ (∀ t ∈ S, t ∈ s) ∧
        ∀ {ι : Type*} [Fintype ι], ∀ Q : ℝ → ι → ℝ, IsPolynomialPath d Q →
          (∀ t ∈ S, ‖Q t‖ ≤ δ) →
          ∀ t ∈ Icc a b, ‖Q t‖ < r := by
  let η := ε / (2 * ((d : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  have hη' : (d : ℝ) * (2 * η) ≤ ε := by
    calc
      _ ≤ (d + 1 : ℝ) * (2 * η) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by unfold η; field_simp
  let C := (d + 1 : ℝ) * η⁻¹ ^ d
  have hC : 0 < C := by unfold C; positivity
  let δ := min (r / 2) (r / 2 / C)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, ⟨hδ, (min_le_left _ _).trans_lt (half_lt_self hr)⟩, ?_⟩
  intro a b s hs hv
  have hlen : 0 < b - a := by
    apply ENNReal.ofReal_pos.mp
    rw [← Real.volume_Icc]
    exact bot_le.trans_lt (hv.trans_le (measure_mono hs))
  have hsep : ENNReal.ofReal (d * (2 * (η * (b - a)))) < volume s := by
    apply lt_of_le_of_lt (ENNReal.ofReal_mono _) hv
    rw [← mul_assoc 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hη' hlen.le
  obtain ⟨S, hcard, hS, h⟩ := exists_separated_finset hsep
  refine ⟨S, Finset.card_pos.mp (by rw [hcard]; omega), hS, ?_⟩
  intro ι _ Q hQ hsmall t ht
  apply (hQ.norm_le_of_separated hη (fun x hx ↦ hs (hS x hx)) h hcard
    hsmall ht).trans_lt
  calc
    _ = δ * C := by unfold C; ring
    _ ≤ r / 2 := (le_div_iff₀ hC).mp (min_le_right ..)
    _ < r := half_lt_self hr

/-- A real polynomial path which attains norm `r` or greater on an interval
can be small on at most a prescribed fraction of that interval. -/
theorem exists_polynomial_sublevel_bound (d : ℕ) (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ {ι : Type*} [Fintype ι] {a b : ℝ},
      ∀ Q : ℝ → ι → ℝ, IsPolynomialPath d Q → (∃ t ∈ Icc a b, r ≤ ‖Q t‖) →
        volume {t ∈ Icc a b | ‖Q t‖ < δ} ≤ ENNReal.ofReal (ε * (b - a)) := by
  obtain ⟨δ, hδ, h⟩ := exists_interpolation_scale d hε hr
  refine ⟨δ, hδ, ?_⟩
  rintro ι _ a b Q hQ ⟨t, ht, ht'⟩
  by_contra! hv
  obtain ⟨S, _, hs, hS⟩ := h {x ∈ Icc a b | ‖Q x‖ < δ} (fun _ hx ↦ hx.1) hv
  exact ht'.not_gt (hS Q hQ (fun x hx ↦ (hs x hx).2.le) t ht)

/-- If a polynomial path of degree at most `d` reaches norm `ρ` or greater, its norm reaches
a positive threshold depending only on `d` and `ρ` on every
subinterval of at least half the length. -/
theorem exists_half_interval_scale (d : ℕ) (hρ : 0 < ρ) :
    ∃ r ∈ Ioo 0 ρ, ∀ {ι : Type*} [Fintype ι] {a b c e : ℝ},
      a < b → Icc c e ⊆ Icc a b → (b - a) / 2 ≤ e - c →
      ∀ f : ℝ → ι → ℝ, IsPolynomialPath d f → (∃ t ∈ Icc a b, ρ ≤ ‖f t‖) →
        ∃ t ∈ Icc c e, r ≤ ‖f t‖ := by
  obtain ⟨r, hr, h⟩ :=
    exists_polynomial_sublevel_bound d (ε := 1 / 4) (by norm_num) hρ
  refine ⟨r, hr, ?_⟩
  intro ι _ a b c e hab hsub hlen f hf hbig
  by_contra! hsmall
  have hsmall' : Icc c e ⊆ {t ∈ Icc a b | ‖f t‖ < r} :=
    fun t ht ↦ ⟨hsub ht, hsmall t ht⟩
  have hv := (measure_mono hsmall').trans (h f hf hbig)
  rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hv
  linarith

end TauCeti.Polynomial
