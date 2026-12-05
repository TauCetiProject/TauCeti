/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Basic
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.SpecialFunctions.Bessel.Zonal.Sphere

/-!
# Growth of the zonal Bessel functions

Since `Ω_n(λ, |a|)` is the mean of the plane wave `e^{iλ⟨a, ξ⟩}` over the unit sphere
(`TauCeti.besselZonal_finrank_eq_integral_uniformSphereMeasure`), and
`|e^{iλ⟨a, ξ⟩}| ≤ e^{|Im λ| |a|}`, the zonal Bessel function satisfies
`|Ω_n(λ, r)| ≤ e^{|Im λ| |r|}`; for real `λ` it is bounded by `1`. Conversely, for `n ≥ 1` it is
bounded on `[0, ∞)` only for real `λ`: if `λ` is not real and `Ω_n(λ, ·)` is bounded on `[0, ∞)`,
the entire function `s ↦ Ω_n(s, 1)`, of exponential type, is bounded on the real axis and on the
line through `λ`, hence, by the Phragmén–Lindelöf principle in the four sectors between these
lines, bounded on the whole plane; by Liouville's theorem it is then constant, against
`Ω′′(0) = -λ²/n ≠ 0`.

## Main results

* `TauCeti.norm_besselZonal_le_exp`: `|Ω_n(λ, r)| ≤ e^{|Im λ| |r|}`.
* `TauCeti.norm_besselZonal_le_one`: `|Ω_n(λ, r)| ≤ 1` for real `λ`.
* `TauCeti.bounded_besselZonal_iff`: for `n ≥ 1`, `Ω_n(λ, ·)` is bounded on `[0, ∞)` exactly
  for real `λ`.

## References

* J. Dieudonné, *Special Functions and Linear Representations of Lie Groups*, CBMS 42, AMS, 1980,
  §16, (191)–(192), p. 56.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  §9.3.2 (8)–(10), p. 48.

The bound by `1` and the boundedness criterion follow `norm_besselZonal_le_one` and
`bounded_besselZonal_iff` of B. Braams, `lean-SFVK`, file `SFVK/MotionGroups/Spherical.lean`
(<https://github.com/bjbraams/lean-SFVK>); the unboundedness argument here is new.
-/

public section

open Complex MeasureTheory
open scoped InnerProductSpace

namespace TauCeti

/-- `|Ω_n(λ, r)| ≤ e^{|Im λ| |r|}`, for every `n`, `λ` and `r`. -/
theorem norm_besselZonal_le_exp (n : ℕ) (lam : ℂ) (r : ℝ) :
    ‖besselZonal n lam r‖ ≤ Real.exp (|lam.im| * |r|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (Real.exp_pos _).le
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  set a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ r
  have ha : ‖a‖ = |r| := by rw [PiLp.norm_single, Real.norm_eq_abs]
  have h := besselZonal_finrank_eq_integral_uniformSphereMeasure lam a
  rw [finrank_euclideanSpace_fin, ha, besselZonal_abs] at h
  rw [h]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (|lam.im| * |r|))
    (Filter.Eventually.of_forall fun ξ => ?_)).trans_eq (by simp)
  have hξ : |⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ| ≤ |r| := by
    simpa [ha] using abs_real_inner_le_norm a (ξ : EuclideanSpace ℝ (Fin n))
  rw [Complex.norm_exp, Real.exp_le_exp]
  simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, ofReal_re, ofReal_im, mul_zero,
    sub_zero, neg_mul]
  calc -(lam.im * ⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ)
      ≤ |lam.im| * |⟪a, (ξ : EuclideanSpace ℝ (Fin n))⟫_ℝ| := by
        rw [← abs_mul]
        exact neg_le_abs _
    _ ≤ |lam.im| * |r| := mul_le_mul_of_nonneg_left hξ (abs_nonneg _)

/-- **The bound is `1`**: `|Ω_n(λ, r)| ≤ 1` for real `λ`. For `n = 0` the function is `0`. -/
theorem norm_besselZonal_le_one (n : ℕ) {lam : ℂ} (hlam : lam.im = 0) (r : ℝ) :
    ‖besselZonal n lam r‖ ≤ 1 := by
  simpa [hlam] using norm_besselZonal_le_exp n lam r

/-- For `n ≥ 1` and `Im λ > 0`, `Ω_n(λ, ·)` is unbounded on `[0, ∞)`. -/
private theorem not_bounded_besselZonal_of_im_pos {n : ℕ} (hn : 1 ≤ n) {lam : ℂ}
    (him : 0 < lam.im) {C : ℝ} (hC : ∀ r : ℝ, 0 ≤ r → ‖besselZonal n lam r‖ ≤ C) : False := by
  set Λ : ℂ → ℂ := fun s => besselZonal n s 1
  have hΛ : Differentiable ℂ Λ := fun s => (analyticAt_besselZonal n 1 s).differentiableAt
  have hscale (s : ℂ) (r : ℝ) : besselZonal n s r = Λ (s * r) := by
    simpa using besselZonal_mul_right n s r 1
  have hgrowth (w : ℂ) : ‖Λ w‖ ≤ 1 * Real.exp (1 * ‖w‖) := by
    simpa using (norm_besselZonal_le_exp n w 1).trans (Real.exp_le_exp.2 (by
      simpa using abs_im_le_norm w))
  set D := max C 1
  have hreal (x : ℝ) : ‖Λ x‖ ≤ D := (norm_besselZonal_le_one n (ofReal_im x) 1).trans
    (le_max_right _ _)
  set θ := arg lam
  -- the ray through `λ`: `ρ e^{iθ} = λ (ρ / |λ|)`
  have hθray (ρ : ℝ) (hρ : 0 ≤ ρ) : ‖Λ (ρ * cexp (θ * I))‖ ≤ D := by
    have hl : ‖lam‖ ≠ 0 := norm_ne_zero_iff.2 fun h => him.ne' (by simp [h])
    have hl' : (‖lam‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
    have he : (ρ : ℂ) * cexp (θ * I) = lam * ((ρ / ‖lam‖ : ℝ) : ℂ) := calc
      (ρ : ℂ) * cexp (θ * I) = ‖lam‖ * cexp (θ * I) * (ρ / ‖lam‖) := by field_simp
      _ = lam * ((ρ / ‖lam‖ : ℝ) : ℂ) := by rw [norm_mul_exp_arg_mul_I, ofReal_div]
    rw [he, ← hscale]
    exact (hC _ (div_nonneg hρ (norm_nonneg _))).trans (le_max_left _ _)
  have hall := PhragmenLindelof.norm_le_of_even_of_forall_norm_le hΛ hgrowth
    (fun w => besselZonal_neg_left n w 1)
    (lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => him.ne' (arg_eq_zero_iff.1 h.symm).2)
    (arg_lt_pi_iff.2 (Or.inr him.ne')) hreal hθray
  have hconst (s : ℂ) : Λ s = 1 := by
    rw [hΛ.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2
      ⟨D, Set.forall_mem_range.2 hall⟩) s 0]
    exact besselZonal_zero_left hn 1
  have hone : besselZonal n lam = fun _ => 1 := funext fun r => by rw [hscale, hconst]
  have h2 := deriv_deriv_besselZonal_zero n lam
  rw [hone] at h2
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h3 : -lam ^ 2 / n = 0 := by rw [← h2]; simp
  rw [div_eq_zero_iff, neg_eq_zero, or_iff_left hn0] at h3
  exact him.ne' (by simp [(pow_eq_zero_iff two_ne_zero).1 h3])

/-- **Bounded zonal functions**: for `n ≥ 1`, `Ω_n(λ, ·)` is bounded on `[0, ∞)` exactly for real
`λ`, and then by `1`. -/
theorem bounded_besselZonal_iff {n : ℕ} (hn : 1 ≤ n) (lam : ℂ) :
    (∃ C, ∀ r : ℝ, 0 ≤ r → ‖besselZonal n lam r‖ ≤ C) ↔ lam.im = 0 := by
  refine ⟨fun ⟨C, hC⟩ => ?_, fun h => ⟨1, fun r _ => norm_besselZonal_le_one n h r⟩⟩
  by_contra him
  rcases lt_or_gt_of_ne him with h | h
  · exact not_bounded_besselZonal_of_im_pos hn (lam := -lam) (by simpa using h)
      (by simpa using hC)
  · exact not_bounded_besselZonal_of_im_pos hn h hC

end TauCeti
