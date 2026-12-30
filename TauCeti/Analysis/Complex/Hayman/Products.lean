/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hayman.Admissible

import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Products of Hayman-admissible functions

If `G` and `H` are Hayman-admissible on the disc of radius `ρ ∈ (0, ∞]`, so is `G H`
(`TauCeti.IsHaymanAdmissible.mul`). Hayman's quantities `a` and `b` of the product are the sums of
those of the factors, and the smaller of the two angles serves as the angle `θ₀(r)` of the product.

## Main results

* `TauCeti.IsHaymanAdmissible.mul`: products of Hayman-admissible functions are admissible.

## References

* W. K. Hayman, *A generalisation of Stirling's formula*, J. Reine Angew. Math. 196 (1956), 67–95.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Chapter VIII: Theorem VIII.5 (i), p. 568.
-/

public section

open Complex Filter
open scoped ENNReal Real

namespace TauCeti

/-! ### Estimates at one point

Here `u` and `v` stand for the values of the two factors at a point `r e^{iθ}`, and `B`, `B'` for
their quantities `b(r)`. -/

section Point

variable {u v p q : ℂ} {x y B B' θ δ : ℝ}

/-- If `u` and `v` are `p` and `q` up to relative errors `δ ≤ 1`, then `u v` is `p q` up to a
relative error `3 δ`. -/
private theorem norm_mul_sub_mul_le (hδ : δ ≤ 1) (hu : ‖u - p‖ ≤ δ * ‖p‖)
    (hv : ‖v - q‖ ≤ δ * ‖q‖) : ‖u * v - p * q‖ ≤ 3 * δ * (‖p‖ * ‖q‖) := by
  have hδp : 0 ≤ δ * ‖p‖ := (norm_nonneg _).trans hu
  calc ‖u * v - p * q‖ = ‖(u - p) * (v - q) + (u - p) * q + p * (v - q)‖ := by congr 1; ring
    _ ≤ ‖u - p‖ * ‖v - q‖ + ‖u - p‖ * ‖q‖ + ‖p‖ * ‖v - q‖ := by
      exact norm_add₃_le.trans_eq (by simp only [norm_mul])
    _ ≤ δ * ‖p‖ * (1 * ‖q‖) + δ * ‖p‖ * ‖q‖ + ‖p‖ * (δ * ‖q‖) := by
      gcongr
      exact hv.trans (by gcongr)
    _ = 3 * δ * (‖p‖ * ‖q‖) := by ring

/-- Outside the arc `θ² B < 1`, the Gaussian of variance `1 / B'` makes up for the loss from
`1 / √B` to `1 / √(B + B')`. -/
private theorem exp_neg_div_sqrt_le (hB' : 0 ≤ B') (hθ : 1 ≤ θ ^ 2 * B) :
    Real.exp (-(θ ^ 2 * B' / 2)) / √B ≤ 1 / √(B + B') := by
  have hB : 0 < B := pos_of_mul_pos_right (one_pos.trans_le hθ) (sq_nonneg θ)
  have hkey : B + B' ≤ Real.exp (θ ^ 2 * B' / 2) ^ 2 * B := by
    have hexp : Real.exp (θ ^ 2 * B' / 2) ^ 2 = Real.exp (θ ^ 2 * B') := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    calc B + B' ≤ B + θ ^ 2 * B * B' := by gcongr; exact le_mul_of_one_le_left hB' hθ
      _ = (θ ^ 2 * B' + 1) * B := by ring
      _ ≤ _ := by rw [hexp]; gcongr; exact Real.add_one_le_exp _
  rw [Real.exp_neg, ← one_div, div_div]
  gcongr
  rw [← Real.sqrt_sq (Real.exp_pos (θ ^ 2 * B' / 2)).le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hkey

/-- Decay of a product at a point where one factor decays and the other one is bounded by a
Gaussian. -/
private theorem norm_mul_le_of_norm_le_exp (hB' : 0 ≤ B') (hθ : 1 ≤ θ ^ 2 * B)
    (hu : ‖u‖ ≤ x / √B) (hv : ‖v‖ ≤ y * Real.exp (-(θ ^ 2 * B' / 2))) :
    ‖u * v‖ ≤ x * y / √(B + B') := by
  have hB : 0 < B := pos_of_mul_pos_right (one_pos.trans_le hθ) (sq_nonneg θ)
  have hx : 0 ≤ x := by
    simpa using (le_div_iff₀ (Real.sqrt_pos.2 hB)).1 ((norm_nonneg u).trans hu)
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hv) (Real.exp_pos _)
  calc ‖u * v‖ ≤ x / √B * (y * Real.exp (-(θ ^ 2 * B' / 2))) := by
        rw [norm_mul]
        gcongr
    _ = x * y * (Real.exp (-(θ ^ 2 * B' / 2)) / √B) := by ring
    _ ≤ x * y * (1 / √(B + B')) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_sqrt_le hB' hθ) (mul_nonneg hx hy)
    _ = x * y / √(B + B') := by ring

/-- Decay of a product at a point where both factors decay. -/
private theorem norm_mul_le_of_norm_le_div_sqrt (hB : 1 ≤ B) (hB' : 1 ≤ B') (hu : ‖u‖ ≤ x / √B)
    (hv : ‖v‖ ≤ y / √B') : ‖u * v‖ ≤ x * (2 * y) / √(B + B') := by
  have hx : 0 ≤ x / √B := (norm_nonneg u).trans hu
  have hy : 0 ≤ y / √B' := (norm_nonneg v).trans hv
  have hs : √(B + B') ≤ 2 * (√B * √B') := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_left (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    nlinarith
  rw [le_div_iff₀ (by positivity), norm_mul]
  calc ‖u‖ * ‖v‖ * √(B + B') ≤ x / √B * (y / √B') * (2 * (√B * √B')) := by gcongr
    _ = x * (2 * y) := by field_simp

end Point

/-! ### Products of admissible functions -/

namespace IsHaymanAdmissible

variable {G H : ℂ → ℂ} {R₁ R₂ : ℝ} {ρ : ℝ≥0∞}

/-- The modulus of the Gaussian approximation of an admissible function. -/
private theorem norm_mul_exp (hG : IsHaymanAdmissible G R₁ ρ) {r : ℝ} (hr : R₁ < r)
    (hrρ : ENNReal.ofReal r < ρ) (θ : ℝ) :
    ‖G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ =
      (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)) := by
  rw [norm_mul, norm_exp_ofReal_mul_I_sub_sq_mul_div_two, ← hG.re_eq_self hr hrρ, ofReal_re,
    Complex.norm_of_nonneg (hG.pos r hr hrρ).2.le]

/-- Where an admissible function is close to its Gaussian approximation, it is at most twice as
large. -/
private theorem norm_le_two_mul_exp (hG : IsHaymanAdmissible G R₁ ρ) {r : ℝ} (hr : R₁ < r)
    (hrρ : ENNReal.ofReal r < ρ) {θ δ : ℝ} (hδ : δ ≤ 1) {u : ℂ}
    (hu : ‖u - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
      δ * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2))) :
    ‖u‖ ≤ 2 * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)) := by
  have hg := (hG.pos r hr hrρ).2
  refine (norm_le_norm_add_norm_sub' u _).trans ((add_le_add (hG.norm_mul_exp hr hrρ θ).le
    (hu.trans (by gcongr : _ ≤ 1 * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2))))).trans_eq ?_)
  ring

/-- At the real points of `(max R₁ R₂, ρ)` the product of two admissible functions is real, its
real part is the product of the real parts, and its quantities `a` and `b` are the sums of those of
the factors. -/
private theorem mul_apply (hG : IsHaymanAdmissible G R₁ ρ) (hH : IsHaymanAdmissible H R₂ ρ) {r : ℝ}
    (hr : max R₁ R₂ < r) (hrρ : ENNReal.ofReal r < ρ) :
    (G r * H r).im = 0 ∧ (G r * H r).re = (G r).re * (H r).re ∧
      haymanA (fun z ↦ G z * H z) r = haymanA G r + haymanA H r ∧
      haymanB (fun z ↦ G z * H z) r = haymanB G r + haymanB H r := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
  have hG' := hG.analyticAt_ofReal h₁ hrρ
  have hH' := hH.analyticAt_ofReal h₂ hrρ
  have hG₀ := hG.ne_zero h₁ hrρ
  have hH₀ := hH.ne_zero h₂ hrρ
  refine ⟨?_, ?_, haymanA_mul hG'.differentiableAt hH'.differentiableAt hG₀ hH₀,
    haymanB_mul hG' hH' hG₀ hH₀⟩ <;>
  simp [mul_re, mul_im, (hG.pos r h₁ hrρ).1, (hH.pos r h₂ hrρ).1]

/-- Locality of a product at one point, from locality of the factors. -/
private theorem norm_mul_sub_le (hG : IsHaymanAdmissible G R₁ ρ) (hH : IsHaymanAdmissible H R₂ ρ)
    {r θ δ : ℝ} {u v : ℂ} (hr : max R₁ R₂ < r) (hrρ : ENNReal.ofReal r < ρ) (hδ : δ ≤ 1)
    (hu : ‖u - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
      δ * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)))
    (hv : ‖v - H r * exp (θ * haymanA H r * I - θ ^ 2 * haymanB H r / 2)‖ ≤
      δ * (H r).re * Real.exp (-(θ ^ 2 * haymanB H r / 2))) :
    ‖u * v - G r * H r * exp (θ * haymanA (fun z ↦ G z * H z) r * I -
        θ ^ 2 * haymanB (fun z ↦ G z * H z) r / 2)‖ ≤
      3 * δ * (G r * H r).re *
        Real.exp (-(θ ^ 2 * haymanB (fun z ↦ G z * H z) r / 2)) := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
  obtain ⟨-, hre, ha, hb⟩ := hG.mul_apply hH hr hrρ
  have hexp : exp (θ * (haymanA G r + haymanA H r : ℝ) * I -
        θ ^ 2 * (haymanB G r + haymanB H r : ℝ) / 2) =
      exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2) *
        exp (θ * haymanA H r * I - θ ^ 2 * haymanB H r / 2) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp' : Real.exp (-(θ ^ 2 * (haymanB G r + haymanB H r) / 2)) =
      Real.exp (-(θ ^ 2 * haymanB G r / 2)) * Real.exp (-(θ ^ 2 * haymanB H r / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_assoc δ, ← hG.norm_mul_exp h₁ hrρ] at hu
  rw [mul_assoc δ, ← hH.norm_mul_exp h₂ hrρ] at hv
  rw [ha, hb, hre, hexp, hexp', mul_mul_mul_comm]
  refine (norm_mul_sub_mul_le hδ hu hv).trans_eq ?_
  rw [hG.norm_mul_exp h₁ hrρ, hH.norm_mul_exp h₂ hrρ]
  ring

/-- Decay of a product at one point `r e^{iθ}`, from locality and decay of the factors with angles
`t₁`, `t₂` outside of which the Gaussian factors are at most `e^{-1/2}`. -/
private theorem norm_mul_le (hG : IsHaymanAdmissible G R₁ ρ) (hH : IsHaymanAdmissible H R₂ ρ)
    {r θ δ t₁ t₂ : ℝ} {u v : ℂ} (hr : max R₁ R₂ < r) (hrρ : ENNReal.ofReal r < ρ)
    (hδ : δ ≤ 1) (hb₁ : 1 ≤ haymanB G r) (hb₂ : 1 ≤ haymanB H r)
    (ht₁ : t₁ ≤ |θ| → 1 ≤ θ ^ 2 * haymanB G r) (ht₂ : t₂ ≤ |θ| → 1 ≤ θ ^ 2 * haymanB H r)
    (hlu : |θ| ≤ t₁ → ‖u - G r * exp (θ * haymanA G r * I - θ ^ 2 * haymanB G r / 2)‖ ≤
      δ * (G r).re * Real.exp (-(θ ^ 2 * haymanB G r / 2)))
    (hlv : |θ| ≤ t₂ → ‖v - H r * exp (θ * haymanA H r * I - θ ^ 2 * haymanB H r / 2)‖ ≤
      δ * (H r).re * Real.exp (-(θ ^ 2 * haymanB H r / 2)))
    (hdu : t₁ ≤ |θ| → ‖u‖ ≤ δ * (G r).re / √(haymanB G r))
    (hdv : t₂ ≤ |θ| → ‖v‖ ≤ δ * (H r).re / √(haymanB H r)) (hθ : min t₁ t₂ ≤ |θ|) :
    ‖u * v‖ ≤ 2 * δ * (G r * H r).re / √(haymanB (fun z ↦ G z * H z) r) := by
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
  obtain ⟨-, hre, -, hb⟩ := hG.mul_apply hH hr hrρ
  have hh := (hH.pos r h₂ hrρ).2
  rw [hb, hre]
  rcases le_or_gt t₁ |θ| with h | h <;> rcases le_or_gt t₂ |θ| with h' | h'
  · -- Both factors decay.
    have hx : 0 ≤ δ * (G r).re := by
      simpa using (le_div_iff₀ (Real.sqrt_pos.2 (one_pos.trans_le hb₁))).1
        ((norm_nonneg u).trans (hdu h))
    calc ‖u * v‖ ≤ δ * (G r).re * (2 * (δ * (H r).re)) / √(haymanB G r + haymanB H r) :=
          norm_mul_le_of_norm_le_div_sqrt hb₁ hb₂ (hdu h) (hdv h')
      _ ≤ δ * (G r).re * (2 * (1 * (H r).re)) / √(haymanB G r + haymanB H r) := by gcongr
      _ = _ := by ring
  · refine (norm_mul_le_of_norm_le_exp (zero_le_one.trans hb₂) (ht₁ h) (hdu h)
      (hH.norm_le_two_mul_exp h₂ hrρ hδ (hlv h'.le))).trans_eq ?_
    ring
  · rw [mul_comm u, add_comm (haymanB G r)]
    refine (norm_mul_le_of_norm_le_exp (zero_le_one.trans hb₁) (ht₂ h') (hdv h')
      (hG.norm_le_two_mul_exp h₁ hrρ hδ (hlu h.le))).trans_eq ?_
    ring
  · exact absurd (lt_min h h') (not_lt.2 hθ)

/-- **Products of Hayman-admissible functions.** If `G` and `H` are Hayman-admissible on the disc
of radius `ρ`, real and positive on `(R₁, ρ)` and `(R₂, ρ)` respectively, then `G H` is
Hayman-admissible on that disc, and real and positive on `(max R₁ R₂, ρ)` (Flajolet–Sedgewick,
Theorem VIII.5 (i)). -/
theorem mul (hG : IsHaymanAdmissible G R₁ ρ) (hH : IsHaymanAdmissible H R₂ ρ) :
    IsHaymanAdmissible (fun z ↦ G z * H z) (max R₁ R₂) ρ := by
  have hmax : ENNReal.ofReal (max R₁ R₂) < ρ := by
    simpa only [ENNReal.ofReal_max] using max_lt hG.lt_radius hH.lt_radius
  have hnear := eventually_lt_and_ofReal_lt_leftNhdsRadius hmax
  have hpos {r : ℝ} (hr : max R₁ R₂ < r) (hrρ : ENNReal.ofReal r < ρ) : 0 < (G r * H r).re := by
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
    rw [(hG.mul_apply hH hr hrρ).2.1]
    exact mul_pos (hG.pos r h₁ hrρ).2 (hH.pos r h₂ hrρ).2
  obtain ⟨θ₁, hθ₁, hloc₁, hdec₁, hwide₁⟩ := hG.exists_tendsto_sq_mul_haymanB
  obtain ⟨θ₂, hθ₂, hloc₂, hdec₂, hwide₂⟩ := hH.exists_tendsto_sq_mul_haymanB
  refine ⟨hG.differentiableOn.mul hH.differentiableOn, hG.nonneg.trans (le_max_left _ _), hmax,
    fun r hr hrρ ↦ ⟨(hG.mul_apply hH hr hrρ).1, hpos hr hrρ⟩, ?_, fun r ↦ min (θ₁ r) (θ₂ r),
    fun r hr hrρ ↦ ?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · refine (hG.tendsto_b.atTop_add_atTop hH.tendsto_b).congr' ?_
    filter_upwards [hnear] with r ⟨hr, hrρ⟩ using (hG.mul_apply hH hr hrρ).2.2.2.symm
  · obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
    exact ⟨lt_min (hθ₁ r h₁ hrρ).1 (hθ₂ r h₂ hrρ).1, (min_le_left _ _).trans_lt (hθ₁ r h₁ hrρ).2⟩
  · have hδ : 0 < min 1 (ε / 3) := by positivity
    filter_upwards [hnear, hloc₁ _ hδ, hloc₂ _ hδ] with r ⟨hr, hrρ⟩ hl₁ hl₂ θ hθ
    have := hpos hr hrρ
    refine (hG.norm_mul_sub_le hH hr hrρ (min_le_left _ _)
      (hl₁ θ (hθ.trans (min_le_left _ _))) (hl₂ θ (hθ.trans (min_le_right _ _)))).trans ?_
    gcongr
    linarith [min_le_right 1 (ε / 3)]
  · have hδ : 0 < min 1 (ε / 2) := by positivity
    -- Outside the arc of one factor the exponent of its Gaussian is at least `1 / 2`.
    have hsq {t B : ℝ} (ht : 0 < t) (hB : 1 ≤ B) (hw : 1 ≤ t ^ 2 * B) {θ : ℝ} (h : t ≤ |θ|) :
        1 ≤ θ ^ 2 * B := by
      refine hw.trans ?_
      rw [← sq_abs θ]
      gcongr
    filter_upwards [hnear, hloc₁ _ hδ, hloc₂ _ hδ, hdec₁ _ hδ, hdec₂ _ hδ,
      hwide₁.eventually_ge_atTop 1, hwide₂.eventually_ge_atTop 1,
      hG.tendsto_b.eventually_ge_atTop 1, hH.tendsto_b.eventually_ge_atTop 1]
      with r ⟨hr, hrρ⟩ hl₁ hl₂ hd₁ hd₂ hw₁ hw₂ hb₁ hb₂ θ hθ hθπ
    obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hr
    have := hpos hr hrρ
    refine (hG.norm_mul_le hH hr hrρ (min_le_left _ _) hb₁ hb₂
      (hsq (hθ₁ r h₁ hrρ).1 hb₁ hw₁) (hsq (hθ₂ r h₂ hrρ).1 hb₂ hw₂) (hl₁ θ) (hl₂ θ)
      (hd₁ θ · hθπ) (hd₂ θ · hθπ) hθ).trans ?_
    gcongr
    linarith [min_le_right 1 (ε / 2)]

end IsHaymanAdmissible

end TauCeti
