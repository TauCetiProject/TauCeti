/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Basic
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Radial Burkholder majorization

The radial Burkholder function dominates the difference of powers
`y ^ p - (max p p' - 1) ^ p * x ^ p` for nonnegative radii and `1 < p`, where
`p' = p / (p - 1)`. This is the scalar majorization used in sharp differential
subordination inequalities for Hilbert-space martingales.

Below exponent two, normalization to `x + y = 1` reduces the estimate to a
one-variable function with its minimum at `x = (p - 1) / p`. Above two, the
estimate is the scalar Bellman inequality for `burkholderPhi`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, especially (4.5.18).
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. **12** (1984), 647–702.
-/

public section

namespace TauCeti

open Set

private theorem burkholder_low_endpoint {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) :
    p ^ (2 - p) / (p - 1) ≤ (p - 1)⁻¹ ^ p := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  -- The weighted logarithm bound uses weights p - 1 and 2 - p, whose sum is one.
  have hlog : (p - 1) * Real.log (p - 1) + (2 - p) * Real.log p ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp₁) hp₁.le
    have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp₀)
      (by linarith : 0 ≤ 2 - p)
    nlinarith
  have hpow : p ^ (2 - p) ≤ (p - 1) ^ (1 - p) := by
    rw [Real.rpow_def_of_pos hp₀, Real.rpow_def_of_pos hp₁, Real.exp_le_exp]
    nlinarith
  rw [div_le_iff₀ hp₁]
  convert hpow using 1
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add_one hp₁.ne']
  congr 1; ring

private theorem burkholder_low_contact {p : ℝ} (hp : 1 < p) :
    (p - 1)⁻¹ ^ p * ((p - 1) / p) ^ (p - 1) +
      (1 - (p - 1) / p) ^ (p - 1) = p ^ (2 - p) / (p - 1) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have ha : 1 - (p - 1) / p = 1 / p := by field_simp; ring
  have hq : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
    rw [← Real.rpow_add_one hp₁.ne']; congr 1; ring
  have hpp : p ^ (2 - p) = p / p ^ (p - 1) := by
    rw [show 2 - p = 1 - (p - 1) by ring, Real.rpow_sub hp₀, Real.rpow_one]
  simp only [ha, Real.div_rpow hp₁.le hp₀.le,
    Real.div_rpow zero_le_one hp₀.le, Real.one_rpow, Real.inv_rpow hp₁.le, hq, hpp]
  have : p ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hp₀ _).ne'
  have : (p - 1) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hp₁ _).ne'
  field_simp
  ring

private theorem burkholder_low_crossing {p s : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    let c := p ^ (2 - p) / (p - 1)
    let k := fun t : ℝ => (p - 1)⁻¹ ^ p * t ^ (p - 1) + (1 - t) ^ (p - 1)
    (s ≤ (p - 1) / p → k s ≤ c) ∧ ((p - 1) / p ≤ s → c ≤ k s) := by
  dsimp only
  let k := fun t : ℝ => (p - 1)⁻¹ ^ p * t ^ (p - 1) + (1 - t) ^ (p - 1)
  let c := p ^ (2 - p) / (p - 1)
  let a := (p - 1) / p
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have ha₀ : 0 ≤ a := (div_pos hp₁ hp₀).le
  have ha₁ : a < 1 := (div_lt_one hp₀).2 (by linarith)
  -- Concavity and the endpoint at one give the single crossing at the contact point.
  have hk : ConcaveOn ℝ (Icc 0 1) k := by
    have hpow := Real.concaveOn_rpow (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 1)
    have hleft := hpow.subset Icc_subset_Ici_self (convex_Icc 0 1)
    have hright : ConcaveOn ℝ (Icc 0 1) (fun t : ℝ => (1 - t) ^ (p - 1)) := by
      refine ((hpow.comp_affineMap (AffineMap.lineMap (1 : ℝ) 0)).subset
        (fun t ht => ?_) (convex_Icc 0 1)).congr (fun t _ => ?_)
      · simpa [AffineMap.lineMap_apply_ring'] using sub_nonneg.mpr ht.2
      · simp [AffineMap.lineMap_apply_ring', sub_eq_add_neg, add_comm]
    exact (hleft.smul (Real.rpow_nonneg (inv_nonneg.mpr hp₁.le) _)).add hright
  have hka : k a = c := burkholder_low_contact hp
  have hk₁ : c ≤ k 1 := by
    simpa [k, c, Real.zero_rpow hp₁.ne'] using burkholder_low_endpoint hp h₂
  refine ⟨fun hsa => ?_, fun has => ?_⟩
  · rcases hsa.eq_or_lt with rfl | hsa
    · exact hka.le
    have hsl := hk.slope_anti_adjacent (x := s) (y := a) (z := 1)
      ⟨hs₀, hs₁⟩ ⟨zero_le_one, le_rfl⟩ hsa ha₁
    rw [hka] at hsl
    have hz : 0 ≤ (c - k s) / (a - s) :=
      (div_nonneg (sub_nonneg.mpr hk₁) (sub_pos.mpr ha₁).le).trans hsl
    rw [le_div_iff₀ (sub_pos.mpr hsa), zero_mul] at hz
    exact sub_nonneg.mp hz
  · have hseg := hk.ge_on_segment ⟨ha₀, ha₁.le⟩ ⟨zero_le_one, le_rfl⟩
      (by rw [segment_eq_Icc ha₁.le]; exact ⟨has, hs₁⟩ : s ∈ segment ℝ a 1)
    simpa [hka, min_eq_left hk₁] using hseg

private theorem hasDerivAt_burkholder_low_gap {p : ℝ} (hp : 1 ≤ p) (s : ℝ) :
    HasDerivAt
      (fun t : ℝ => p ^ (2 - p) * (1 - p / (p - 1) * t) - (1 - t) ^ p +
        (p - 1)⁻¹ ^ p * t ^ p)
      (p * ((p - 1)⁻¹ ^ p * s ^ (p - 1) + (1 - s) ^ (p - 1) -
        p ^ (2 - p) / (p - 1))) s := by
  have ha := Real.hasDerivAt_rpow_const (x := s) (p := p) (Or.inr hp)
  have hb := ((hasDerivAt_id' s).const_sub 1).rpow_const (p := p) (Or.inr hp)
  have hc := (((hasDerivAt_id' s).const_mul (p / (p - 1))).const_sub 1).const_mul
    (p ^ (2 - p))
  convert (hc.sub hb).add (ha.const_mul ((p - 1)⁻¹ ^ p)) using 1; ring

private theorem burkholder_low_segment {p s : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    (1 - s) ^ p - (p - 1)⁻¹ ^ p * s ^ p ≤
      p ^ (2 - p) * (1 - p / (p - 1) * s) := by
  let F := fun t : ℝ => p ^ (2 - p) * (1 - p / (p - 1) * t) - (1 - t) ^ p +
    (p - 1)⁻¹ ^ p * t ^ p
  let a := (p - 1) / p
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have ha₀ : 0 ≤ a := (div_pos hp₁ hp₀).le
  have ha₁ : a ≤ 1 := (div_le_one hp₀).2 (by linarith)
  have hF : Continuous F := by dsimp [F]; fun_prop (disch := linarith)
  have hFa : F a = 0 := by
    have ha : 1 - a = 1 / p := by dsimp [a]; field_simp; ring
    simp only [F, ha, a, Real.div_rpow hp₁.le hp₀.le,
      Real.div_rpow zero_le_one hp₀.le, Real.one_rpow, Real.inv_rpow hp₁.le]
    field_simp
    ring
  -- The gap decreases up to the contact point and increases afterwards.
  suffices 0 ≤ F s by dsimp [F] at this; linarith
  rw [← hFa]
  rcases le_total s a with hsa | has
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a) hF.continuousOn
      (fun t _ => (hasDerivAt_burkholder_low_gap hp.le t).hasDerivWithinAt)
      (fun t ht => ?_) ⟨hs₀, hsa⟩ ⟨ha₀, le_rfl⟩ hsa
    rw [interior_Icc] at ht
    have hc := (burkholder_low_crossing hp h₂ ht.1.le (ht.2.le.trans ha₁)).1 ht.2.le
    exact mul_nonpos_of_nonneg_of_nonpos hp₀.le (sub_nonpos.mpr hc)
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a 1) hF.continuousOn
      (fun t _ => (hasDerivAt_burkholder_low_gap hp.le t).hasDerivWithinAt)
      (fun t ht => ?_) ⟨le_rfl, ha₁⟩ ⟨has, hs₁⟩ has
    rw [interior_Icc] at ht
    have hc := (burkholder_low_crossing hp h₂ (ha₀.trans ht.1.le) ht.2.le).2 ht.1.le
    exact mul_nonneg hp₀.le (sub_nonneg.mpr hc)

/-- The radial Burkholder function. For `p > 1` its coefficient uses the larger of
`p` and its Hölder conjugate; its arguments are intended to be nonnegative radii. -/
noncomputable def burkholderU (p x y : ℝ) : ℝ :=
  p * (1 - 1 / max p (Real.conjExponent p)) ^ (p - 1) *
    (y - (max p (Real.conjExponent p) - 1) * x) * (x + y) ^ (p - 1)

/-- The defining formula for the radial Burkholder function. -/
theorem burkholderU_def (p x y : ℝ) :
    burkholderU p x y = p * (1 - 1 / max p (Real.conjExponent p)) ^ (p - 1) *
      (y - (max p (Real.conjExponent p) - 1) * x) * (x + y) ^ (p - 1) := (rfl)

/-- Below exponent two the conjugate exponent determines the radial function. -/
theorem burkholderU_of_le_two {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) (x y : ℝ) :
    burkholderU p x y = p ^ (2 - p) * (y - (p - 1)⁻¹ * x) * (x + y) ^ (p - 1) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hmax : p ≤ Real.conjExponent p := by
    rw [Real.conjExponent, le_div_iff₀ hp₁]; nlinarith
  have hb : Real.conjExponent p - 1 = (p - 1)⁻¹ := by
    rw [Real.conjExponent]; field_simp; ring
  have ha : 1 - 1 / Real.conjExponent p = 1 / p := by
    rw [Real.conjExponent]; field_simp; ring
  have hc : p * (1 / p) ^ (p - 1) = p ^ (2 - p) := by
    have hpp : p ^ (2 - p) = p / p ^ (p - 1) := by
      rw [show 2 - p = 1 - (p - 1) by ring, Real.rpow_sub hp₀, Real.rpow_one]
    rw [Real.div_rpow zero_le_one hp₀.le, Real.one_rpow, hpp]
    ring
  rw [burkholderU_def, max_eq_right hmax, hb, ha, hc]

/-- Above exponent two the radial function is the negative scalar Bellman function. -/
theorem burkholderU_of_two_le {p : ℝ} (h₂ : 2 ≤ p) (x y : ℝ) :
    burkholderU p x y =
      -((p - 1) ^ (p - 1) / p ^ (p - 2) * burkholderPhi p x y) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hmax : Real.conjExponent p ≤ p := by
    rw [Real.conjExponent, div_le_iff₀ hp₁]; nlinarith
  have ha : 1 - 1 / p = (p - 1) / p := by field_simp
  have hc : p * ((p - 1) / p) ^ (p - 1) = (p - 1) ^ (p - 1) / p ^ (p - 2) := by
    rw [Real.div_rpow hp₁.le hp₀.le,
      show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hp₀.ne']
    field_simp
  rw [burkholderU_def, max_eq_left hmax, ha, hc, burkholderPhi_def]
  ring

/-- The radial function vanishes at the origin. -/
@[simp]
theorem burkholderU_zero_zero (p : ℝ) : burkholderU p 0 0 = 0 := by
  simp [burkholderU_def]

/-- At exponent two the radial majorization is the exact difference of squares. -/
@[simp]
theorem burkholderU_two (x y : ℝ) : burkholderU 2 x y = y ^ 2 - x ^ 2 := by
  rw [burkholderU_of_two_le le_rfl, burkholderPhi_def]
  norm_num
  ring

/-- The radial Burkholder function is positively homogeneous of degree `p`. -/
theorem burkholderU_mul_mul {p c x y : ℝ} (hc : 0 ≤ c)
    (hxy : 0 ≤ x + y) :
    burkholderU p (c * x) (c * y) = c ^ p * burkholderU p x y := by
  by_cases hp : p = 0
  · subst p
    simp [burkholderU_def]
  have hpow : c ^ p = c ^ (p - 1) * c := by
    rw [← Real.rpow_add_one' hc (by simpa using hp)]
    congr 1; ring
  rw [burkholderU_def, burkholderU_def, ← mul_add, Real.mul_rpow hc hxy, hpow]
  ring

/-- Scalar majorization for radii at exponents between one and two. -/
theorem sub_rpow_le_burkholderU_of_le_two {p x y : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ p - (p - 1)⁻¹ ^ p * x ^ p ≤ burkholderU p x y := by
  have hp₀ : 0 < p := by linarith
  rcases (add_nonneg hx hy).eq_or_lt with h | hσ
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := ⟨by linarith, by linarith⟩
    simp [Real.zero_rpow hp₀.ne']
  -- Positive homogeneity reduces the two radii to the unit segment.
  let σ := x + y
  have hs₀ : 0 ≤ x / σ := div_nonneg hx hσ.le
  have hs₁ : x / σ ≤ 1 := (div_le_one hσ).2 (by linarith)
  have ex : σ * (x / σ) = x := by field_simp [show σ ≠ 0 from hσ.ne']
  have ey : σ * (1 - x / σ) = y := by dsimp [σ]; field_simp [hσ.ne']; ring
  have hΦ : burkholderU p x y = σ ^ p * (p ^ (2 - p) * (1 - p / (p - 1) * (x / σ))) := by
    rw [burkholderU_of_le_two hp h₂, Real.rpow_sub_one hσ.ne']
    dsimp [σ]
    field_simp [hσ.ne', ne_of_gt (show 0 < p - 1 by linarith)]
    ring
  have key := mul_le_mul_of_nonneg_left (burkholder_low_segment hp h₂ hs₀ hs₁)
    (Real.rpow_nonneg hσ.le p)
  have hxp : x ^ p = σ ^ p * (x / σ) ^ p := by
    rw [← Real.mul_rpow hσ.le hs₀, ex]
  have hyp : y ^ p = σ ^ p * (1 - x / σ) ^ p := by
    rw [← Real.mul_rpow hσ.le (by linarith), ey]
  rw [hΦ, hxp, hyp]
  linarith

/-- **Radial Burkholder majorization.** The sharp Hilbert-space coefficient is the
larger of the two conjugate exponents minus one. -/
theorem sub_rpow_le_burkholderU {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ p - (max p (Real.conjExponent p) - 1) ^ p * x ^ p ≤ burkholderU p x y := by
  have hp₁ : 0 < p - 1 := by linarith
  rcases le_total p 2 with h₂ | h₂
  · have hmax : p ≤ Real.conjExponent p := by
      rw [Real.conjExponent, le_div_iff₀ hp₁]; nlinarith
    have hb : Real.conjExponent p - 1 = (p - 1)⁻¹ := by
      rw [Real.conjExponent]; field_simp; ring
    rw [max_eq_right hmax, hb]
    exact sub_rpow_le_burkholderU_of_le_two hp h₂ hx hy
  · have hmax : Real.conjExponent p ≤ p := by
      rw [Real.conjExponent, div_le_iff₀ hp₁]; nlinarith
    rw [max_eq_left hmax, burkholderU_of_two_le h₂]
    linarith only [mul_burkholderPhi_le h₂ hx hy]

end TauCeti
