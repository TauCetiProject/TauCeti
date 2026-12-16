/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Pow.Burkholder.Basic
public import TauCeti.Basic.Real.ConjExponents
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.MeanInequalities.Pow

/-!
# Radial Burkholder majorization

The radial Burkholder function dominates the difference of powers
`y ^ p - (max p p' - 1) ^ p * x ^ p` for nonnegative radii and `1 < p`, where
`p' = p / (p - 1)`. This is the scalar majorization used in sharp differential
subordination inequalities for Hilbert-space martingales.

Below exponent two, normalization to `x + y = 1` reduces the estimate to a
one-variable function with its minimum at `x = (p - 1) / p`. Above two, the
estimate is the scalar Bellman inequality for `burkholderPhi`.

Continuity and an absolute bound by a constant times `x ^ p + y ^ p` also hold
for `p ≥ 1`; they give integrability at the norms of two `Lᵖ` functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, especially (4.5.18).
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. **12** (1984), 647–702.
-/

public section

namespace TauCeti

open Set
open scoped NNReal

private theorem burkholder_low_endpoint {p : ℝ} (hp : 1 < p) (h₂ : p ≤ 2) :
    p ^ (2 - p) / (p - 1) ≤ (p - 1)⁻¹ ^ p := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hmean := Real.geom_mean_le_arith_mean2_weighted hp₁.le
    (sub_nonneg.mpr h₂) hp₁.le hp₀.le (by ring : p - 1 + (2 - p) = 1)
  have harith : (p - 1) * (p - 1) + (2 - p) * p = 1 := by ring
  rw [harith] at hmean
  have hpow : p ^ (2 - p) ≤ (p - 1) ^ (1 - p) := by
    calc
      _ ≤ 1 / (p - 1) ^ (p - 1) :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hp₁ _)).2 (by simpa [mul_comm] using hmean)
      _ = (p - 1) ^ (1 - p) := by rw [one_div, ← Real.rpow_neg hp₁.le, neg_sub]
  rw [div_le_iff₀ hp₁]
  convert hpow using 1
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add_one hp₁.ne']
  congr 1; ring

private theorem burkholder_low_power {p : ℝ} (hp : 0 < p) :
    p ^ (2 - p) = p / p ^ (p - 1) := by
  have he : 2 - p = 1 - (p - 1) := by ring
  rw [he, Real.rpow_sub hp, Real.rpow_one]

private theorem burkholder_low_contact {p : ℝ} (hp : 1 < p) :
    (p - 1)⁻¹ ^ p * ((p - 1) / p) ^ (p - 1) +
      (1 - (p - 1) / p) ^ (p - 1) = p ^ (2 - p) / (p - 1) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have ha : 1 - (p - 1) / p = 1 / p := by field_simp; ring
  have hq : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) := by
    rw [← Real.rpow_add_one hp₁.ne']; congr 1; ring
  simp only [ha, Real.div_rpow hp₁.le hp₀.le,
    Real.div_rpow zero_le_one hp₀.le, Real.one_rpow, Real.inv_rpow hp₁.le, hq,
    burkholder_low_power hp₀]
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
  · have hs : s ∈ segment ℝ a 1 := by
      rw [segment_eq_Icc ha₁.le]
      exact ⟨has, hs₁⟩
    have hseg := hk.ge_on_segment ⟨ha₀, ha₁.le⟩ ⟨zero_le_one, le_rfl⟩ hs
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
  -- Mathlib's first derivative test supplies the two-sided minimum argument.
  suffices 0 ≤ F s by dsimp [F] at this; linarith
  rw [← hFa]
  refine isMinOn_Icc_of_deriv hF.continuousAt hF.continuousAt hF.continuousAt
    (fun t _ => (hasDerivAt_burkholder_low_gap hp.le t).differentiableAt.differentiableWithinAt)
    (fun t _ => (hasDerivAt_burkholder_low_gap hp.le t).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) (fun t ht => ?_) ⟨hs₀, hs₁⟩
  · rw [(hasDerivAt_burkholder_low_gap hp.le t).deriv]
    have hc := (burkholder_low_crossing hp h₂ ht.1.le (ht.2.le.trans ha₁)).1 ht.2.le
    exact mul_nonpos_of_nonneg_of_nonpos hp₀.le (sub_nonpos.mpr hc)
  · rw [(hasDerivAt_burkholder_low_gap hp.le t).deriv]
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
  have ha : 1 - 1 / Real.conjExponent p = 1 / p := by
    simpa only [one_div] using (Real.HolderConjugate.conjExponent hp).symm.one_sub_inv
  have hc : p * (1 / p) ^ (p - 1) = p ^ (2 - p) := by
    rw [Real.div_rpow zero_le_one hp₀.le, Real.one_rpow, burkholder_low_power hp₀]
    ring
  rw [burkholderU_def, Real.max_conjExponent_of_le_two hp h₂,
    Real.conjExponent_sub_one hp, ha, hc]

/-- Above exponent two the radial function is the negative scalar Bellman function. -/
theorem burkholderU_of_two_le {p : ℝ} (h₂ : 2 ≤ p) (x y : ℝ) :
    burkholderU p x y =
      -((p - 1) ^ (p - 1) / p ^ (p - 2) * burkholderPhi p x y) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have ha : 1 - 1 / p = (p - 1) / p := by
    simpa only [one_div, Real.conjExponent, inv_div] using
      (Real.HolderConjugate.conjExponent (by linarith : 1 < p)).one_sub_inv
  have hc : p * ((p - 1) / p) ^ (p - 1) = (p - 1) ^ (p - 1) / p ^ (p - 2) := by
    have he : p - 1 = (p - 2) + 1 := by ring
    rw [Real.div_rpow hp₁.le hp₀.le, he, Real.rpow_add_one hp₀.ne']
    field_simp
  rw [burkholderU_def, Real.max_conjExponent_of_two_le h₂, ha, hc, burkholderPhi_def]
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
  have he : p - 1 + 1 = p := sub_add_cancel p 1
  conv_rhs => lhs; rw [← he, Real.rpow_add_one' hc (he.symm ▸ hp)]
  rw [burkholderU_def, burkholderU_def, ← mul_add, Real.mul_rpow hc hxy]
  ring

/-- The radial certificate is nonpositive when the second nonnegative radius is
bounded by the first, as required for the initial value in differential subordination. -/
theorem burkholderU_nonpos {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hyx : y ≤ x) : burkholderU p x y ≤ 0 := by
  have hp₀ : 0 ≤ p := le_of_lt (lt_trans zero_lt_one hp)
  have hm := (Real.HolderConjugate.conjExponent hp).two_le_max
  have hbase : 0 ≤ 1 - 1 / max p (Real.conjExponent p) := by
    have hinv := (div_le_one (by linarith : 0 < max p (Real.conjExponent p))).2
      (by linarith : 1 ≤ max p (Real.conjExponent p))
    linarith
  have hlinear : y - (max p (Real.conjExponent p) - 1) * x ≤ 0 := by
    nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hp₀ (Real.rpow_nonneg hbase _)) hlinear)
    (Real.rpow_nonneg (add_nonneg hx hy) _)

/-- Scalar majorization for radii at exponents between one and two. -/
theorem rpow_sub_mul_rpow_le_burkholderU_of_le_two {p x y : ℝ} (hp : 1 < p) (h₂ : p ≤ 2)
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
  have hσ₀ : σ ≠ 0 := hσ.ne'
  have ex : σ * (x / σ) = x := by field_simp [hσ₀]
  have ey : σ * (1 - x / σ) = y := by dsimp [σ]; field_simp [hσ.ne']; ring
  have hΦ : burkholderU p x y = σ ^ p * (p ^ (2 - p) * (1 - p / (p - 1) * (x / σ))) := by
    have hsum : x / σ + (1 - x / σ) = 1 := by ring
    have hlinear : (1 - x / σ) - (p - 1)⁻¹ * (x / σ) =
        1 - p / (p - 1) * (x / σ) := by
      field_simp
      ring
    calc
      _ = σ ^ p * burkholderU p (x / σ) (1 - x / σ) := by
        simpa only [ex, ey] using
          burkholderU_mul_mul (p := p) (c := σ) (x := x / σ) (y := 1 - x / σ)
            hσ.le (by linarith : 0 ≤ x / σ + (1 - x / σ))
      _ = _ := by
        rw [burkholderU_of_le_two hp h₂, hsum, Real.one_rpow, mul_one, hlinear]
  have key := mul_le_mul_of_nonneg_left (burkholder_low_segment hp h₂ hs₀ hs₁)
    (Real.rpow_nonneg hσ.le p)
  have hxp : x ^ p = σ ^ p * (x / σ) ^ p := by
    rw [← Real.mul_rpow hσ.le hs₀, ex]
  have hyp : y ^ p = σ ^ p * (1 - x / σ) ^ p := by
    rw [← Real.mul_rpow hσ.le (by linarith), ey]
  rw [hΦ, hxp, hyp]
  linarith

/-- For `1 < p` and nonnegative radii `x`, `y`, the radial Burkholder function
bounds the weighted power difference `y ^ p - (max p (Real.conjExponent p) - 1) ^ p * x ^ p`
from above. -/
theorem rpow_sub_mul_rpow_le_burkholderU {p x y : ℝ} (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ^ p - (max p (Real.conjExponent p) - 1) ^ p * x ^ p ≤ burkholderU p x y := by
  rcases le_total p 2 with h₂ | h₂
  · rw [Real.max_conjExponent_of_le_two hp h₂, Real.conjExponent_sub_one hp]
    exact rpow_sub_mul_rpow_le_burkholderU_of_le_two hp h₂ hx hy
  · rw [Real.max_conjExponent_of_two_le h₂, burkholderU_of_two_le h₂]
    linarith only [mul_burkholderPhi_le h₂ hx hy]

/-- For `p ≥ 1`, the radial Burkholder function is continuous, including at the origin.
The real arguments need not be nonnegative. -/
@[fun_prop]
theorem continuous_burkholderU {p : ℝ} (hp : 1 ≤ p) :
    Continuous (fun z : ℝ × ℝ ↦ burkholderU p z.1 z.2) := by
  simp only [burkholderU_def]
  fun_prop (disch := linarith)

/-- The absolute radial Burkholder function has degree-`p` growth on nonnegative radii.
The constant depends only on `p`; the endpoint `p = 1` is allowed. -/
theorem exists_abs_burkholderU_le {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      |burkholderU p x y| ≤ C * (x ^ p + y ^ p) := by
  let a := p * (1 - 1 / max p (Real.conjExponent p)) ^ (p - 1)
  let b := max p (Real.conjExponent p) - 1
  let A := |a| * (1 + |b|)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨Real.toNNReal (A * 2 ^ (p - 1)), fun x y hx hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hlin : |y - b * x| ≤ (1 + |b|) * (x + y) := by
    calc
      _ ≤ |y| + |b * x| := abs_sub _ _
      _ = y + |b| * x := by rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg hx]
      _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg b) hy]
  have hsum : (x + y) * (x + y) ^ (p - 1) = (x + y) ^ p := by
    rw [mul_comm, ← Real.rpow_add_one' (add_nonneg hx hy) (by linarith : p - 1 + 1 ≠ 0),
      sub_add_cancel]
  calc
    |burkholderU p x y| = |a| * |y - b * x| * (x + y) ^ (p - 1) := by
      rw [burkholderU_def, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (add_nonneg hx hy) _)]
    _ ≤ |a| * ((1 + |b|) * (x + y)) * (x + y) ^ (p - 1) := by gcongr
    _ = A * (x + y) ^ p := by dsimp [A]; rw [← hsum]; ring
    _ ≤ A * (2 ^ (p - 1) * (x ^ p + y ^ p)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_add_le_mul_rpow_add_rpow hx hy hp) hA
    _ = _ := by ring

end TauCeti
