/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.SupNorm
import TauCeti.Analysis.Normed.Module.UMD.MeanReflection
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.RCLike.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A final common-sign split on opposite slopes

For finite supremum spaces the reduction
`CubeBound.exists_opposite_slopes_of_lt_two_add_log` leaves two unfinished coordinates.
A final increment with sign one can bring either input coordinate to one while keeping
the whole input inside the unit ball. The first outcome reaches the prescribed height
`b`, and the second falls short by `2z`, where `z = x j + m * δ` for step index `m` and mesh `δ`.
Weighting both outcomes bounds the loss by `(1 - x i) * z`.

The staircase hitting probabilities control that product. This yields a family of
logarithmic lower bounds for the UMD constant at every finite exponent at least one.
In particular, the bound is at least `2 + log (N / (27 / 5))` in positive dimension.
All coordinates use the same sign at each step.

## References

* A. Osękowski, *Sharp inequalities for martingales with values in ℓ∞ᴺ*,
  Electron. J. Probab. 18 (2013), paper 73, §4.2 (scalar staircase).
  The final common-sign split here uses the Burkholder envelope in place of
  coordinatewise signs.
-/

public noncomputable section

open Real
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {ι : Type*} [Fintype ι] {p : ℝ} {C : ℝ≥0}

-- Jensen on the last split, with the input endpoints in the unit ball.
private theorem CubeBound.last_split_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hC : CubeBound ℝ E (.ofReal p) C)
    (hp : 1 ≤ p) {x y u v : E} (hU : burkholderEnvelope ℝ p C x y ≤ 0)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d = 1)
    (hx : a • u + d • v = x) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    a * ‖y - x + u‖ + d * ‖y - x + v‖ ≤ C := by
  have hp₀ := zero_lt_one.trans_le hp
  have h := ((hC.zigzagConcave_burkholderEnvelope hp₀).concaveOn 0 (y - x)
    (norm_one (α := ℝ))).2 (Set.mem_univ u) (Set.mem_univ v) ha hd had
  simp only [hx, zero_add, one_smul, sub_add_cancel, smul_eq_mul] at h
  have hbound (w : E) (hw : ‖w‖ ≤ 1) :
      ‖y - x + w‖ ^ p - (C : ℝ) ^ p ≤ burkholderEnvelope ℝ p C w (y - x + w) := by
    refine le_trans (sub_le_sub_left ?_ _) (hC.le_burkholderEnvelope hp₀ _ _)
    exact mul_le_of_le_one_right (by positivity) (rpow_le_one (norm_nonneg _) hw hp₀.le)
  have hc := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (norm_nonneg (y - x + u)))
    (Set.mem_Ici.mpr (norm_nonneg (y - x + v))) ha hd had
  simp only [smul_eq_mul] at hc
  apply (rpow_le_rpow_iff (by positivity) C.coe_nonneg hp₀).mp
  refine hc.trans ?_
  have hsum := (add_le_add (mul_le_mul_of_nonneg_left (hbound u hu) ha)
    (mul_le_mul_of_nonneg_left (hbound v hv) hd)).trans (h.trans hU)
  linarith only [hsum, congrArg (fun r : ℝ ↦ r * (C : ℝ) ^ p) had]

-- The first endpoint has coordinate i equal to one, the second has j equal to one.
-- The condition x i + x j > 0 keeps the remaining entry of the first endpoint above -1.
private theorem CubeBound.two_coord_le (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 1 ≤ p) {x y : ι → ℝ} (hU : burkholderEnvelope ℝ p C x y ≤ 0)
    {i j : ι} (hij : i ≠ j) (hx : ∀ l, |x l| ≤ 1) (hs : 0 < x i + x j) :
    (1 + x i) / 2 * (y i - x i + 1) + (1 - x i) / 2 * (y j - x j + 1) ≤ C := by
  classical
  let a := (1 + x i) / 2
  let d := (1 - x i) / 2
  have ha : 0 < a := by unfold a; linarith [(abs_le.mp (hx j)).2]
  have hd : 0 ≤ d := by unfold d; linarith [(abs_le.mp (hx i)).2]
  have had : a + d = 1 := by unfold a d; ring
  let u := fun l ↦ if l = i then 1 else if l = j then (x j - d) / a else x l
  let v := fun l ↦ if l = i then -1 else if l = j then 1 else x l
  have hmean : a • u + d • v = x := by
    ext l
    by_cases hli : l = i
    · simp [hli, u, v, a, d]
      ring
    by_cases hlj : l = j
    · subst l
      simpa [u, v, hij.symm] using
        (congrArg (· + d) (mul_div_cancel₀ (x j - d) ha.ne')).trans (sub_add_cancel _ _)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v, ite_eq_right hli, ite_eq_right hlj]
    rw [← add_mul, had, one_mul]
  have hu : ‖u‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦ ?_
    have hq : |(x j - d) / a| ≤ 1 := by
      rw [abs_le, le_div_iff₀ ha, div_le_iff₀ ha]
      unfold a d
      constructor <;> linarith [(abs_le.mp (hx j)).2]
    rw [Real.norm_eq_abs]
    unfold u
    split_ifs <;> simp [hq, hx]
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l ↦ ?_
    rw [Real.norm_eq_abs]
    unfold v
    split_ifs <;> simp [hx]
  have hcoord (w : ι → ℝ) (k : ι) (hk : w k = 1) :
      y k - x k + 1 ≤ ‖y - x + w‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ k)
    rw [Pi.add_apply, Pi.sub_apply, hk, Real.norm_eq_abs]
    exact le_abs_self _
  exact (add_le_add (mul_le_mul_of_nonneg_left (hcoord u i (by simp [u])) ha.le)
    (mul_le_mul_of_nonneg_left (hcoord v j (by simp [v, hij.symm])) hd)).trans
      (hC.last_split_le hp hU ha.le hd had hmean hu hv)

-- The staircase mass pays for the loss on the second outcome. The tangent at t
-- bounds z exp(-z) from above for all z ≥ 0 whenever t ≤ 1.
private theorem opposite_slopes_loss {r s δ t : ℝ} {m : ℕ}
    (hδ : 0 < δ) (hd : δ < 1) (hm : m ≠ 0) (hs : -δ < s) (hs' : s < 1) (ht : t ≤ 1)
    (hw : 1 + (1 - t) * exp (-t) / 2 <
      (1 + r) / 2 + (1 - s) * (((1 - δ) / (1 + δ)) ^ m / 2)) :
    0 < r + s ∧ (1 - r) * (s + m * δ) ≤ t ^ 2 * exp (-t) := by
  let q := (1 - δ) / (1 + δ)
  have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq' : q ≤ 1 - δ := div_le_self (by linarith) (by linarith)
  have hw' : 1 - r + (1 - t) * exp (-t) < (1 - s) * q ^ m := by
    unfold q
    linarith
  constructor
  · have h : (1 - s) * q ^ m ≤ 1 + s := by
      refine (mul_le_mul_of_nonneg_left (pow_le_of_le_one hq (by linarith) hm)
        (sub_nonneg.mpr hs'.le)).trans ?_
      unfold q
      rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 + δ)]
      linarith
    linarith [mul_nonneg (sub_nonneg.mpr ht) (exp_pos (-t)).le]
  let z := s + m * δ
  have hz : 0 < z := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    unfold z
    nlinarith
  have hprob : (1 - s) * q ^ m ≤ exp (-z) := by
    unfold z
    rw [neg_add, exp_add, ← mul_neg, exp_natCast_mul]
    exact mul_le_mul (one_sub_le_exp_neg s)
      (pow_le_pow_left₀ hq (hq'.trans (one_sub_le_exp_neg δ)) m)
      (by positivity) (exp_pos _).le
  have hmul : (1 - r + (1 - t) * exp (-t)) * (z - t + 1) ≤ exp (-t) := by
    refine (mul_le_mul_of_nonneg_right (hw'.le.trans hprob) (by linarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (z - t)) (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    ring_nf
  suffices (1 - r) * z ≤ t ^ 2 * exp (-t) from this
  apply le_of_mul_le_mul_right _ (by linarith : 0 < z - t + 1)
  have hsq := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (exp_pos (-t)).le) (sq_nonneg (z - t))
  linear_combination z * hmul + hsq

private theorem CubeBound.le_of_opposite_slopes (hC : CubeBound ℝ (ι → ℝ) (.ofReal p) C)
    (hp : 1 ≤ p) {b t : ℝ} (ht : t ≤ 1) (hb : 2 < b) (hCb : (C : ℝ) < b)
    (hlog : b < 2 + log (Fintype.card ι / (4 * (1 + (1 - t) * exp (-t) / 2)))) :
    b - t ^ 2 * exp (-t) ≤ C := by
  have hM : 1 ≤ 1 + (1 - t) * exp (-t) / 2 :=
    le_add_of_nonneg_right (by have := sub_nonneg.mpr ht; positivity)
  obtain ⟨x, y, i, j, m, δ, hδ, hd, hij, hm, hr, hi, hi', hj, hj', hyi, hyj, hw, hU⟩ :=
    hC.exists_opposite_slopes_of_lt_two_add_log (zero_lt_one.trans_le hp) hb hCb hM hlog
  have hm₀ : m ≠ 0 := by rintro rfl; norm_num at hm
  obtain ⟨hs, hloss⟩ := opposite_slopes_loss hδ hd hm₀ hj hj' ht hw
  have hx (l : ι) : |x l| ≤ 1 := by
    by_cases hli : l = i
    · rw [hli, abs_of_pos hi]
      exact hi'.le
    by_cases hlj : l = j
    · rw [hlj, abs_le]
      exact ⟨by linarith, hj'.le⟩
    exact (hr l hli hlj).le
  have hle := hC.two_coord_le hp hU hij hx hs
  rw [hyi, hyj] at hle
  linarith only [hle, hloss]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A family of lower bounds for the UMD constant of a finite supremum space of
positive dimension. The parameter trades the threshold for the total hitting
probability against the expected shortfall of the final common-sign split. -/
theorem sub_mul_exp_neg_add_log_le_beta_pi [Nonempty ι]
    (hp : 1 ≤ p) {t : ℝ} (ht : t ≤ 1) :
    ENNReal.ofReal (2 - t ^ 2 * exp (-t) +
      log (Fintype.card ι / (4 * (1 + (1 - t) * exp (-t) / 2)))) ≤
        beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  have hp₀ := zero_lt_one.trans_le hp
  rcases lt_or_ge (Fintype.card ι) 4 with hι | hι
  · -- In small dimensions either the threshold or the shortfall costs at least 1/11.
    let M := 1 + (1 - t) * exp (-t) / 2
    have hM : 1 ≤ M := le_add_of_nonneg_right (by have := sub_nonneg.mpr ht; positivity)
    have hloss : 1 / 11 ≤ log M + t ^ 2 * exp (-t) := by
      rcases le_or_gt t (1 / 2) with h | h
      · have hm : 9 / 8 ≤ M := by
          unfold M
          nlinarith [one_sub_le_exp_neg t]
        have hl := (one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)).trans
          (Real.log_le_log (by norm_num) hm)
        linarith [mul_nonneg (sq_nonneg t) (exp_pos (-t)).le]
      have he : 4 / 11 ≤ exp (-t) :=
        le_trans (by linarith [exp_neg_one_gt_d9]) (exp_le_exp.mpr (neg_le_neg ht))
      refine le_add_of_nonneg_of_le (log_nonneg hM) ?_
      exact le_trans (by norm_num) (mul_le_mul (by nlinarith : 1 / 4 ≤ t ^ 2) he
        (by norm_num) (sq_nonneg _))
    have hcard := Fintype.card_pos (α := ι)
    have hN : 0 < (Fintype.card ι : ℝ) / 4 := by positivity
    rw [div_mul_eq_div_div, log_div hN.ne' (zero_lt_one.trans_le hM).ne']
    by_cases h₁ : Fintype.card ι = 1
    · refine le_trans ?_ (one_le_beta (ENNReal.ofReal_pos.mpr hp₀).ne')
      rw [ENNReal.ofReal_le_one, h₁, Nat.cast_one, log_div one_ne_zero (by norm_num),
        log_one, log_four_eq]
      linarith [log_two_gt_d9]
    have hl := log_le_sub_one_of_pos hN
    by_cases h₂ : Fintype.card ι = 2
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (sqrt_two_le_beta_pi h₂.ge hp₀)
      rw [h₂, Nat.cast_ofNat] at hl ⊢
      refine le_trans (b := 2 - 1 / 11 + (2 / 4 - 1)) (by linarith) ?_
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h₃ : Fintype.card ι = 3 := by omega
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (abs_three_sub_four_div_card_le_beta_pi hp₀)
    norm_num [h₃] at hl ⊢
    linarith
  refine le_trans ?_ (((piOfRealLI 𝕜 ι).beta_le _).trans beta_real_le)
  refine le_beta_iff.mpr fun C hC ↦ ENNReal.ofReal_le_coe.mpr ?_
  have h₂ : 2 ≤ (C : ℝ) := by
    have hcard : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hι
    have h := ENNReal.ofReal_le_coe.mp
      ((abs_three_sub_four_div_card_le_beta_pi hp₀).trans hC.beta_le)
    have hdiv := (div_le_one (by linarith : 0 < (Fintype.card ι : ℝ))).mpr hcard
    linarith [le_abs_self (3 - 4 / (Fintype.card ι : ℝ))]
  by_contra! hlt
  rw [sub_add_eq_add_sub, lt_sub_iff_add_lt] at hlt
  obtain ⟨b, hb, hb'⟩ := exists_between hlt
  have hCb : (C : ℝ) < b := (le_add_of_nonneg_right (by positivity)).trans_lt hb
  linarith only [hb, hC.le_of_opposite_slopes hp ht (h₂.trans_lt hCb) hCb hb']

/-- For every positive dimension and every finite exponent at least one, the real
or complex supremum space has UMD constant at least `2 + log (N / (27 / 5))`.
Here `log` is the natural logarithm. -/
theorem two_add_log_div_le_beta_pi [Nonempty ι] (hp : 1 ≤ p) :
    ENNReal.ofReal (2 + log (Fintype.card ι / (27 / 5))) ≤
      beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Take the tangent at 2/5 and round the resulting denominator upwards.
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (sub_mul_exp_neg_add_log_le_beta_pi hp (by norm_num : (2 : ℝ) / 5 ≤ 1))
  let D := 4 * (1 + (1 - 2 / 5) * exp (-(2 / 5)) / 2)
  have hD : 0 < D := by unfold D; norm_num; positivity
  have he : exp (-(2 / 5)) ≤ 25 / 37 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)]
  have hlog := log_le_sub_one_of_pos (by positivity : 0 < D / (27 / 5))
  rw [log_div hD.ne' (by norm_num), div_div_eq_mul_div] at hlog
  rw [log_div hN.ne' (by norm_num), log_div hN.ne' hD.ne']
  unfold D at hlog ⊢
  linarith only [hlog, he]

end TauCeti.UMD
