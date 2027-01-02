/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.RCLike.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A two-step lower bound for three supremum coordinates

For real signs on three real coordinates the UMD constant is strictly greater than
√3 at every exponent in `[1, 2)`. The test uses a single sign for all the coordinates
at each step, first negative and then positive.

Start the input and output at the constant vector `1/2`. With mass `3/10` each, the
input moves to one of the three coordinate vectors, and with mass `1/10` to the
constant vector `2`. On a coordinate branch, split the other two coordinates into
opposite signs. On the constant branch, end at the constant vector `3` with probability
`1/2`, flipping one entry to `-3` with probability `1/6` each. The terminal input and
output norms thus have joint law `(1, 2)`, `(3, 0)`, `(3, 6)` with masses `9/10`,
`1/20`, `1/20`. Zigzag concavity implements these splits for arbitrary atom masses.

## References

* A. Osękowski, *Sharp inequalities for martingales with values in ℓ∞ᴺ*,
  Electron. J. Probab. 18 (2013), paper 73, Theorem 1.4 (small-dimensional lower bound).
-/

public noncomputable section

open Finset Real
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {p : ℝ} {C : ℝ≥0}

private theorem coordinate_branch (hC : CubeBound ℝ (Fin 3 → ℝ) (.ofReal p) C)
    (hp : 0 < p) (i : Fin 3) :
    2 ^ p - (C : ℝ) ^ p ≤
      burkholderEnvelope ℝ p C (Pi.single i 1) (1 - Pi.single i 1 : Fin 3 → ℝ) := by
  let e : Fin 3 → ℝ := Pi.single i 1
  let z : Fin 3 → ℝ := Pi.single (i + 1) 1 - Pi.single (i + 2) 1
  have h (v : Fin 3 → ℝ) (hv : v = z ∨ v = -z) :
      2 ^ p - (C : ℝ) ^ p ≤ burkholderEnvelope ℝ p C (e + v) (1 - e + v) := by
    have hx : ‖e + v‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
      rcases hv with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        norm_num [e, z, Pi.single_apply]
    have hy : 2 ≤ ‖1 - e + v‖ := by
      rcases hv with rfl | rfl
      · refine le_trans ?_ (norm_le_pi_norm _ (i + 1))
        fin_cases i <;> norm_num [e, z, Pi.single_apply]
      · refine le_trans ?_ (norm_le_pi_norm _ (i + 2))
        fin_cases i <;> norm_num [e, z, Pi.single_apply]
    refine le_trans ?_ (hC.le_burkholderEnvelope hp _ _)
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hx hp.le
    rw [Real.one_rpow] at hpow
    exact sub_le_sub (Real.rpow_le_rpow (by norm_num) hy hp.le)
      (mul_le_of_le_one_right (by positivity) hpow)
  have hc := ((hC.zigzagConcave_burkholderEnvelope hp).concaveOn e (1 - e)
    (norm_one (α := ℝ))).2 (Set.mem_univ z) (Set.mem_univ (-z))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [one_smul, smul_neg, add_neg_cancel, add_zero, smul_eq_mul] at hc
  exact le_trans (by linarith only [h z (.inl rfl), h (-z) (.inr rfl)]) hc

private theorem constant_branch (hC : CubeBound ℝ (Fin 3 → ℝ) (.ofReal p) C)
    (hp : 0 < p) :
    6 ^ p / 2 - (C : ℝ) ^ p * 3 ^ p ≤
      burkholderEnvelope ℝ p C (fun _ : Fin 3 ↦ (2 : ℝ)) (fun _ ↦ -1) := by
  let q : Fin 3 → ℝ := fun _ ↦ 3
  let x : Fin 3 → Fin 3 → ℝ := fun i j ↦ 3 - if i = j then 6 else 0
  have hm : (1 / 2 : ℝ) • q + ∑ i, (1 / 6 : ℝ) • x i = fun _ ↦ 2 := by
    ext j
    norm_num [Finset.sum_apply, q, x, mul_sub, mul_ite, sum_sub_distrib]
  have hc := ((hC.zigzagConcave_burkholderEnvelope hp).concaveOn 0 (fun _ ↦ -3)
    (norm_one (α := ℝ))).map_add_sum_le (t := univ) (p := x) (q := q)
      (w := fun _ ↦ 1 / 6) (v := 1 / 2) (by intros; norm_num) (by norm_num)
      (fun _ _ ↦ Set.mem_univ _) (by norm_num) (Set.mem_univ _)
  have hy : (fun _ : Fin 3 ↦ (-3 : ℝ)) + (fun _ ↦ 2) = fun _ ↦ -1 := by ext; norm_num
  simp only [hm, zero_add, one_smul, hy, smul_eq_mul] at hc
  have hq : 0 - (C : ℝ) ^ p * 3 ^ p ≤ burkholderEnvelope ℝ p C q ((fun _ ↦ -3) + q) := by
    refine le_trans ?_ (hC.le_burkholderEnvelope hp _ _)
    apply sub_le_sub (by positivity)
    norm_num [q]
  have hx (i) : 6 ^ p - (C : ℝ) ^ p * 3 ^ p ≤
      burkholderEnvelope ℝ p C (x i) ((fun _ ↦ -3) + x i) := by
    refine le_trans ?_ (hC.le_burkholderEnvelope hp _ _)
    apply sub_le_sub
    · apply Real.rpow_le_rpow (by norm_num) _ hp.le
      exact le_trans (by norm_num [x]) (norm_le_pi_norm _ i)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
      refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).2 fun j ↦ ?_
      unfold x
      split <;> norm_num
  have hs := sum_le_sum (s := univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (hx i) (by norm_num : (0 : ℝ) ≤ 1 / 6)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith only [hc, hq, hs]

-- The first split has negative sign, so the two vectors add up to the constant one.
private theorem two_step_moment_le (hC : CubeBound ℝ (Fin 3 → ℝ) (.ofReal p) C)
    (hp : 0 < p) :
    2 ^ p * (9 + 3 ^ p / 2) ≤ (C : ℝ) ^ p * (9 + 3 ^ p) := by
  let q : Fin 3 → ℝ := fun _ ↦ 2
  let x : Fin 3 → Fin 3 → ℝ := fun i ↦ Pi.single i 1
  let m : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hm : (1 / 10 : ℝ) • q + ∑ i, (3 / 10 : ℝ) • x i = m := by
    ext j
    norm_num [sum_apply, q, x, m, Pi.single_apply, mul_ite]
  have hc := ((hC.zigzagConcave_burkholderEnvelope hp).concaveOn 0 1
    (by simp : ‖(-1 : ℝ)‖ = 1)).map_add_sum_le (t := univ) (p := x) (q := q)
      (w := fun _ ↦ 3 / 10) (v := 1 / 10) (by intros; norm_num) (by norm_num)
      (fun _ _ ↦ Set.mem_univ _) (by norm_num) (Set.mem_univ _)
  have he : 1 - m = m := by ext; norm_num [m]
  have hq : 1 - q = fun _ ↦ -1 := by ext; norm_num [q]
  simp only [hm, zero_add, neg_one_smul, ← sub_eq_add_neg, he, hq, smul_eq_mul] at hc
  have hd := hC.burkholderEnvelope_nonpos_of_norm_eq_one hp m (norm_one (α := ℝ))
  rw [one_smul] at hd
  have hsum := hc.trans hd
  have hs := sum_le_sum (s := univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (coordinate_branch hC hp i) (by norm_num : (0 : ℝ) ≤ 3 / 10)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have h₆ : (6 : ℝ) ^ p = 2 ^ p * 3 ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  linarith only [hsum, hs, constant_branch hC hp, h₆]

-- After dividing by 2^p the ratio of the two moments is concave up to p = 2.
private theorem concaveOn_moment_ratio :
    ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun t : ℝ ↦ ((9 : ℝ) + 3 ^ t / 2) / (9 + 3 ^ t)) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (9 + 3 ^ s / 2) / (9 + 3 ^ s))
      (-(9 / 2 * log 3) * (3 ^ t / (9 + 3 ^ t) ^ 2)) t := by
    have h := (hasDerivAt_id' t).const_rpow (by norm_num : (0 : ℝ) < 3)
    convert ((h.div_const 2).const_add 9).div (h.const_add 9) (by positivity) using 1
    ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) ?_
  intro s _ t ht hst
  rw [(hd s).deriv, (hd t).deriv]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  have hst' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hst
  have ht' : (3 : ℝ) ^ t ≤ 9 := by
    have ht₂ : t ≤ 2 := (interior_subset ht).2
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ht₂).trans
      (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hprod : 3 ^ s * 3 ^ t ≤ (81 : ℝ) := by
    exact (mul_le_mul (hst'.trans ht') ht' (by positivity) (by norm_num)).trans (by norm_num)
  linarith only [mul_nonneg (sub_nonneg.mpr hst') (sub_nonneg.mpr hprod)]

private theorem sqrt_three_div_two_rpow_lt (hp : 1 ≤ p) (hp₂ : p < 2) :
    (√3 / 2) ^ p < (9 + 3 ^ p / 2) / (9 + 3 ^ p) := by
  have ha := sub_pos.mpr hp₂
  have hb := sub_nonneg.mpr hp
  have hab : 2 - p + (p - 1) = 1 := by ring
  have hl := (convexOn_rpow_left (by positivity : 0 < √3 / 2)).2
    (Set.mem_univ 1) (Set.mem_univ 2) ha.le hb hab
  have hu := concaveOn_moment_ratio.2 (Set.left_mem_Icc.mpr (by norm_num))
    (Set.right_mem_Icc.mpr (by norm_num)) ha.le hb hab
  have he : (2 - p) * 1 + (p - 1) * 2 = p := by ring
  simp only [smul_eq_mul, he] at hl hu
  norm_num [div_pow, Real.sq_sqrt] at hl hu
  have h : √3 / 2 < 7 / 8 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [hl, hu, mul_lt_mul_of_pos_left h ha]

/-- At every exponent in `[1, 2)`, the UMD constant of a finite supremum product of at
least three copies of a space with nonzero seminorm strictly exceeds √3. -/
theorem sqrt_three_lt_beta_pi_of_lt_two {𝕜 E ι : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NontrivialTopology E] [Fintype ι]
    (hι : 3 ≤ Fintype.card ι) (hp : 1 ≤ p) (hp₂ : p < 2) :
    ENNReal.ofReal (√3) < beta 𝕜 (ι → E) (.ofReal p) := by
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
    (ι := Fin 3) (ι' := ι) (by simpa using hι)
  obtain ⟨J⟩ := nonempty_linearIsometry_pi_scalar (𝕜 := 𝕜) (E := fun _ ↦ E) (ι := ι)
  refine lt_of_lt_of_le ?_ (((piOfRealLI 𝕜 ι).comp T).beta_le _ |>.trans
    (beta_real_le.trans (J.beta_le _)))
  by_contra! h
  let C : ℝ≥0 := ⟨√3, by positivity⟩
  have hC : CubeBound ℝ (Fin 3 → ℝ) (.ofReal p) C := by
    rw [cubeBound_iff_beta_le, ← ENNReal.ofReal_coe_nnreal]
    exact h
  have hm := two_step_moment_le hC (zero_lt_one.trans_le hp)
  have hl := sqrt_three_div_two_rpow_lt hp hp₂
  rw [Real.div_rpow (by positivity) (by norm_num), div_lt_div_iff₀ (by positivity)
    (by positivity), mul_comm _ ((2 : ℝ) ^ p)] at hl
  exact hl.not_ge hm

end TauCeti.UMD
