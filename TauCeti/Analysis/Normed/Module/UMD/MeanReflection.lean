/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Analysis.Normed.Module.UMD.ScalarField
import TauCeti.Analysis.Normed.Module.UMD.SupNorm
import TauCeti.Analysis.RCLike.Pi

/-!
# Mean reflection tests for UMD constants

Reflecting a finite random vector about its mean leaves the initial value unchanged and
negates the single martingale difference. Hence a pointwise gain in norm under this
reflection gives a lower bound for the UMD constant at every positive finite exponent.
Zigzag concavity of `burkholderEnvelope` allows arbitrary atom weights, even for a bound
defined on cubes.

In a supremum product of `N > 0` spaces with nonzero seminorm, choose a unit vector
in each factor. A uniform law on scalar sign vectors gives the lower bound `|3 - 4 / N|`.
For `N ≤ 4`, give each single-coordinate flip mass `1/4` and the all-ones vector the
remaining mass. Reflection sends the flips to twice the coordinate vectors and the
all-ones vector to zero. This gives the lower bound `√N` for `p ≥ 2`. At exponent two
the bound is sharp for at most four inner product spaces with nonzero seminorm.

Unequal input norms in dimension two and conjugate phases on complex coordinates
give lower bounds also below exponent two. All tests use one scalar sign for the
entire vector.

## References

* A. Osękowski, *Sharp inequalities for martingales with values in ℓ∞ᴺ*,
  Electron. J. Probab. 18 (2013), paper 73, Theorem 1.4. The tests here give the
  small-dimension bounds directly, without coordinatewise signs.
-/

public noncomputable section

open Finset
open scoped ENNReal NNReal

namespace TauCeti.UMD

section Reflection

variable {𝕜 E α : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [Fintype α] {p : ℝ} {C : ℝ≥0}

/-- A cube bound controls the weighted power sum after reflection about the mean.
The weights may vanish and need not be dyadic. -/
theorem CubeBound.sum_norm_meanReflection_rpow_le (hC : CubeBound 𝕜 E (.ofReal p) C)
    (hp : 0 < p) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (x : α → E) :
    ∑ i, w i * ‖(2 : ℝ) • (∑ j, w j • x j) - x i‖ ^ p ≤
      (C : ℝ) ^ p * ∑ i, w i * ‖x i‖ ^ p := by
  let m := ∑ j, w j • x j
  have h := ((hC.zigzagConcave_burkholderEnvelope hp).concaveOn 0 ((2 : ℝ) • m)
    (by simp : ‖(-1 : 𝕜)‖ = 1)).le_map_sum (p := x) (fun i _ ↦ hw i) hw₁
      (fun i _ ↦ Set.mem_univ _)
  have hd := hC.burkholderEnvelope_nonpos_of_norm_eq_one hp m (norm_one (α := 𝕜))
  rw [one_smul] at hd
  simp only [zero_add, neg_one_smul, smul_eq_mul, ← sub_eq_add_neg] at h
  have hm : (2 : ℝ) • m - ∑ i, w i • x i = m := by rw [two_smul, add_sub_cancel_right]
  rw [hm] at h
  rw [← sub_nonpos, mul_sum, ← sum_sub_distrib]
  refine le_trans (sum_le_sum fun i _ ↦ ?_) (h.trans hd)
  rw [mul_left_comm ((C : ℝ) ^ p), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hC.le_burkholderEnvelope hp _ _) (hw i)

/-- If reflection about the mean gives a norm ratio of at least `b` on the support of
a finite law, then `b` bounds the UMD constant from below. One nonzero value must have
positive mass. -/
theorem le_beta_of_meanReflection (hp : 0 < p) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : ∑ i, w i = 1) (x : α → E) (hx : ∃ i, 0 < w i ∧ x i ≠ 0) {b : ℝ}
    (hb : ∀ i, 0 < w i → b * ‖x i‖ ≤ ‖(2 : ℝ) • (∑ j, w j • x j) - x i‖) :
    ENNReal.ofReal b ≤ beta 𝕜 E (.ofReal p) := by
  refine le_beta_iff.mpr fun C hC ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  have hb₀ : 0 ≤ b := C.coe_nonneg.trans hlt.le
  obtain ⟨i, hi, hxi⟩ := hx
  have hpos : 0 < ∑ j, w j * ‖x j‖ ^ p :=
    sum_pos' (fun j _ ↦ mul_nonneg (hw j) (by positivity))
      ⟨i, mem_univ i, mul_pos hi (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxi) _)⟩
  apply (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow C.coe_nonneg hlt hp) hpos).not_ge
  refine le_trans ?_ (hC.sum_norm_meanReflection_rpow_le hp w hw hw₁ x)
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rcases (hw j).eq_or_lt with hj | hj
  · simp [← hj]
  rw [mul_left_comm, ← Real.mul_rpow hb₀ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hb j hj) hp.le) hj.le

end Reflection

section SupNorm

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {p : ℝ}

variable {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NontrivialTopology (E i)]

/-- Give each single-coordinate sign flip mass `t` and leave the remaining mass on the
all-ones vector. The flipped atoms alone give this lower bound for the UMD constant
of a finite supremum product at every positive finite exponent. -/
theorem abs_three_sub_four_mul_mul_rpow_le_beta_pi (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t)
    (hm : Fintype.card ι * t ≤ 1) :
    ENNReal.ofReal (|3 - 4 * t| * (Fintype.card ι * t) ^ p⁻¹) ≤
      beta 𝕜 (∀ i, E i) (.ofReal p) := by
  classical
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_scalar (𝕜 := 𝕜) (ι := ι) (E := E)
  refine le_trans ?_ (((piOfRealLI 𝕜 ι).beta_le _).trans (beta_real_le.trans (T.beta_le _)))
  refine le_beta_iff.mpr fun C hC ↦ ENNReal.ofReal_le_coe.mpr ?_
  let w : Option ι → ℝ := fun a ↦ a.elim (1 - Fintype.card ι * t) (fun _ ↦ t)
  let x : Option ι → ι → ℝ := fun a j ↦ 1 - if a = some j then 2 else 0
  have hw (a : Option ι) : 0 ≤ w a := by
    cases a
    · exact sub_nonneg.mpr hm
    · exact ht
  have hw₁ : ∑ a, w a = 1 := by simp [Fintype.sum_option, w, nsmul_eq_mul]
  have hx (a : Option ι) : ‖x a‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_
    by_cases h : a = some j <;> norm_num [x, h]
  let m := (2 : ℝ) • ∑ a, w a • x a
  have hdiag (j : ι) : |3 - 4 * t| ≤ ‖m - x (some j)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    simp only [m, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Real.norm_eq_abs, x,
      smul_eq_mul, mul_sub, mul_one, sum_sub_distrib, hw₁, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    apply le_of_eq
    congr 1
    simp [w]
    ring
  refine (Real.rpow_le_rpow_iff (by positivity) C.coe_nonneg hp).mp ?_
  have hmass := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) ht
  rw [Real.mul_rpow (abs_nonneg _) (by positivity), Real.rpow_inv_rpow hmass hp.ne']
  calc
    _ = ∑ _ : ι, t * |3 - 4 * t| ^ p := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ ∑ a, w a * ‖m - x a‖ ^ p := by
      rw [Fintype.sum_option]
      refine le_add_of_nonneg_of_le (mul_nonneg (hw _) (by positivity)) ?_
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hdiag j) hp.le) ht
    _ ≤ _ := hC.sum_norm_meanReflection_rpow_le hp w hw hw₁ x
    _ ≤ _ := by
      refine mul_le_of_le_one_right (by positivity) (le_trans ?_ hw₁.le)
      exact sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hw a)
        (Real.rpow_le_one (norm_nonneg _) (hx a) hp.le)

/-- At every positive finite exponent, the UMD constant of a supremum product of `N > 0`
spaces with nonzero seminorm is at least `|3 - 4 / N|`. This bound is two when `N = 4`. -/
theorem abs_three_sub_four_div_card_le_beta_pi [Nonempty ι] (hp : 0 < p) :
    ENNReal.ofReal |3 - 4 / (Fintype.card ι : ℝ)| ≤ beta 𝕜 (∀ i, E i) (.ofReal p) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [mul_inv_cancel₀ hn, Real.one_rpow, mul_one, div_eq_mul_inv] using
    abs_three_sub_four_mul_mul_rpow_le_beta_pi (𝕜 := 𝕜) (E := E) hp (by positivity)
      (mul_inv_cancel₀ hn).le

/-- At every positive finite exponent, the UMD constant of a real or complex supremum space
of finite dimension at least two is at least `√2`. -/
theorem sqrt_two_le_beta_pi (hι : 2 ≤ Fintype.card ι) (hp : 0 < p) :
    ENNReal.ofReal (Real.sqrt 2) ≤ beta 𝕜 (ι → 𝕜) (.ofReal p) := by
  obtain ⟨T⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
    (ι := Fin 2) (ι' := ι) (by simpa using hι)
  refine le_trans ?_ (((piOfRealLI 𝕜 ι).comp T).beta_le _ |>.trans beta_real_le)
  let s := Real.sqrt 2
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- These masses make reflection multiply both norms by √2 despite their different initial values.
  let w : Fin 2 → ℝ := ![(2 + s) / 4, (2 - s) / 4]
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![-(1 + s), 1 + s]]
  have hw (i : Fin 2) : 0 ≤ w i := by
    fin_cases i <;> simp [w] <;> nlinarith
  have hw₁ : ∑ i, w i = 1 := by simp [Fin.sum_univ_two, w]; ring
  have hx : x 0 ≠ 0 := by
    intro h
    simpa [x] using congrFun h 0
  have hm : (2 : ℝ) • (∑ j, w j • x j) = ![1, 1 + s] := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two, w, x] <;> nlinarith
  have hw₀ : 0 < w 0 := by
    simp only [w, Matrix.cons_val_zero]
    positivity
  refine le_beta_of_meanReflection hp w hw hw₁ x ⟨0, hw₀, hx⟩ fun i _ ↦ ?_
  rw [hm]
  fin_cases i
  · have h : ‖x 0‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro j
      fin_cases j <;> norm_num [x]
    refine (mul_le_mul_of_nonneg_left h hs.le).trans (le_trans ?_ (norm_le_pi_norm _ 1))
    simp [x, Real.norm_eq_abs, abs_of_pos hs]
  · have h : ‖x 1‖ ≤ 1 + s := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      fin_cases j <;> simp [x, Real.norm_eq_abs, abs_le] <;> grind
    refine (mul_le_mul_of_nonneg_left h hs.le).trans (le_trans ?_ (norm_le_pi_norm _ 0))
    simp only [Pi.sub_apply, x, Matrix.cons_val_zero, Real.norm_eq_abs]
    exact le_trans (by nlinarith : s * (1 + s) ≤ 1 - -(1 + s)) (le_abs_self _)

/-- At finite exponents at least two, the UMD constant of a supremum product of at
most four spaces with nonzero seminorm is at least the square root of the number of factors. -/
theorem sqrt_card_le_beta_pi (hι : Fintype.card ι ≤ 4) (hp : 2 ≤ p) :
    ENNReal.ofReal (Real.sqrt (Fintype.card ι)) ≤ beta 𝕜 (∀ i, E i) (.ofReal p) := by
  have hp₀ : 0 < p := by linarith
  have hm : (Fintype.card ι : ℝ) * (1 / 4) ≤ 1 := by
    linarith [show (Fintype.card ι : ℝ) ≤ 4 by exact_mod_cast hι]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (abs_three_sub_four_mul_mul_rpow_le_beta_pi hp₀ (by norm_num) hm)
  have hpow : p⁻¹ ≤ 1 / 2 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp
  have h := Real.rpow_le_rpow_of_exponent_ge' (by positivity) hm (by positivity) hpow
  have hs : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    (by norm_num)
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
    Real.sqrt_one, hs] at h
  norm_num at h ⊢
  linarith

/-- The exponent-two UMD constant of a supremum product of at most four real or complex
inner product spaces with nonzero seminorm is the square root of the number of factors. -/
@[simp] theorem beta_pi_two_eq_sqrt_card {E : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace 𝕜 (E i)] [∀ i, NontrivialTopology (E i)] (hι : Fintype.card ι ≤ 4) :
    beta 𝕜 (∀ i, E i) 2 = ENNReal.ofReal (Real.sqrt (Fintype.card ι)) := by
  refine le_antisymm beta_pi_two_le_sqrt_card ?_
  simpa using sqrt_card_le_beta_pi (𝕜 := 𝕜) (E := E) hι (le_refl (2 : ℝ))

end SupNorm

section Complex

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

-- Each atom changes just one entry of the all-ones vector. Pairing conjugate phases
-- at that entry gives a real mean, constant across all coordinates.
private theorem twice_mean_phaseVectors [DecidableEq ι] (z : Bool → ℂ)
    (hz : z true + z false = 2 - Fintype.card ι) (j : ι) :
    (2 : ℝ) • (∑ a : ι × Bool, (Fintype.card (ι × Bool) : ℝ)⁻¹ •
      (if a.1 = j then z a.2 else 1)) = 1 := by
  have : Nonempty ι := ⟨j⟩
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum (b : Bool) : ∑ i : ι, (if i = j then z b else 1) =
      Fintype.card ι + (z b - 1) := by
    rw [Finset.sum_ite_eq_card_nsmul_add]
    simp [Finset.filter_eq', nsmul_eq_mul]
  have htotal : ∑ a : ι × Bool, (if a.1 = j then z a.2 else 1) = Fintype.card ι := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool, hsum, hsum]
    linear_combination hz
  rw [← Finset.smul_sum, htotal]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_ofNat]
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- On a complex supremum space with at most four coordinates, even real signs give
a lower bound of the square root of the dimension at every positive finite exponent.
The scalar field of the transform may in particular be either ℝ or ℂ. -/
theorem sqrt_card_le_beta_pi_complex {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (hι : Fintype.card ι ≤ 4) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (Real.sqrt (Fintype.card ι)) ≤ beta 𝕜 (ι → ℂ) (.ofReal p) := by
  classical
  by_cases hi : IsEmpty ι
  · simp
  have : Nonempty ι := not_isEmpty_iff.mp hi
  let t : ℝ := 1 - Fintype.card ι / 2
  have ht : ‖t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    unfold t
    have hn : (Fintype.card ι : ℝ) ≤ 4 := by exact_mod_cast hι
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  let u := (t : ℂ) + Complex.I * Real.sqrt (1 - t ^ 2)
  let z : Bool → ℂ := fun b ↦ if b then u else conj u
  have hu : ‖u‖ = 1 := by
    simp only [u, Complex.norm_def, Complex.normSq_ofReal_add_I_mul_sqrt_one_sub ht,
      Real.sqrt_one]
  have hz (b : Bool) : ‖z b‖ = 1 := by cases b <;> simp [z, hu]
  have hre (b : Bool) : (z b).re = t := by cases b <;> simp [z, u]
  have hsum : z true + z false = 2 - Fintype.card ι := by
    simp only [z, ↓reduceIte, Bool.false_eq_true, Complex.add_conj]
    simp [u, t]
    ring
  let x : ι × Bool → ι → ℂ := fun a j ↦ if a.1 = j then z a.2 else 1
  have hx (a : ι × Bool) : ‖x a‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_)
      (le_trans ?_ (norm_le_pi_norm (x a) a.1))
    · simp [x, apply_ite norm, hz]
    · simp [x, hz]
  let w := (Fintype.card (ι × Bool) : ℝ)⁻¹
  have hcard : 0 < (Fintype.card (ι × Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw : 0 < w := inv_pos.mpr hcard
  have hw₁ : ∑ _ : ι × Bool, w = 1 :=
    Finset.sum_inv_card_eq_one (s := Finset.univ (α := ι × Bool)) (K := ℝ) hcard.ne'
  let i := Classical.arbitrary ι
  refine le_beta_of_meanReflection hp (fun _ ↦ w) (fun _ ↦ hw.le) hw₁ x
    ⟨(i, true), hw, norm_ne_zero_iff.mp (by rw [hx]; norm_num)⟩ fun a _ ↦ ?_
  refine le_trans ?_ (norm_le_pi_norm _ a.1)
  rw [hx, mul_one]
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, x, w,
    twice_mean_phaseVectors z hsum, ite_true]
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _),
    Complex.norm_sub_one_sq_eq_of_norm_eq_one (hz _), hre]
  rw [show 2 * (1 - t) = (Fintype.card ι : ℝ) by unfold t; ring]

end Complex

end TauCeti.UMD
