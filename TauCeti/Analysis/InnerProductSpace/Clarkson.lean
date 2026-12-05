/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.MeanInequalities.Pow
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise Clarkson inequalities

For `2 ≤ q` and vectors `a`, `b` of a normed group whose norm satisfies the parallelogram
identity (`InnerProductSpaceable`), in particular of any real or complex inner product space,

`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)`.

At `q = 2` this is the parallelogram identity, read as an inequality. For larger `q` it follows
from the parallelogram identity, superadditivity of `t ↦ t ^ (q / 2)` on `[0, ∞)`, and the power
mean inequality `(s + t) ^ r ≤ 2 ^ (r - 1) * (s ^ r + t ^ r)`. Integrating it gives Clarkson's
inequality for `Lᵖ` spaces, `2 ≤ p < ∞`, and with it their uniform convexity.

For `0 ≤ q ≤ 2`, the parallelogram identity together with concavity and subadditivity of
`t ↦ t ^ (q / 2)` gives instead the upper bound
`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ q + ‖b‖ ^ q)`.

For complex scalars and Hölder conjugates `1 < p ≤ 2` and `q`, the second inequality
`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ p + ‖b‖ ^ p) ^ (q - 1)` feeds the scalar `Lᵖ` bound.
Unlike Clarkson's original proof, this argument uses three-lines interpolation with
`TauCeti.powSign`, the triangle and parallelogram bounds at the endpoints, and duality.

## Main statements

* `TauCeti.norm_add_rpow_add_norm_sub_rpow_le`: the pointwise Clarkson inequality for `2 ≤ q`.
* `TauCeti.norm_add_rpow_add_norm_sub_rpow_le_two_mul`: the pointwise Clarkson inequality for
  `q ≤ 2`.
* `Complex.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate`: the pointwise second
  Clarkson inequality for complex scalars.

## References

* J. A. Clarkson, *Uniformly convex spaces*, Trans. Amer. Math. Soc. 40 (1936), 396–414.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 4.10.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpaceable E]

/-- `x ^ q = (x ^ 2) ^ (q / 2)` for `0 ≤ x`, the form in which the parallelogram identity enters
both pointwise Clarkson inequalities. -/
private theorem rpow_eq_sq_rpow_div_two {x : ℝ} (hx : 0 ≤ x) (q : ℝ) :
    x ^ q = (x ^ 2) ^ (q / 2) := by
  rw [Real.rpow_div_two_eq_sqrt _ (sq_nonneg x), Real.sqrt_sq hx]

/-- The parallelogram identity with squared norms. -/
private theorem norm_add_sq_add_norm_sub_sq (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simpa only [sq] using InnerProductSpaceable.parallelogram_identity a b

/-- **The pointwise Clarkson inequality.** For `2 ≤ q` and vectors `a`, `b` of a normed group
satisfying the parallelogram identity,
`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le {q : ℝ} (hq : 2 ≤ q) (a b : E) :
    ‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hr : 1 ≤ q / 2 := by linarith
  have hsq (x : E) := rpow_eq_sq_rpow_div_two (norm_nonneg x) q
  have hpar := norm_add_sq_add_norm_sub_sq a b
  calc ‖a + b‖ ^ q + ‖a - b‖ ^ q
      = (‖a + b‖ ^ 2) ^ (q / 2) + (‖a - b‖ ^ 2) ^ (q / 2) := by rw [hsq, hsq]
    _ ≤ (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) ^ (q / 2) :=
      Real.add_rpow_le_rpow_add (by positivity) (by positivity) hr
    _ = 2 ^ (q / 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (q / 2) := by
      rw [hpar, Real.mul_rpow zero_le_two (by positivity)]
    _ ≤ 2 ^ (q / 2) * (2 ^ (q / 2 - 1) * ((‖a‖ ^ 2) ^ (q / 2) + (‖b‖ ^ 2) ^ (q / 2))) := by
      gcongr
      exact Real.rpow_add_le_mul_rpow_add_rpow (by positivity) (by positivity) hr
    _ = 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hsq a, hsq b]
      ring_nf

/-- **The pointwise Clarkson inequality for `q ≤ 2`.** For `0 ≤ q ≤ 2` and vectors `a`, `b` of a
normed group satisfying the parallelogram identity,
`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ q + ‖b‖ ^ q)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le_two_mul {q : ℝ} (hq₀ : 0 ≤ q) (hq : q ≤ 2)
    (a b : E) : ‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hs₀ : 0 ≤ q / 2 := by linarith
  have hs₁ : q / 2 ≤ 1 := by linarith
  have hsq (x : E) := rpow_eq_sq_rpow_div_two (norm_nonneg x) q
  have hpar := norm_add_sq_add_norm_sub_sq a b
  -- Concavity of `t ↦ t ^ (q / 2)` at the midpoint of `‖a + b‖ ^ 2` and `‖a - b‖ ^ 2`.
  have hmid : 1 / 2 * (‖a + b‖ ^ 2) ^ (q / 2) + 1 / 2 * (‖a - b‖ ^ 2) ^ (q / 2) ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (q / 2) := by
    have h := (Real.concaveOn_rpow hs₀ hs₁).2 (Set.mem_Ici.2 (sq_nonneg ‖a + b‖))
      (Set.mem_Ici.2 (sq_nonneg ‖a - b‖)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : 1 / 2 * ‖a + b‖ ^ 2 + 1 / 2 * ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      linear_combination (1 / 2 : ℝ) * hpar
    simpa only [smul_eq_mul, hm] using h
  calc ‖a + b‖ ^ q + ‖a - b‖ ^ q
      = 2 * (1 / 2 * (‖a + b‖ ^ 2) ^ (q / 2) + 1 / 2 * (‖a - b‖ ^ 2) ^ (q / 2)) := by
        rw [hsq, hsq]; ring
    _ ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (q / 2) := by gcongr
    _ ≤ 2 * ((‖a‖ ^ 2) ^ (q / 2) + (‖b‖ ^ 2) ^ (q / 2)) := by
        gcongr
        exact Real.rpow_add_le_add_rpow (sq_nonneg _) (sq_nonneg _) hs₀ hs₁
    _ = 2 * (‖a‖ ^ q + ‖b‖ ^ q) := by rw [hsq a, hsq b]

private theorem norm_hadamard_pairing_sq_le (a b c d : ℂ) :
    ‖(a + b) * c + (a - b) * d‖ ^ 2 ≤
      2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2)) := by
  calc
    _ ≤ (‖a + b‖ * ‖c‖ + ‖a - b‖ * ‖d‖) ^ 2 := by
      simpa only [norm_mul] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((a + b) * c) ((a - b) * d)) 2
    _ ≤ (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
      nlinarith only [sq_nonneg (‖a + b‖ * ‖d‖ - ‖a - b‖ * ‖c‖)]
    _ = _ := by rw [parallelogram_law_with_norm (𝕜 := ℂ)]; ring

private theorem clarkson_interp_bound {p q S : ℝ} (hpq : p.HolderConjugate q) (hS : 0 ≤ S) :
    S ^ (1 - 2 * q⁻¹) * ((2 * S) ^ (1 / 2 : ℝ)) ^ (2 * q⁻¹) = 2 ^ q⁻¹ * S ^ p⁻¹ := by
  have hhalf : (1 / 2 : ℝ) * (2 * q⁻¹) = q⁻¹ := by ring
  have hexp : 1 - 2 * q⁻¹ + q⁻¹ = p⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  rw [← Real.rpow_mul (mul_nonneg zero_le_two hS), hhalf, Real.mul_rpow zero_le_two hS]
  rw [mul_left_comm, ← Real.rpow_add' hS (hexp.trans_ne hpq.inv_pos.ne'), hexp]

open Complex HadamardThreeLines in
private theorem norm_hadamard_pairing_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp : p ≤ 2) (a b c d : ℂ) :
    ‖(a + b) * c + (a - b) * d‖ ≤
      2 ^ q⁻¹ * ((‖a‖ ^ p + ‖b‖ ^ p) * (‖c‖ ^ p + ‖d‖ ^ p)) ^ p⁻¹ := by
  -- Twist each coefficient along the strip using the same profile as Riesz–Thorin.
  let F (x z : ℂ) := powSign ((p : ℂ) * (1 - z / 2)) x
  let G (z : ℂ) := (F a z + F b z) * F c z + (F a z - F b z) * F d z
  let S := (‖a‖ ^ p + ‖b‖ ^ p) * (‖c‖ ^ p + ‖d‖ ^ p)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hinv : (2 : ℝ)⁻¹ ≤ p⁻¹ := (inv_le_inv₀ (by norm_num) hpq.pos).2 hp
  have hθ : 0 ≤ 2 * q⁻¹ ∧ 2 * q⁻¹ ≤ 1 :=
    ⟨mul_nonneg zero_le_two hpq.symm.inv_pos.le, by linarith [hpq.inv_add_inv_eq_one]⟩
  have hF (x z : ℂ) : ‖F x z‖ ≤ ‖x‖ ^ (p * (1 - z.re / 2)) := by
    simpa [F, Complex.mul_re, Complex.div_ofNat_re, Complex.sub_re] using
      norm_powSign_le ((p : ℂ) * (1 - z / 2)) x
  have hT (z : ℂ) : ‖G z‖ ≤ (‖F a z‖ + ‖F b z‖) * (‖F c z‖ + ‖F d z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    gcongr <;> first | exact norm_add_le .. | exact norm_sub_le ..
  have hB : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
    let B (x : ℂ) := (max 1 ‖x‖) ^ p
    use (B a + B b) * (B c + B d)
    rintro _ ⟨z, hz, rfl⟩
    have hb (x : ℂ) : ‖F x z‖ ≤ B x := by
      apply (hF x z).trans
      refine (Real.rpow_le_rpow (norm_nonneg _) (le_max_right 1 _)
        (mul_nonneg hpq.pos.le (by linarith [hz.2]))).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le (le_max_left ..) (by nlinarith [hz.1, hpq.pos])
    exact (hT z).trans (by gcongr <;> apply hb)
  -- The left boundary uses the triangle inequality; the right uses the parallelogram law.
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖G z‖ ≤ S := by
    have hb (x : ℂ) : ‖F x z‖ ≤ ‖x‖ ^ p := by simpa [hz] using hF x z
    exact (hT z).trans (by dsimp only [S]; gcongr <;> apply hb)
  have h₁ (z : ℂ) (hz : z.re = 1) : ‖G z‖ ≤ (2 * S) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ((norm_hadamard_pairing_sq_le ..).trans ?_)
    have he (x : ℂ) : ‖F x z‖ ^ 2 ≤ ‖x‖ ^ p := calc
      _ ≤ (‖x‖ ^ (p * (1 - z.re / 2))) ^ 2 := by gcongr; exact hF x z
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hz]; congr 1; ring
    dsimp only [S]
    gcongr <;> apply he
  -- At the interpolation point the profile recovers the original coefficients.
  have hval (x : ℂ) : F x ((2 * q⁻¹ : ℝ) : ℂ) = x := by
    have he : p * (1 - 2 * q⁻¹ / 2) = 1 := by
      rw [mul_comm 2, mul_div_cancel_right₀ _ two_ne_zero, hpq.symm.one_sub_inv]
      exact mul_inv_cancel₀ hpq.pos.ne'
    have hc : (p : ℂ) * (1 - ↑((2 * q⁻¹ : ℝ)) / 2) = 1 := by exact_mod_cast he
    exact (congrArg (fun w ↦ powSign w x) hc).trans (powSign_one x)
  have hG : Differentiable ℂ G := by simp only [G, F, powSign_def]; fun_prop
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' G
    (z := ((2 * q⁻¹ : ℝ) : ℂ)) (by simpa [verticalClosedStrip] using hθ) hG.diffContOnCl hB h₀ h₁
  simpa only [G, hval, ofReal_re, clarkson_interp_bound hpq hS] using hi

/-- The pointwise second Clarkson inequality for complex scalars with Hölder conjugate
exponents `p` and `q` and `p ≤ 2`. -/
theorem _root_.Complex.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp : p ≤ 2) (a b : ℂ) :
    ‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ p + ‖b‖ ^ p) ^ (q - 1) := by
  let w (u : ℂ) := (starRingEnd ℂ u) * (‖u‖ ^ (q - 2) : ℝ)
  have hmul (u : ℂ) : u * w u = (‖u‖ ^ q : ℝ) := by
    dsimp only [w]
    rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg u) (by simpa using hpq.symm.pos.ne')]
    congr 2; ring
  have hn (u : ℂ) : ‖w u‖ ^ p = ‖u‖ ^ q := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
    nth_rw 1 [← Real.rpow_one ‖u‖]
    have hexp : 1 + (q - 2) = q - 1 := by ring
    rw [← Real.rpow_add' (norm_nonneg u) (by linarith [hpq.symm.lt]),
      ← Real.rpow_mul (norm_nonneg u), hexp, hpq.symm.sub_one_mul_conj]
  let W := ‖a + b‖ ^ q + ‖a - b‖ ^ q
  let A := ‖a‖ ^ p + ‖b‖ ^ p
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h : W ≤ 2 ^ q⁻¹ * (A * W) ^ p⁻¹ := by
    dsimp only [W] at hW
    simpa only [hmul, hn, ← Complex.ofReal_add, Complex.norm_of_nonneg hW] using
      norm_hadamard_pairing_le hpq hp a b (w (a + b)) (w (a - b))
  rcases hW.eq_or_lt with h₀ | h₀
  · exact h₀.symm.le.trans (by positivity : 0 ≤ 2 * A ^ (q - 1))
  rw [Real.mul_rpow hA hW, ← mul_assoc] at h
  have he : q⁻¹ + p⁻¹ = 1 := by linarith [hpq.inv_add_inv_eq_one]
  have hsplit : W ^ q⁻¹ * W ^ p⁻¹ = W := by
    rw [← Real.rpow_add' hW (by rw [he]; norm_num), he, Real.rpow_one]
  have hc := le_of_mul_le_mul_right (hsplit.le.trans h) (Real.rpow_pos_of_pos h₀ p⁻¹)
  have hexp : p⁻¹ * q = q - 1 := by
    rw [mul_comm, ← div_eq_mul_inv, hpq.symm.div_conj_eq_sub_one]
  have hAq : (A ^ p⁻¹) ^ q = A ^ (q - 1) := by rw [← Real.rpow_mul hA, hexp]
  rw [← hAq]
  exact (Real.rpow_inv_le_mul_iff hW zero_le_two (Real.rpow_nonneg hA _) hpq.symm.pos).mp hc

end TauCeti
