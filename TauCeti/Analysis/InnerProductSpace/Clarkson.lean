/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Hadamard

/-!
# The pointwise Clarkson inequality

For `2 ≤ q` and vectors `a`, `b` of a normed group whose norm satisfies the parallelogram
identity (`InnerProductSpaceable`), in particular of any real or complex inner product space,

`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)`.

At `q = 2` this is the parallelogram identity, read as an inequality. For larger `q` it follows
from the parallelogram identity, superadditivity of `t ↦ t ^ (q / 2)` on `[0, ∞)`, and the power
mean inequality `(s + t) ^ r ≤ 2 ^ (r - 1) * (s ^ r + t ^ r)`. Integrating it gives Clarkson's
inequality for `Lᵖ` spaces, `2 ≤ p < ∞`, and with it their uniform convexity.

## Main statements

* `TauCeti.norm_add_rpow_add_norm_sub_rpow_le`: the pointwise Clarkson inequality.

## References

* J. A. Clarkson, *Uniformly convex spaces*, Trans. Amer. Math. Soc. 40 (1936), 396–414.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 4.10.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpaceable E]

/-- **The pointwise Clarkson inequality.** For `2 ≤ q` and vectors `a`, `b` of a normed group
satisfying the parallelogram identity,
`‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le {q : ℝ} (hq : 2 ≤ q) (a b : E) :
    ‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
  have hr : 1 ≤ q / 2 := by linarith
  have hsq (x : E) : ‖x‖ ^ q = (‖x‖ ^ 2) ^ (q / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  -- The power mean inequality for `t ↦ t ^ (q / 2)`, lifted from `ℝ≥0`.
  have hmean (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (s + t) ^ (q / 2) ≤ 2 ^ (q / 2 - 1) * (s ^ (q / 2) + t ^ (q / 2)) := by
    lift s to NNReal using hs
    lift t to NNReal using ht
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow s t hr
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simpa only [sq] using InnerProductSpaceable.parallelogram_identity a b
  calc ‖a + b‖ ^ q + ‖a - b‖ ^ q
      = (‖a + b‖ ^ 2) ^ (q / 2) + (‖a - b‖ ^ 2) ^ (q / 2) := by rw [hsq, hsq]
    _ ≤ (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) ^ (q / 2) :=
      Real.add_rpow_le_rpow_add (by positivity) (by positivity) hr
    _ = 2 ^ (q / 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (q / 2) := by
      rw [hpar, Real.mul_rpow zero_le_two (by positivity)]
    _ ≤ 2 ^ (q / 2) * (2 ^ (q / 2 - 1) * ((‖a‖ ^ 2) ^ (q / 2) + (‖b‖ ^ 2) ^ (q / 2))) := by
      gcongr
      exact hmean _ _ (by positivity) (by positivity)
    _ = 2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) := by
      rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hsq a, hsq b]
      ring_nf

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

private noncomputable def clarksonStripValue (p : ℝ) (x z : ℂ) : ℂ :=
  x * Complex.exp ((Real.log ‖x‖ : ℂ) * ((p : ℂ) * (1 - z / 2) - 1))

private theorem norm_clarksonStripValue {p : ℝ} (x z : ℂ) (he₀ : p * (1 - z.re / 2) ≠ 0) :
    ‖clarksonStripValue p x z‖ = ‖x‖ ^ (p * (1 - z.re / 2)) := by
  by_cases hx : x = 0
  · simp [clarksonStripValue, hx, Real.zero_rpow he₀]
  · have hn := norm_pos_iff.mpr hx
    have he : ((Real.log ‖x‖ : ℂ) * ((p : ℂ) * (1 - z / 2) - 1)).re =
        Real.log ‖x‖ * (p * (1 - z.re / 2) - 1) := by
      simp [Complex.mul_re, Complex.div_ofNat_re, Complex.sub_re]
    rw [clarksonStripValue, norm_mul, Complex.norm_exp, he, ← Real.rpow_def_of_pos hn,
      ← Real.rpow_one_add' hn.le (by rwa [add_sub_cancel])]
    congr 1; ring

private theorem differentiable_clarksonStripValue (p : ℝ) (x : ℂ) :
    Differentiable ℂ (clarksonStripValue p x) := by unfold clarksonStripValue; fun_prop

private theorem norm_clarksonStripValue_le {p : ℝ} (hp : 0 < p) (x z : ℂ)
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖clarksonStripValue p x z‖ ≤ (max 1 ‖x‖) ^ p := by
  have he : 0 < 1 - z.re / 2 := by linarith [hz.2]
  rw [norm_clarksonStripValue x z (mul_pos hp he).ne']
  exact (Real.rpow_le_rpow (norm_nonneg _) (le_max_right ..) (mul_pos hp he).le).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_left ..) (by nlinarith [hz.1]))

private theorem norm_hadamard_pairing_le {p q : ℝ} (hpq : p.HolderConjugate q)
    (hp : p ≤ 2) (a b c d : ℂ) :
    ‖(a + b) * c + (a - b) * d‖ ≤
      2 ^ q⁻¹ * ((‖a‖ ^ p + ‖b‖ ^ p) * (‖c‖ ^ p + ‖d‖ ^ p)) ^ p⁻¹ := by
  open Complex HadamardThreeLines in
  let F := clarksonStripValue p
  let G (z : ℂ) := (F a z + F b z) * F c z + (F a z - F b z) * F d z
  let S := (‖a‖ ^ p + ‖b‖ ^ p) * (‖c‖ ^ p + ‖d‖ ^ p)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hinv : (2 : ℝ)⁻¹ ≤ p⁻¹ := (inv_le_inv₀ (by norm_num) hpq.pos).2 hp
  have hθ : 0 ≤ 2 * q⁻¹ ∧ 2 * q⁻¹ ≤ 1 :=
    ⟨mul_nonneg zero_le_two hpq.symm.inv_pos.le, by linarith [hpq.inv_add_inv_eq_one]⟩
  have hF (x z : ℂ) (hz : z.re ≤ 1) :=
    norm_clarksonStripValue x z (mul_pos hpq.pos (by linarith)).ne'
  have hT (z : ℂ) : ‖G z‖ ≤ (‖F a z‖ + ‖F b z‖) * (‖F c z‖ + ‖F d z‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_add]
    gcongr <;> first | exact norm_add_le .. | exact norm_sub_le ..
  have hB : BddAbove ((norm ∘ G) '' verticalClosedStrip 0 1) := by
    let B (x : ℂ) := (max 1 ‖x‖) ^ p
    use (B a + B b) * (B c + B d)
    rintro _ ⟨z, hz, rfl⟩
    exact (hT z).trans (by gcongr <;> exact norm_clarksonStripValue_le hpq.pos _ z hz)
  have h₀ (z : ℂ) (hz : z.re = 0) : ‖G z‖ ≤ S := by
    have he (x : ℂ) : ‖F x z‖ = ‖x‖ ^ p := by simpa [hz] using hF x z (by linarith)
    simpa only [he] using hT z
  have h₁ (z : ℂ) (hz : z.re = 1) : ‖G z‖ ≤ (2 * S) ^ (1 / 2 : ℝ) := by
    have he (x : ℂ) : ‖F x z‖ ^ 2 = ‖x‖ ^ p := by
      rw [hF x z hz.le, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), hz]
      congr 1; ring
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by
      simpa only [he] using norm_hadamard_pairing_sq_le (F a z) (F b z) (F c z) (F d z))
  have hval (x : ℂ) : F x ((2 * q⁻¹ : ℝ) : ℂ) = x := by
    have he : p * (1 - 2 * q⁻¹ / 2) = 1 := by
      rw [mul_comm 2, mul_div_cancel_right₀ _ two_ne_zero, hpq.symm.one_sub_inv]
      exact mul_inv_cancel₀ hpq.pos.ne'
    have hc : (p : ℂ) * (1 - ↑((2 * q⁻¹ : ℝ)) / 2) = 1 := by exact_mod_cast he
    simp only [F, clarksonStripValue, hc, sub_self, mul_zero, Complex.exp_zero, mul_one]
  let hD := differentiable_clarksonStripValue p
  have hi := norm_le_interp_of_mem_verticalClosedStrip₀₁' G
    (z := ((2 * q⁻¹ : ℝ) : ℂ)) (by simpa [verticalClosedStrip] using hθ)
    (((((hD a).add (hD b)).mul (hD c)).add (((hD a).sub (hD b)).mul (hD d))).diffContOnCl)
    hB h₀ h₁
  simp only [G, hval, ofReal_re] at hi
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hS,
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hS _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hS] at hi
  have hhalf : (1 / 2 : ℝ) * (2 * q⁻¹) = q⁻¹ := by ring
  rw [hhalf, mul_left_comm,
    ← Real.rpow_add' hS (by linarith [hpq.inv_add_inv_eq_one, hpq.inv_pos])] at hi
  have hexp : 1 - 2 * q⁻¹ + q⁻¹ = p⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
  simpa only [hexp] using hi

/-- The pointwise second Clarkson inequality for complex scalars with Hölder conjugate
exponents `p` and `q` and `p ≤ 2`. -/
theorem _root_.Complex.norm_add_rpow_add_norm_sub_rpow_le_of_holderConjugate
    {p q : ℝ} (hpq : p.HolderConjugate q) (hp : p ≤ 2) (a b : ℂ) :
    ‖a + b‖ ^ q + ‖a - b‖ ^ q ≤ 2 * (‖a‖ ^ p + ‖b‖ ^ p) ^ (q - 1) := by
  let w (u : ℂ) := (starRingEnd ℂ u) * (‖u‖ ^ (q - 2) : ℝ)
  have hmul (u : ℂ) : u * w u = (‖u‖ ^ q : ℝ) := by
    dsimp only [w]
    rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_natCast, ← Real.rpow_add' (norm_nonneg u) (by simpa using hpq.symm.pos.ne')]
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
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hW _) hc hpq.symm.nonneg
  rwa [Real.rpow_inv_rpow hW hpq.symm.pos.ne',
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hA _),
    Real.rpow_inv_rpow zero_le_two hpq.symm.pos.ne', ← Real.rpow_mul hA, mul_comm p⁻¹ q,
    ← div_eq_mul_inv, hpq.symm.div_conj_eq_sub_one] at hr

end TauCeti
