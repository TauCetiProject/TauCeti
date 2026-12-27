/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hadamard.Riesz
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# A geometric second difference of the first Riesz zero series

At the points `x, xr, xr²` the coefficients `r, -(1 + r), 1` annihilate every
affine function. On a complex power they give the factor
`(r^ρ - 1) (r^ρ - r)`. Dividing by the two denominators of the Riesz kernel
leaves two factors bounded by `4 / (T + |Im ρ|)`, up to a factor `r ≤ 2`,
where `r - 1 ≤ 1 / T`. In particular, there is no singular weight at low zeros.

For the additive second difference method in the study of prime gaps, see
A. Dudek, *On the Riemann hypothesis and the difference between primes*, §2.
-/

public section

open Complex Filter Set

namespace Complex

/-- The divided difference of a power on a short multiplicative interval.
The real-part restriction controls low frequencies and the denominator
supplies the decay at high frequencies. -/
theorem norm_cpow_sub_one_div_le_of_mul_sub_le_one {r T : ℝ} {z : ℂ}
    (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T) (hstep : T * (r - 1) ≤ 1)
    (hz : z.re ≤ 1) :
    ‖((r : ℂ) ^ z - 1) / z‖ ≤ 4 / (T + |z.im|) := by
  have hr₀ := zero_lt_one.trans_le hr
  have hnear : ‖((r : ℂ) ^ z - 1) / z‖ ≤ r - 1 := by
    simpa using norm_sub_cpow_div_le_sub_rpow_div (a := 1) le_rfl hr one_ne_zero hz
  have hfar : ‖(r : ℂ) ^ z - 1‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, norm_cpow_eq_rpow_re_of_pos hr₀]
    have h := Real.rpow_le_rpow_of_exponent_le hr hz
    rw [Real.rpow_one] at h
    linarith
  apply (le_div_iff₀ (by positivity : 0 < T + |z.im|)).2
  rw [mul_add]
  have hl := (mul_le_mul_of_nonneg_right hnear hT.le).trans ((mul_comm _ _).le.trans hstep)
  have hh : ‖((r : ℂ) ^ z - 1) / z‖ * |z.im| ≤ 3 := by
    refine (mul_le_mul_of_nonneg_left (abs_im_le_norm z) (norm_nonneg _)).trans ?_
    rcases eq_or_ne z 0 with rfl | hn
    · simp
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    exact hfar
  linarith

end Complex

namespace TauCeti

-- Factor before taking norms, so each difference compensates one denominator.
private theorem riesz_geometric_factorization {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (z : ℂ) (m : ℕ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x =
      -(m : ℂ) * (x : ℂ) ^ z * r * (((r : ℂ) ^ z - 1) / z) *
        (((r : ℂ) ^ (z - 1) - 1) / (z - 1)) := by
  intro g
  have he : (r : ℂ) * ((r : ℂ) ^ (z - 1) - 1) = (r : ℂ) ^ z - r := by
    rw [cpow_sub _ _ (ofReal_ne_zero.mpr hr.ne'), cpow_one, mul_sub, mul_div_cancel₀ _
      (ofReal_ne_zero.mpr hr.ne'), mul_one]
  unfold g
  rw [ofReal_mul (x * r) r, ofReal_mul_cpow (mul_pos hx hr).le, ofReal_mul x r,
    ofReal_mul_cpow hx.le]
  rw [show 1 - z = -(z - 1) by ring, mul_neg, div_neg, div_eq_mul_inv, mul_inv]
  simp only [div_eq_mul_inv]
  linear_combination (m : ℂ) * (x : ℂ) ^ z * ((r : ℂ) ^ z - 1) * z⁻¹ * (z - 1)⁻¹ * he

private theorem norm_riesz_geometric_term_le {x r σ T : ℝ} {z : ℂ} (m : ℕ)
    (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1) (hz : z.re ≤ 1) (hs : z.re ≤ σ) :
    let g (y : ℝ) := (m : ℂ) / (z * (1 - z)) * (y : ℂ) ^ z
    ‖g (x * r * r) - (1 + r : ℂ) * g (x * r) + (r : ℂ) * g x‖ ≤
      32 * x ^ σ * (m / (T + |z.im|) ^ 2) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hr₀ := zero_lt_one.trans_le hr
  have h₁ := norm_cpow_sub_one_div_le_of_mul_sub_le_one hr hr₂ hT hstep hz
  have h₂ := norm_cpow_sub_one_div_le_of_mul_sub_le_one (z := z - 1) hr hr₂ hT hstep
    (by rw [sub_re, one_re]; linarith)
  rw [sub_im, one_im, sub_zero] at h₂
  intro g
  rw [riesz_geometric_factorization hx₀ hr₀ z m]
  simp only [norm_mul, norm_neg, norm_natCast, norm_cpow_eq_rpow_re_of_pos hx₀,
    norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
  calc
    _ ≤ m * x ^ σ * 2 * (4 / (T + |z.im|)) * (4 / (T + |z.im|)) := by
      gcongr
    _ = _ := by rw [sq (T + |z.im|), div_mul_eq_div_div]; ring

/-- If the zeros up to any finite cutoff have total inverse square weight at most
`B` at scale `T`, a geometric second difference at relative step at most `1 / T`
costs at most `32 x^σ B`. The real parts of the zeros are bounded by both `σ` and one. -/
theorem OrderLE.norm_rieszZeroSeries_geometric_sub_le {f : ℂ → ℂ} {A σ : ℝ}
    (ho : OrderLE f A) (hA : A < 2) (hf : Differentiable ℂ f)
    (h₁ : ∀ z, f z = 0 → z.re ≤ 1) (hσ : ∀ z, f z = 0 → z.re ≤ σ)
    {x r T B : ℝ} (hx : 1 ≤ x) (hr : 1 ≤ r) (hr₂ : r ≤ 2) (hT : 0 < T)
    (hstep : T * (r - 1) ≤ 1)
    (hB : ∀ S : Finset ℂ, (∀ z ∈ S, f z = 0) →
      ∑ z ∈ S, ((MeromorphicOn.divisor f univ z).toNat : ℝ) / (T + |z.im|) ^ 2 ≤ B) :
    ‖rieszZeroSeries f (x * r * r) - (1 + r : ℂ) * rieszZeroSeries f (x * r) +
      (r : ℂ) * rieszZeroSeries f x‖ ≤ 32 * x ^ σ * B := by
  classical
  have _hx₀ := zero_lt_one.trans_le hx
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  have hs (y : ℝ) (hy : 1 ≤ y) := (ho.summable_norm_rieszZeroSeries hf hA h₁ hy).of_norm.hasSum
  have hsum := ((hs (x * r * r) (one_le_mul_of_one_le_of_one_le hxr hr)).sub
    ((hs (x * r) hxr).mul_left (1 + r : ℂ))).add ((hs x hx).mul_left (r : ℂ))
  simp only [rieszZeroSeries_def]
  refine le_of_tendsto hsum.norm (Eventually.of_forall fun s ↦ ?_)
  have h := hB (s.image Subtype.val) (by
    intro z hz
    obtain ⟨ρ, _, rfl⟩ := Finset.mem_image.mp hz
    exact (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop)
  rw [Finset.sum_image (fun _ _ _ _ he ↦ Subtype.ext he)] at h
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32 * x ^ σ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hz := (hf.analyticAt _).apply_eq_zero_of_divisor_ne_zero z.prop
  exact norm_riesz_geometric_term_le _ hx hr hr₂ hT hstep (h₁ _ hz) (hσ _ hz)

end TauCeti
