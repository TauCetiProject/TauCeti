/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Log.AddSqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.FirstKindSine

/-!
# Boundary values of Carlson's elementary integral

For a positive real second argument `y`, the two limits of `R_C(z, y)` at a negative real
`-x` have the same real part and opposite nonzero imaginary parts. Thus there is no continuous
extension from the slit plane across any negative real point. At zero the limits agree.

We use the inverse sine in logarithmic form (DLMF §4.23). Its identification with
`w R_C(1 - w², 1)` follows by comparing the primitives given by
`Complex.hasDerivAt_mul_carlsonRF` at modulus zero and
`Complex.hasDerivAt_log_add_sqrt_one_add_sq` at `i w`.
-/

public section

open Filter Topology
open scoped Real

namespace Complex

/-- The principal inverse sine as a Carlson integral on the plane cut along the two
real rays beyond `±1`. The multiplied form includes `w = 0` and both branch points. -/
theorem mul_carlsonRC_one_sub_sq_eq_log {w : ℂ} (hw : 1 - w ^ 2 ∈ slitPlane ∪ {0}) :
    w * carlsonRC (1 - w ^ 2) 1 = -I * log (I * w + sqrt (1 - w ^ 2)) := by
  obtain hw | hw := hw
  case inr =>
    have he : 1 - w ^ 2 = 0 := Set.mem_singleton_iff.mp hw
    have hzero : carlsonRC 0 1 = π / 2 := by
      simpa using carlsonRC_ofReal_eq_arccos (x := 0) le_rfl (y := 1) zero_lt_one
    rw [he, hzero, sqrt_zero, add_zero]
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp he).symm with rfl | rfl
    · rw [one_mul, mul_one, log_I]
      linear_combination (π / 2 : ℂ) * I_sq
    · rw [neg_one_mul, mul_neg_one, log_neg_I]
      linear_combination (-π / 2 : ℂ) * I_sq
  have hf (z : ℂ) (hz : 1 - z ^ 2 ∈ slitPlane) :
      HasDerivAt (fun u ↦ u * carlsonRC (1 - u ^ 2) 1) (sqrt (1 - z ^ 2))⁻¹ z := by
    simpa [carlsonRC_def, sqrt, neg_div, cpow_neg] using
      hasDerivAt_mul_carlsonRF (k := 0) hz (by simp)
  have hg (z : ℂ) (hz : 1 - z ^ 2 ∈ slitPlane) :
      HasDerivAt (fun u ↦ -I * log (I * u + sqrt (1 - u ^ 2))) (sqrt (1 - z ^ 2))⁻¹ z := by
    have hsq (u : ℂ) : 1 + (I * u) ^ 2 = 1 - u ^ 2 := by rw [mul_pow, I_sq]; ring
    have h := hasDerivAt_log_add_sqrt_one_add_sq (z := I * z) (by rwa [hsq])
    have hd := (h.comp z ((hasDerivAt_id' z).const_mul I)).const_mul (-I)
    simp only [Function.comp_def, hsq, mul_one] at hd
    exact hd.congr_deriv (by linear_combination -(sqrt (1 - z ^ 2))⁻¹ * I_sq)
  exact (isOpen_setOf_one_sub_pow_mem_slitPlane 2).eqOn_of_deriv_eq
    (isConnected_setOf_one_sub_pow_mem_slitPlane two_pos).isPreconnected
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hg z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hf z hz).deriv.trans (hg z hz).deriv.symm)
    (x := 0) (by simp) (by simp) hw

/-- Logarithmic form of `R_C(z, y)` for positive real `y`, with the factor `√(y - z)`
on the left so the formula also holds at `z = y`. -/
theorem sqrt_sub_mul_carlsonRC_eq_log {z : ℂ} (hz : z ∈ slitPlane ∪ {0}) {y : ℝ} (hy : 0 < y) :
    sqrt (y - z) * carlsonRC z y =
      -I * log (I * sqrt (1 - z / y) + sqrt (z / y)) := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have h := mul_carlsonRC_one_sub_sq_eq_log (w := sqrt (1 - z / y))
    (by
      rw [sq_sqrt, sub_sub_cancel]
      exact hz.imp (fun h ↦ TauCeti.div_ofReal_mem_slitPlane h hy)
        (fun h ↦ by simpa [hy.ne'] using h))
  rw [sq_sqrt, sub_sub_cancel] at h
  have hscale := carlsonRF_ofReal_mul hy (z / y) 1 1
  rw [mul_div_cancel₀ _ hy0, mul_one, cpow_neg, ← ofReal_sqrt_eq_cpow hy.le] at hscale
  rw [← h, carlsonRC_def, carlsonRC_def, hscale,
    show (y : ℂ) - z = y * (1 - z / y) by rw [mul_sub, mul_one, mul_div_cancel₀ _ hy0],
    sqrt_ofReal_mul hy.le, sqrt_ofReal_of_nonneg hy.le]
  have := ofReal_sqrt_ne_zero hy
  field_simp

-- The signed square root t distinguishes the upper and lower determinations.
private theorem tendsto_carlsonRC_of_tendsto_sqrt_div {x y t : ℝ} (hy : 0 < y)
    (ht : t ^ 2 = x / y) {s : Set ℂ} (hs : s ⊆ slitPlane)
    (h : Tendsto (fun z : ℂ ↦ sqrt (z / y)) (𝓝[s] (-x : ℂ)) (𝓝 (I * t))) :
    Tendsto (fun z : ℂ ↦ carlsonRC z y) (𝓝[s] (-x : ℂ))
      (𝓝 ((π / 2 - I * Real.arsinh t) / (√(y + x) : ℂ))) := by
  have hx : 0 ≤ x := by rw [← (eq_div_iff hy.ne').mp ht]; positivity
  have hz : Tendsto (fun z : ℂ ↦ z) (𝓝[s] (-x : ℂ)) (𝓝 (-x : ℂ)) := nhdsWithin_le_nhds
  have ha : Tendsto (fun z : ℂ ↦ 1 - z / y) (𝓝[s] (-x : ℂ)) (𝓝 ((1 + t ^ 2 : ℝ) : ℂ)) := by
    simpa only [ht, ofReal_add, ofReal_one, ofReal_div, neg_div, sub_neg_eq_add] using
      (hz.div_const (y : ℂ)).const_sub 1
  have hb : Tendsto (fun z : ℂ ↦ (y : ℂ) - z) (𝓝[s] (-x : ℂ)) (𝓝 ((y + x : ℝ) : ℂ)) := by
    simpa only [ofReal_add, sub_neg_eq_add] using hz.const_sub (y : ℂ)
  have ha' := (continuousAt_sqrt (Or.inl (by rw [ofReal_re]; positivity))).tendsto.comp ha
  have hb' := (continuousAt_sqrt (Or.inl (by rw [ofReal_re]; positivity))).tendsto.comp hb
  rw [sqrt_ofReal_of_nonneg (by positivity)] at ha' hb'
  -- The argument of the logarithm approaches the positive imaginary axis, away from the branch cut.
  have hu := (ha'.const_mul I).add h
  rw [← mul_add, ← ofReal_add, add_comm _ t, ← Real.exp_arsinh] at hu
  have hlog := hu.clog (Or.inr (by rw [I_mul_im, ofReal_re]; exact (Real.exp_pos _).ne'))
  rw [log_mul_ofReal _ (Real.exp_pos _) _ I_ne_zero, Real.log_exp, log_I] at hlog
  have hlim := (hlog.const_mul (-I)).div hb' (ofReal_sqrt_ne_zero (by positivity))
  rw [show -I * (↑(Real.arsinh t) + π / 2 * I) = π / 2 - I * Real.arsinh t by
    linear_combination (-π / 2 : ℂ) * I_sq] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hb'.eventually_ne (ofReal_sqrt_ne_zero (by positivity))]
    with z hz' hne
  dsimp only [Function.comp_def, Pi.div_apply] at hne ⊢
  rw [← sqrt_sub_mul_carlsonRC_eq_log (Or.inl (hs hz')) hy,
    mul_div_cancel_left₀ _ hne]

private theorem tendsto_carlsonRC_of_im_sign {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hε : ε = 1 ∨ ε = -1) {s : Set ℂ} (hs : ∀ z ∈ s, 0 < ε * z.im) :
    Tendsto (fun z : ℂ ↦ carlsonRC z y) (𝓝[s] (-x : ℂ))
      (𝓝 ((π / 2 - I * (ε * Real.artanh √(x / (y + x)) : ℝ)) / (√(y + x) : ℂ))) := by
  have hxy := div_nonneg hx hy.le
  have ht : Real.artanh √(x / (y + x)) = Real.arsinh √(x / y) := by
    rw [← Real.artanh_tanh (Real.arsinh _), Real.tanh_arsinh, Real.sq_sqrt hxy,
      ← Real.sqrt_div hxy, show x / y / (1 + x / y) = x / (y + x) by field_simp]
  have ha : Real.arsinh (ε * √(x / y)) = ε * Real.arsinh √(x / y) := by
    rcases hε with rfl | rfl <;> simp
  rw [ht, ← ha]
  refine tendsto_carlsonRC_of_tendsto_sqrt_div hy ?_ ?_ ?_
  · rcases hε with rfl | rfl <;> simp [Real.sq_sqrt hxy]
  · exact fun z hz ↦ Or.inr (right_ne_zero_of_mul (hs z hz).ne')
  have hz : Tendsto (fun z : ℂ ↦ z) (𝓝[s] (-x : ℂ)) (𝓝 (-x : ℂ)) := nhdsWithin_le_nhds
  have hu : Tendsto (fun z : ℂ ↦ -(z / y)) (𝓝[s] (-x : ℂ)) (𝓝 ((x / y : ℝ) : ℂ)) := by
    simpa [neg_div] using (hz.div_const (y : ℂ)).neg
  have hroot := (continuousAt_sqrt (Or.inl (by rw [ofReal_re]; exact hxy))).tendsto.comp hu
  rw [sqrt_ofReal_of_nonneg hxy] at hroot
  rw [ofReal_mul, ← mul_assoc]
  refine (hroot.const_mul (I * ε)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz'
  have hsign := hs z hz'
  dsimp only [Function.comp_def]
  conv_rhs => rw [← neg_neg (z / y), sqrt_neg]
  rcases hε with rfl | rfl
  · rw [one_mul] at hsign
    have hpos : 0 < (z / y).im := by rw [div_ofReal_im]; exact div_pos hsign hy
    simp [-div_ofReal_im, hpos.ne', hpos.not_gt]
  · simp only [neg_one_mul, neg_pos] at hsign
    have hneg : (z / y).im < 0 := by rw [div_ofReal_im]; exact div_neg_of_neg_of_pos hsign hy
    simp [-div_ofReal_im, hneg]

/-- The upper boundary value of Carlson's elementary integral at a nonpositive first
argument. For `x > 0` the imaginary part is strictly negative. -/
theorem tendsto_carlsonRC_nhdsWithin_im_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Tendsto (fun z : ℂ ↦ carlsonRC z y) (𝓝[{z : ℂ | 0 < z.im}] (-x : ℂ))
      (𝓝 ((π / 2 - I * Real.artanh √(x / (y + x))) / (√(y + x) : ℂ))) := by
  simpa using tendsto_carlsonRC_of_im_sign hx hy (Or.inl rfl)
    (s := {z : ℂ | 0 < z.im}) (fun z hz ↦ by simpa using hz)

/-- The lower boundary value of Carlson's elementary integral at a nonpositive first
argument. For `x > 0` the imaginary part is strictly positive. -/
theorem tendsto_carlsonRC_nhdsWithin_im_neg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Tendsto (fun z : ℂ ↦ carlsonRC z y) (𝓝[{z : ℂ | z.im < 0}] (-x : ℂ))
      (𝓝 ((π / 2 + I * Real.artanh √(x / (y + x))) / (√(y + x) : ℂ))) := by
  simpa using tendsto_carlsonRC_of_im_sign hx hy (Or.inr rfl)
    (s := {z : ℂ | z.im < 0}) (fun z hz ↦ by simpa using hz)

/-- No choice of value on the negative real axis gives a continuous extension from the
slit plane of the first argument of `R_C` with positive real second argument. -/
theorem not_tendsto_carlsonRC_nhdsWithin_slitPlane {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a : ℂ) : ¬ Tendsto (fun z : ℂ ↦ carlsonRC z y) (𝓝[slitPlane] (-x : ℂ)) (𝓝 a) := by
  intro h
  have hu : (𝓝[{z : ℂ | 0 < z.im}] (-x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_setOfPred_lt_im]
    simp
  have hl : (𝓝[{z : ℂ | z.im < 0}] (-x : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_setOfPred_im_lt]
    simp
  have h₁ := tendsto_nhds_unique (tendsto_carlsonRC_nhdsWithin_im_pos hx.le hy)
    (h.mono_left (nhdsWithin_mono _ fun z hz ↦ Or.inr (ne_of_gt hz)))
  have h₂ := tendsto_nhds_unique (tendsto_carlsonRC_nhdsWithin_im_neg hx.le hy)
    (h.mono_left (nhdsWithin_mono _ fun z hz ↦ Or.inr (ne_of_lt hz)))
  have he := (div_left_inj₀ (ofReal_sqrt_ne_zero (by positivity : 0 < y + x))).mp
    (h₁.trans h₂.symm)
  have hp : 0 < Real.artanh √(x / (y + x)) := Real.artanh_pos
    ⟨by positivity, (Real.sqrt_lt' one_pos).mpr (by
      rw [one_pow]; exact (div_lt_one (by positivity)).mpr (by linarith))⟩
  have hi := congrArg im he
  simp at hi
  linarith

end Complex
