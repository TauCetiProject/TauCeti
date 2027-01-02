/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform.LineShift
import TauCeti.Analysis.MellinTransform.TransformSideInversion
import TauCeti.Analysis.Normed.Group.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Ramanujan's master theorem

Let `δ ≤ 1` and `A < π`, and let `φ` be complex differentiable on the half-plane `Re z > -δ`, with
`|φ(z)| ≤ C e^{P Re z + A |Im z|}` there. For `0 < c < δ` put

`F(x) = (2πi)⁻¹ ∫_{(c)} x^{-s} π φ(-s) / sin(πs) ds`.

Then `F(x) = ∑_k φ(k) (-x)^k` for `0 < x < e^{-P}`, the Mellin transform of `F` is
`π φ(-s) / sin(πs)` for `0 < Re s < δ`, and `F` continues to a holomorphic function on the part of
the slit plane with `|arg x| < π - A`. This is Ramanujan's master theorem in Hardy's form, with the
growth condition on a half-plane.

On a line of nonintegral real part below `δ`, `|sin(πs)|` is bounded below by a positive
constant times `e^{π |Im s|}`, so the kernel
`π φ(-s) / sin(πs)` is `O(e^{-(π - A) |Im s|})`. The transform is then a case of
`TauCeti.hasMellin_mellinInv`, and the continuation of
`TauCeti.differentiableOn_integral_cpow_neg_smul`. For the series the line is moved to
`Re s = -(N + 1/2)` by `TauCeti.mellinInv_eq_sum_residue_add`. The residue at `s = -k` is
`φ(k) (-x)^k`, and the integral on the new line is at most a constant times `(x e^P)^N`.

## Main results

* `TauCeti.hasMellin_mellinInv_pi_div_sin_mul`: the Mellin transform of `F`, for `0 < c < δ`.
* `TauCeti.hasSum_mellinInv_pi_div_sin_mul`: the power series of `F` on `0 < x < e^{-P}`, for
  `0 < c < δ`.
* `TauCeti.ramanujan_master_theorem`: there is a function with both properties that is complex
  differentiable on the part of the slit plane with `|arg x| < π - A`.

## References

* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, (3.1.16), p. 84, and p. 85.
* G. H. Hardy, *Ramanujan: Twelve Lectures on Subjects Suggested by His Life and Work*, Cambridge
  University Press, 1940, Chapter XI.
* B. Braams, `lean-SFIT`, <https://github.com/bjbraams/lean-SFIT>,
  `SFIT/Mellin/RamanujanMaster.lean` and `SFIT/Mellin/Ramanujan.lean`, and `lean-codes`,
  `ToMathlib/Analysis/SpecialFunctions/RamanujanMaster.lean`: the proof follows the
  one there, with Tau Ceti's theorems for the line shift, the inversion and the continuation.
-/

public section

open Complex Set Filter MeasureTheory
open scoped Topology Real

namespace TauCeti

variable {φ : ℂ → ℂ} {δ C P A c : ℝ}

/-! ### The kernel `π φ(-s) / sin(πs)` -/

/-- The kernel `π φ(-s) / sin(πs)`. -/
private noncomputable def ramanujanKernel (φ : ℂ → ℂ) (s : ℂ) : ℂ := π / sin (π * s) * φ (-s)

variable {D : ℝ → Prop}

private theorem norm_neg_line_le
    (hbd : ∀ z : ℂ, D z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    {σ : ℝ} (hσ : D (-σ)) (t : ℝ) :
    ‖φ (-(σ + t * I))‖ ≤ C * Real.exp (-(P * σ) + A * |t|) := by
  simpa using hbd (-(σ + t * I)) (by simpa using hσ)

/-- Exponential bound on a line with `sin(πσ) ≠ 0`, giving decay when `A < π`. -/
private theorem norm_ramanujanKernel_le
    (hbd : ∀ z : ℂ, D z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    {σ : ℝ} (hσ : D (-σ)) (hs : Real.sin (π * σ) ≠ 0) (t : ℝ) :
    ‖ramanujanKernel φ (σ + t * I)‖ ≤
      2 * π * C / |Real.sin (π * σ)| * Real.exp (-(P * σ)) * Real.exp (-((π - A) * |t|)) := by
  have hre : ((π : ℂ) * (σ + t * I)).re = π * σ := by simp
  have him : ((π : ℂ) * (σ + t * I)).im = π * t := by simp
  have h := norm_inv_sin_le (z := π * (σ + t * I)) (by rwa [hre])
  rw [hre, him, abs_mul, abs_of_pos Real.pi_pos] at h
  rw [ramanujanKernel, norm_mul, div_eq_mul_inv, norm_mul, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  calc π * ‖(sin (π * (σ + t * I)))⁻¹‖ * ‖φ (-(σ + t * I))‖
      ≤ π * (2 / |Real.sin (π * σ)| * Real.exp (-(π * |t|))) *
          (C * Real.exp (-(P * σ) + A * |t|)) := by
        gcongr
        exact norm_neg_line_le hbd hσ t
    _ = 2 * π * C / |Real.sin (π * σ)| * (Real.exp (-(π * |t|)) *
          Real.exp (-(P * σ) + A * |t|)) := by ring
    _ = _ := by
        rw [mul_assoc _ (Real.exp (-(P * σ))), ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

/-- The kernel tends to zero as `|Im s| → ∞`, uniformly for `Re s` in a closed interval
whose reflection lies in the growth domain. -/
private theorem tendstoUniformlyOn_ramanujanKernel (hA : A < π)
    (hbd : ∀ z : ℂ, D z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    {α β : ℝ} (hD : ∀ σ ∈ Icc α β, D (-σ)) :
    TendstoUniformlyOn (fun t σ : ℝ ↦ ramanujanKernel φ (σ + t * I)) 0 (cocompact ℝ)
      (Icc α β) := by
  set M := |P| * max |α| |β|
  refine tendstoUniformlyOn_of_norm_sub_le (u := fun t : ℝ ↦
    4 * π * C * Real.exp M * Real.exp (-((π - A) * ‖t‖))) (by
      simpa using (tendsto_exp_neg_mul_norm_cocompact (E := ℝ) (sub_pos.2 hA)).const_mul
        (4 * π * C * Real.exp M)) ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with t ht₁ σ hσ
  rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  rw [Real.norm_eq_abs] at ht₁
  have hb := norm_neg_line_le hbd (hD σ hσ) t
  have hC := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.exp_pos _)
  have him : ((π : ℂ) * (σ + t * I)).im = π * t := by simp
  have hsin : Real.exp (π * |t|) / 4 ≤ ‖sin (π * (σ + t * I))‖ := by
    have h := exp_abs_im_div_four_le_norm_sin (z := π * (σ + t * I)) (by
      rw [him, abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ)), Real.two_le_pi])
    rwa [him, abs_mul, abs_of_pos Real.pi_pos] at h
  have hP : -(P * σ) ≤ M := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs hσ.1 hσ.2) (abs_nonneg _)
  rw [ramanujanKernel, norm_mul, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc π / ‖sin (π * (σ + t * I))‖ * ‖φ (-(σ + t * I))‖
      ≤ π / (Real.exp (π * |t|) / 4) * (C * Real.exp (M + A * |t|)) := by
        gcongr
        exact hb.trans (by gcongr)
    _ = 4 * π * C * (Real.exp (-(π * |t|)) * Real.exp (M + A * |t|)) := by
        rw [Real.exp_neg]
        field_simp
    _ = _ := by
        rw [mul_assoc _ (Real.exp M), ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

private theorem differentiableAt_ramanujanKernel
    (hφ : ∀ z : ℂ, D z.re → DifferentiableAt ℂ φ z) {z : ℂ} (hz : D (-z.re))
    (hs : sin (π * z) ≠ 0) : DifferentiableAt ℂ (ramanujanKernel φ) z := by
  have h₁ : DifferentiableAt ℂ (fun s : ℂ ↦ sin (π * s)) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun s : ℂ ↦ φ (-s)) z :=
    (hφ (-z) (by simpa using hz)).comp z differentiableAt_id.neg
  exact ((differentiableAt_const _).fun_div h₁ hs).fun_mul h₂

private theorem verticalIntegrable_ramanujanKernel (hA : A < π)
    (hφ : ∀ z : ℂ, D z.re → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, D z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    {σ : ℝ} (hσ : D (-σ)) (hs : Real.sin (π * σ) ≠ 0) :
    VerticalIntegrable (ramanujanKernel φ) σ := by
  refine verticalIntegrable_of_norm_le (fun z hz ↦ ?_)
    ((integrable_exp_neg_mul_abs (sub_pos.2 hA)).const_mul
      (2 * π * C / |Real.sin (π * σ)| * Real.exp (-(P * σ)))) (fun z hz ↦ ?_)
  · exact (differentiableAt_ramanujanKernel hφ (by rwa [hz])
      (sin_ne_zero_of_sin_re_ne_zero (by simpa [hz] using hs))).continuousAt
  · subst σ
    simpa only [re_add_im] using norm_ramanujanKernel_le hbd hσ hs z.im

/-! ### The Mellin transform -/

/-- **Ramanujan's master theorem, the Mellin transform.** Let `δ ≤ 1` and `A < π`, and let `φ` be
complex differentiable on `-δ < Re z < 0` with `|φ(z)| ≤ C e^{P Re z + A |Im z|}` there.
For `0 < c < δ` and `0 < Re s < δ`, the inverse Mellin transform of `π φ(-s) / sin(πs)`
on the line `Re s = c` has an absolutely convergent Mellin transform at `s`,
equal to `π φ(-s) / sin(πs)`. -/
theorem hasMellin_mellinInv_pi_div_sin_mul (hδ : δ ≤ 1) (hA : A < π)
    (hφ : ∀ z : ℂ, -δ < z.re ∧ z.re < 0 → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, -δ < z.re ∧ z.re < 0 → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    (hc₀ : 0 < c) (hc : c < δ) {s : ℂ} (hs₀ : 0 < s.re) (hs : s.re < δ) :
    HasMellin (mellinInv c fun s ↦ π / sin (π * s) * φ (-s)) s (π / sin (π * s) * φ (-s)) := by
  have hsin {σ : ℝ} (hσ : σ ∈ Ioo 0 δ) : Real.sin (π * σ) ≠ 0 :=
    (sin_pi_mul_pos_of_pos_of_lt_one hσ.1 (hσ.2.trans_le hδ)).ne'
  let strip := fun r : ℝ ↦ -δ < r ∧ r < 0
  have hreflect {σ : ℝ} (hσ : σ ∈ Ioo 0 δ) : strip (-σ) :=
    ⟨neg_lt_neg hσ.2, neg_lt_zero.mpr hσ.1⟩
  exact (hasMellin_mellinInv (F := ramanujanKernel φ) ⟨hc₀, hc⟩
    (fun z hz ↦ (differentiableAt_ramanujanKernel (D := strip) hφ (hreflect hz)
      (sin_ne_zero_of_sin_re_ne_zero (by simpa using hsin hz))).differentiableWithinAt)
    (fun α β hαβ ↦ tendstoUniformlyOn_ramanujanKernel (D := strip) hA hbd
      fun _ hσ ↦ hreflect (hαβ hσ))
    fun σ hσ ↦ verticalIntegrable_ramanujanKernel (D := strip) hA hφ hbd
      (hreflect hσ) (hsin hσ)).2 s ⟨hs₀, hs⟩

/-! ### The power series -/

/-- The residue of `x^{-s} π φ(-s) / sin(πs)` at `s = -k` is `φ(k) (-x)^k`. -/
private theorem residue_ramanujanKernel (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
    {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : -δ < k) :
    Contour.residue (fun z ↦ (x : ℂ) ^ (-z) * ramanujanKernel φ z) (-k) =
      φ k * (-(x : ℂ)) ^ k := by
  have hφ' : AnalyticAt ℂ (fun z ↦ φ (-z)) (-k : ℂ) := by
    have h : AnalyticAt ℂ φ (-(-k)) := by
      rw [neg_neg]
      refine DifferentiableOn.analyticAt (s := {z : ℂ | -δ < z.re})
        (fun z hz ↦ (hφ z hz).differentiableWithinAt)
        ((isOpen_lt continuous_const continuous_re).mem_nhds (by simpa using hk))
    exact h.comp analyticAt_id.neg
  have hd : HasDerivAt (fun z : ℂ ↦ sin (π * z)) ((-1) ^ k * π) (-k) := by
    simpa only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast, inv_neg_one_pow,
      mul_comm (π : ℂ)] using hasDerivAt_sin_pi_mul_intCast (-(k : ℤ))
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h := Contour.residue_div_of_zero_deriv_ne_zero
    (g := fun z ↦ (x : ℂ) ^ (-z) * π * φ (-z)) (h := fun z ↦ sin (π * z)) (z₀ := -k)
    (((analyticAt_const.cpow analyticAt_id.neg (ofReal_mem_slitPlane.2 hx)).mul
      analyticAt_const).mul hφ') (by fun_prop)
    (by rw [mul_neg, sin_neg, mul_comm, sin_nat_mul_pi, neg_zero])
    (by rw [hd.deriv]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hpi)
  rw [hd.deriv] at h
  simp only [ramanujanKernel]
  refine (congrArg (Contour.residue · (-k : ℂ)) (funext fun z ↦ by ring)).trans (h.trans ?_)
  have h₁ := neg_one_pow_mul_neg_one_pow (α := ℂ) k
  rw [neg_neg, cpow_natCast, neg_pow (x : ℂ),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ (by norm_num)) hpi)]
  linear_combination -(x ^ k * π * φ k) * h₁

/-- The shift of the line from `Re s = c` to `Re s = -(N + 1/2)`. -/
private theorem mellinInv_ramanujanKernel_eq (hδ : δ ≤ 1) (hA : A < π)
    (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    (hc₀ : 0 < c) (hc : c < δ) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    mellinInv c (ramanujanKernel φ) x = ∑ k ∈ Finset.range (N + 1), φ k * (-(x : ℂ)) ^ k +
      mellinInv (-(N + 1 / 2)) (ramanujanKernel φ) x := by
  have hinj : Function.Injective fun k : ℕ ↦ -(k : ℂ) := fun k l h ↦ by simpa using h
  set S := (Finset.range (N + 1)).image fun k : ℕ ↦ -(k : ℂ)
  have hsin {z : ℂ} (hz₁ : -(N + 1 / 2) ≤ z.re) (hz₂ : z.re ≤ c) (hz : z ∉ (S : Set ℂ)) :
      DifferentiableAt ℂ (ramanujanKernel φ) z := by
    refine differentiableAt_ramanujanKernel hφ (neg_lt_neg (hz₂.trans_lt hc)) fun h ↦ hz ?_
    obtain ⟨n, rfl⟩ := sin_pi_mul_eq_zero_iff.1 h
    have hn : n < 1 := by exact_mod_cast (intCast_re n ▸ hz₂).trans_lt (hc.trans_le hδ)
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (Int.lt_add_one_iff.1 hn)
    rw [Int.cast_neg, Int.cast_natCast] at hz₁ ⊢
    have hk : (k : ℝ) < N + 1 := by
      simp only [neg_re, natCast_re] at hz₁
      linarith
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by exact_mod_cast hk), rfl⟩)
  have hS : ∀ p ∈ S, -((N : ℝ) + 1 / 2) < p.re ∧ p.re < c := fun p hp ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast Finset.mem_range_succ_iff.1 hk
    simp only [neg_re, natCast_re]
    constructor <;> linarith [k.cast_nonneg (α := ℝ)]
  rw [mellinInv_eq_sum_residue_add (by linarith [N.cast_nonneg (α := ℝ)]) hx.le S hS
    (fun z hz ↦ (hsin hz.1.1 hz.1.2 hz.2).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hsin hz.1.1.le hz.1.2.le hz.2).differentiableWithinAt)
    (verticalIntegrable_ramanujanKernel hA hφ hbd (neg_lt_neg hc)
      (sin_pi_mul_pos_of_pos_of_lt_one hc₀ (hc.trans_le hδ)).ne')
    (verticalIntegrable_ramanujanKernel hA hφ hbd (by linarith [N.cast_nonneg (α := ℝ)])
      (abs_ne_zero.1 (ne_of_eq_of_ne (by
        rw [mul_neg, Real.sin_neg, abs_neg, one_div]
        exact_mod_cast Int.abs_sin_pi_mul_intCast_add_half N) one_ne_zero)))
    (tendsto_prod_principal_iff.2 (tendstoUniformlyOn_ramanujanKernel hA hbd
      fun _ h ↦ neg_lt_neg (h.2.trans_lt hc))),
    Finset.sum_image hinj.injOn]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ residue_ramanujanKernel hφ hx
    (by linarith [k.cast_nonneg (α := ℝ)])

/-- **Ramanujan's master theorem, the power series.** Let `δ ≤ 1` and `A < π`, and let `φ` be
complex differentiable on `Re z > -δ` with `|φ(z)| ≤ C e^{P Re z + A |Im z|}` there. For
`0 < c < δ` and `0 < x < e^{-P}`, the inverse Mellin transform of `π φ(-s) / sin(πs)` on the line
`Re s = c` is `∑_k φ(k) (-x)^k` at `x`. -/
theorem hasSum_mellinInv_pi_div_sin_mul (hδ : δ ≤ 1) (hA : A < π)
    (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|))
    (hc₀ : 0 < c) (hc : c < δ) {x : ℝ} (hx : 0 < x) (hxP : x < Real.exp (-P)) :
    HasSum (fun k : ℕ ↦ φ k * (-(x : ℂ)) ^ k)
      (mellinInv c (fun s ↦ π / sin (π * s) * φ (-s)) x) := by
  set q := x * Real.exp P
  have hq₀ : 0 < q := by positivity
  have hq₁ : q < 1 := by
    rw [Real.exp_neg, ← one_div] at hxP
    exact (lt_div_iff₀ (Real.exp_pos P)).1 hxP
  have hpow : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁
  have hsum : Summable fun k : ℕ ↦ φ k * (-(x : ℂ)) ^ k := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left C) fun k ↦ ?_
    have h := hbd k (by simpa using (neg_neg_of_pos (hc₀.trans hc)).trans_le k.cast_nonneg)
    rw [norm_mul, norm_pow, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
    calc ‖φ k‖ * x ^ k ≤ C * Real.exp (k * P) * x ^ k := by
          gcongr
          simpa [mul_comm P] using h
      _ = C * q ^ k := by rw [Real.exp_natCast_mul, mul_pow]; ring
  -- On the line `Re s = -(N + 1/2)` the inverse transform is at most a constant times `q ^ N`.
  have hrem (N : ℕ) : ‖mellinInv (-(N + 1 / 2)) (ramanujanKernel φ) x‖ ≤
      q ^ (1 / 2 : ℝ) * C * (∫ t : ℝ, Real.exp (-((π - A) * |t|))) * q ^ N := by
    have hN : -((N : ℝ) + 1 / 2) < δ := by linarith [N.cast_nonneg (α := ℝ)]
    have hs : |Real.sin (π * -((N : ℝ) + 1 / 2))| = 1 := by
      rw [mul_neg, Real.sin_neg, abs_neg, one_div]
      exact_mod_cast Int.abs_sin_pi_mul_intCast_add_half N
    have hline (t : ℝ) := norm_ramanujanKernel_le hbd (neg_lt_neg hN)
      (abs_ne_zero.1 (hs.trans_ne one_ne_zero)) t
    refine (norm_mellinInv_le _ _ hx.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      ((integrable_exp_neg_mul_abs (sub_pos.2 hA)).const_mul _) (.of_forall hline))
      (by positivity)).trans_eq ?_
    have hexp : x ^ ((N : ℝ) + 1 / 2) * Real.exp (-(P * -((N : ℝ) + 1 / 2))) =
        q ^ (1 / 2 : ℝ) * q ^ N := by
      rw [mul_neg, neg_neg, Real.exp_mul, ← Real.mul_rpow hx.le (Real.exp_pos P).le,
        Real.rpow_add hq₀, Real.rpow_natCast, mul_comm]
    rw [integral_const_mul, hs, neg_neg, div_one]
    calc _ = (x ^ ((N : ℝ) + 1 / 2) * Real.exp (-(P * -((N : ℝ) + 1 / 2)))) * C *
          ∫ t : ℝ, Real.exp (-((π - A) * |t|)) := by field_simp
      _ = _ := by rw [hexp]; ring
  have hzero : Tendsto (fun N : ℕ ↦ mellinInv (-(N + 1 / 2)) (ramanujanKernel φ) x) atTop
      (𝓝 0) := squeeze_zero_norm hrem (by simpa using hpow.const_mul _)
  refine hsum.hasSum_iff_tendsto_nat.2 ((tendsto_add_atTop_iff_nat 1).1 ?_)
  have h := (tendsto_const_nhds (x := mellinInv c (ramanujanKernel φ) x)).sub hzero
  rw [sub_zero] at h
  exact h.congr fun N ↦ by
    rw [mellinInv_ramanujanKernel_eq hδ hA hφ hbd hc₀ hc hx N, add_sub_cancel_right]

/-! ### The master theorem -/

/-- **Ramanujan's master theorem** in Hardy's form. Let `δ ≤ 1` and `A < π`, and let `φ` be complex
differentiable on `Re z > -δ` with `|φ(z)| ≤ C e^{P Re z + A |Im z|}` there. Then there is a
function `F`, complex differentiable on the part of the slit plane with `|arg x| < π - A`, such that
`F(x) = ∑_k φ(k) (-x)^k` for `0 < x < e^{-P}`, and such that for `0 < Re s < δ` the Mellin transform
of `F` converges absolutely at `s` and equals `π φ(-s) / sin(πs)`. -/
theorem ramanujan_master_theorem (hδ : δ ≤ 1) (hA : A < π)
    (hφ : ∀ z : ℂ, -δ < z.re → DifferentiableAt ℂ φ z)
    (hbd : ∀ z : ℂ, -δ < z.re → ‖φ z‖ ≤ C * Real.exp (P * z.re + A * |z.im|)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {x | x ∈ slitPlane ∧ |x.arg| < π - A} ∧
      (∀ x : ℝ, 0 < x → x < Real.exp (-P) →
        HasSum (fun k : ℕ ↦ φ k * (-(x : ℂ)) ^ k) (F x)) ∧
      ∀ s : ℂ, 0 < s.re → s.re < δ →
        HasMellin (fun x : ℝ ↦ F x) s (π / sin (π * s) * φ (-s)) := by
  wlog hδ₀ : 0 < δ generalizing φ δ C
  · -- For `δ ≤ 0` apply the result to `z ↦ φ (z + n)` with `δ + n > 0`.
    rw [not_lt] at hδ₀
    obtain ⟨n, hn⟩ := exists_nat_gt (-δ)
    have hre {z : ℂ} (hz : -min 1 (δ + n) < z.re) : -δ < (z + n).re := by
      rw [add_re, natCast_re]
      linarith [min_le_right 1 (δ + n)]
    obtain ⟨F, hF, hsum, -⟩ := this (φ := fun z ↦ φ (z + n)) (δ := min 1 (δ + n))
      (C := C * Real.exp (P * n)) (min_le_left _ _)
      (fun z hz ↦ (hφ _ (hre hz)).comp z (differentiableAt_id.add_const _))
      (fun z hz ↦ by
        refine (hbd _ (hre hz)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add]
        simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
        congr 2
        ring) (lt_min one_pos (by linarith))
    refine ⟨fun x ↦ ∑ k ∈ Finset.range n, φ k * (-x) ^ k + (-x) ^ n * F x,
      (Differentiable.differentiableOn (by fun_prop)).add
        ((Differentiable.differentiableOn (by fun_prop)).mul hF), fun x hx hxP ↦ ?_,
      fun s hs₀ hs ↦ absurd (hs₀.trans hs) hδ₀.not_gt⟩
    beta_reduce
    rw [add_comm, ← hasSum_nat_add_iff]
    refine ((hsum x hx hxP).mul_left ((-(x : ℂ)) ^ n)).congr_fun fun k ↦ ?_
    push_cast
    ring
  have hc₀ : 0 < δ / 2 := half_pos hδ₀
  have hc : δ / 2 < δ := half_lt_self hδ₀
  have hs := (sin_pi_mul_pos_of_pos_of_lt_one hc₀ (hc.trans_le hδ)).ne'
  have hF := differentiableOn_integral_cpow_neg_smul (α := π - A)
    (verticalIntegrable_ramanujanKernel hA hφ hbd (neg_lt_neg hc) hs).aestronglyMeasurable
    ⟨2 * π * C / |Real.sin (π * (δ / 2 : ℝ))| * Real.exp (-(P * (δ / 2 : ℝ))), 0,
      .of_forall fun t ↦ by
        simpa only [Real.rpow_zero, mul_one, neg_mul] using
          norm_ramanujanKernel_le hbd (neg_lt_neg hc) hs t⟩
    (δ / 2)
  exact ⟨fun w ↦ (1 / (2 * π)) • ∫ y : ℝ, w ^ (-(((δ / 2 : ℝ) : ℂ) + y * I)) •
      (π / sin (π * ((δ / 2 : ℝ) + y * I)) * φ (-((δ / 2 : ℝ) + y * I))),
    hF.const_smul (1 / (2 * π) : ℝ),
    fun x hx hxP ↦ hasSum_mellinInv_pi_div_sin_mul hδ hA hφ hbd hc₀ hc hx hxP,
    fun s hs₀ hs ↦ hasMellin_mellinInv_pi_div_sin_mul hδ hA
      (fun z hz ↦ hφ z hz.1) (fun z hz ↦ hbd z hz.1) hc₀ hc hs₀ hs⟩

end TauCeti
