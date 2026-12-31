/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.ExpIntegrability
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LogOneAddNormSq
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Examples: exponential integrability of plurisubharmonic functions

`TauCeti.exists_setLIntegral_exp_neg_mul_le_of_plurisubharmonic` bounds `∫_{B(0,1)} e^{-αu}`
uniformly over the plurisubharmonic `u ≤ 0` on `B(0, 2)` with `∫_{B(0,2)} (-u) ≤ A`, for an exponent
`α` depending on `A`. The examples here check its statement on `ℂⁿ` and the slice Laplacian of
`‖z‖² - 4`, and show that the exponent must shrink like `1 / A` and that positivity of the Levi form
cannot be weakened to positivity of the Laplacian.

* `TauCeti.exists_forall_exists_lt_setLIntegral_exp_neg_mul`: **the exponent shrinks at least like
  `1 / A`.** On a complex inner product space of dimension `n ≥ 1` the smooth plurisubharmonic
  functions `u_ε = c log ((‖z‖² + ε) / (4 + ε))`, with `c = n / α`, are nonpositive on `B(0, 2)`,
  and the integrals of `-u_ε` there are at most a constant multiple of `c`. But `e^{-αu_ε}`
  increases to a function which is at least `‖z‖ ^ (-2n)`, so its integrals over `B(0, 1)` are
  unbounded.
* `TauCeti.exists_forall_exists_laplacian_nonneg_lt_setLIntegral_exp_neg_mul`: **subharmonic is not
  enough.** On a real inner product space of dimension at least three, for instance on `ℂ²`, the
  smooth functions `u_ε = -(‖x‖² + ε) ^ (-1/2)` have nonnegative Laplacian and bounded integrals,
  while the integrals of `e^{-αu_ε}` are unbounded for every `α > 0`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., 1990,
  Chapter IV.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff Laplacian Topology

namespace TauCeti

/-! ### The estimate on `ℂⁿ` -/

-- The local estimate on the balls `B(0, 1) ⊆ B(0, 2)` of `ℂⁿ` with Lebesgue measure.
example (n : ℕ) :
    ∃ C : ℝ, ∀ A : ℝ, 0 < A → ∃ α : ℝ, 0 < α ∧ ∀ u : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ 2 u (ball 0 2) →
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 2, ∀ v, 0 ≤ (leviForm u z v v).re) →
      (∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 2, u z ≤ 0) →
      ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) 2, ENNReal.ofReal (-u z) ≤ ENNReal.ofReal A →
      ∫⁻ z in ball (0 : EuclideanSpace ℂ (Fin n)) 1, ENNReal.ofReal (Real.exp (-α * u z)) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC⟩ := exists_setLIntegral_exp_neg_mul_le_of_plurisubharmonic
    (volume : Measure (EuclideanSpace ℂ (Fin n))) one_lt_two
  refine ⟨C, fun A _ ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := hC A
  exact ⟨α, hα, h 0⟩

-- The slice of `‖z‖² - 4` through the origin in the direction `v` has Laplacian `4 ‖v‖²`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) (t : ℂ) :
    Δ (fun s : ℂ ↦ (‖s • v‖ ^ 2 - 4 : ℝ)) t = 4 * ‖v‖ ^ 2 := by
  have hf : ContDiff ℝ 2 fun z : E ↦ ‖z‖ ^ 2 := contDiff_norm_sq ℂ
  have h := laplacian_comp_add_smul (f := (fun z : E ↦ ‖z‖ ^ 2) + fun _ ↦ (-4 : ℝ)) (x := 0)
    (v := v) (t := t) (hf.contDiffAt.add contDiffAt_const)
  rw [leviForm_add hf.contDiffAt contDiffAt_const, leviForm_norm_sq, leviForm_const] at h
  simpa [sub_eq_add_neg, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

/-! ### Families with unbounded exponential integrals -/

/-- If nonnegative functions `F k` converge on the punctured unit ball to a function which is at
least a positive multiple of `‖x‖ ^ s`, with `s` at most minus the dimension, then their integrals
over the unit ball are unbounded. -/
private theorem exists_lt_setLIntegral_ball_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {F : ℕ → E → ℝ} {L : E → ℝ} {κ s : ℝ}
    (hF : ∀ k, Measurable (F k)) (hκ : 0 < κ) (hs : s ≤ -(finrank ℝ E : ℝ))
    (hL : ∀ x ∈ ball (0 : E) 1, x ≠ 0 → Tendsto (F · x) atTop (𝓝 (L x)))
    (hle : ∀ x ∈ ball (0 : E) 1, x ≠ 0 → κ * ‖x‖ ^ s ≤ L x) (C : ℝ) :
    ∃ k, ENNReal.ofReal C < ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (F k x) ∂μ := by
  by_contra! h
  have hfin : ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (κ * ‖x‖ ^ s) ∂μ ≤ ENNReal.ofReal C :=
    calc ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (κ * ‖x‖ ^ s) ∂μ
        ≤ ∫⁻ x in ball (0 : E) 1, liminf (fun k ↦ ENNReal.ofReal (F k x)) atTop ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)]
            with x hx hx0
          rw [(ENNReal.tendsto_ofReal (hL x hx hx0)).liminf_eq]
          exact ENNReal.ofReal_le_ofReal (hle x hx hx0)
      _ ≤ liminf (fun k ↦ ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (F k x) ∂μ) atTop :=
          lintegral_liminf_le fun k ↦ (hF k).ennreal_ofReal
      _ ≤ ENNReal.ofReal C := liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨k, hk⟩ := hb.exists
          exact hk.trans (h k)
  have hint : IntegrableOn (fun x : E ↦ κ * ‖x‖ ^ s) (ball 0 1) μ :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ by positivity)).2
        (hfin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint' : IntegrableOn (fun x : E ↦ ‖x‖ ^ s) (ball 0 1) μ :=
    (integrable_const_mul_iff hκ.ne'.isUnit _).1 hint
  exact hs.not_gt ((integrableOn_norm_rpow_ball_iff one_pos).1 hint')

/-- The integral over `ball 0 2` of a nonnegative function dominated away from the origin by the
multiple `c ‖x‖ ^ (-1)` is at most `c ∫_{ball 0 2} ‖x‖ ^ (-1)`, in dimension at least two. -/
private theorem setLIntegral_ball_le_of_le_mul_rpow_neg_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hE : 2 ≤ finrank ℝ E) {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ x ∈ ball (0 : E) 2, x ≠ 0 → f x ≤ c * ‖x‖ ^ (-1 : ℝ)) :
    ∫⁻ x in ball (0 : E) 2, ENNReal.ofReal (f x) ∂μ ≤
      ENNReal.ofReal (c * ∫ x in ball (0 : E) 2, ‖x‖ ^ (-1 : ℝ) ∂μ) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hdim : -(finrank ℝ E : ℝ) < -1 := by
    have : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
    linarith
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_norm_rpow_ball hdim).const_mul c) (.of_forall fun x ↦ by positivity)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)] with x hx hx0
  exact ENNReal.ofReal_le_ofReal (hf x hx hx0)

section Plurisubharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The logarithmic family `c log ((‖z‖² + ε) / (4 + ε))`. -/
private noncomputable def logFamily (c ε : ℝ) (z : E) : ℝ :=
  c * (Real.log (‖z‖ ^ 2 + ε) - Real.log (4 + ε))

private theorem contDiff_logFamily (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (logFamily c ε : E → ℝ) :=
  contDiff_const.mul ((((contDiff_norm_sq ℂ).add contDiff_const).log
    fun z ↦ by positivity).sub contDiff_const)

private theorem re_leviForm_logFamily_nonneg {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) (z v : E) :
    0 ≤ (leviForm (logFamily c ε) z v v).re := by
  have hlog : ContDiffAt ℝ 2 (fun z : E ↦ Real.log (‖z‖ ^ 2 + ε)) z :=
    ((contDiff_norm_sq ℂ).contDiffAt.add contDiffAt_const).log (by positivity)
  have hfun : (logFamily c ε : E → ℝ) =
      c • ((fun z : E ↦ Real.log (‖z‖ ^ 2 + ε)) + fun _ ↦ -Real.log (4 + ε)) := by
    funext z
    simp [logFamily, sub_eq_add_neg]
  rw [hfun, leviForm_smul, leviForm_add hlog contDiffAt_const, leviForm_const, add_zero]
  simpa only [LinearMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] using
    mul_nonneg hc (re_leviForm_log_norm_sq_add_nonneg hε.le (by positivity) v)

omit [InnerProductSpace ℂ E] in
private theorem logFamily_nonpos {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) {z : E}
    (hz : z ∈ ball (0 : E) 2) : logFamily c ε z ≤ 0 := by
  have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
  have h : Real.log (‖z‖ ^ 2 + ε) ≤ Real.log (4 + ε) :=
    Real.log_le_log (by positivity) (by nlinarith [norm_nonneg z])
  exact mul_nonpos_of_nonneg_of_nonpos hc (by linarith)

omit [InnerProductSpace ℂ E] in
/-- On `B(0, 2)` the functions `-logFamily c ε` are at most `4 c / ‖z‖`, uniformly in `ε`. -/
private theorem neg_logFamily_le {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) {z : E}
    (hz : z ∈ ball (0 : E) 2) (hz0 : z ≠ 0) :
    -logFamily c ε z ≤ 4 * c * ‖z‖ ^ (-1 : ℝ) := by
  have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : Real.log (4 + ε) - Real.log (‖z‖ ^ 2 + ε) ≤ Real.log ((2 / ‖z‖) ^ 2) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hε (show 0 < 4 - ‖z‖ ^ 2 by nlinarith)]
  have h2 : Real.log ((2 / ‖z‖) ^ 2) ≤ 4 * ‖z‖⁻¹ := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 / ‖z‖ by positivity)
    rw [div_eq_mul_inv] at this ⊢
    push_cast
    linarith
  rw [Real.rpow_neg_one, logFamily]
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hc]

variable [FiniteDimensional ℂ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The exponent must shrink at least like `1 / A`.** On a nontrivial finite-dimensional complex
inner product space there is a constant `K` such that for `α > 0` and `A` with `α A ≥ K`, the
integrals `∫_{B(0,1)} e^{-αu}` are unbounded over the smooth plurisubharmonic functions `u` on the
whole space with `u ≤ 0` on `B(0, 2)` and `∫_{B(0,2)} (-u) ≤ A`. So the exponent in
`TauCeti.exists_setLIntegral_exp_neg_mul_le_of_plurisubharmonic`, for the radii `1 < 2` and a
bound `A > 0`, is less than `K / A`. -/
theorem exists_forall_exists_lt_setLIntegral_exp_neg_mul :
    ∃ K : ℝ, ∀ α A : ℝ, 0 < α → K ≤ α * A → ∀ C : ℝ, ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧
      (∀ z v, 0 ≤ (leviForm u z v v).re) ∧ (∀ z ∈ ball (0 : E) 2, u z ≤ 0) ∧
      ∫⁻ z in ball (0 : E) 2, ENNReal.ofReal (-u z) ∂μ ≤ ENNReal.ofReal A ∧
      ENNReal.ofReal C < ∫⁻ z in ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * u z)) ∂μ := by
  have hn : 0 < finrank ℂ E := finrank_pos
  have hd : finrank ℝ E = 2 * finrank ℂ E := finrank_real_of_complex E
  refine ⟨4 * finrank ℂ E * ∫ x in ball (0 : E) 2, ‖x‖ ^ (-1 : ℝ) ∂μ, fun α A hα hK C ↦ ?_⟩
  set c := finrank ℂ E / α
  have hc0 : 0 ≤ c := by positivity
  have hαc : α * c = finrank ℂ E := mul_div_cancel₀ _ hα.ne'
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  -- As `ε ↓ 0`, `e^{-αu_ε}` tends to `(4 / ‖x‖²) ^ n ≥ ‖x‖ ^ (-2n)`.
  obtain ⟨k, hk⟩ := exists_lt_setLIntegral_ball_of_tendsto (μ := μ) (κ := 1)
    (s := -(2 * finrank ℂ E))
    (F := fun k x ↦ Real.exp (-α * logFamily c (1 / ((k : ℝ) + 1)) x))
    (L := fun x ↦ Real.exp (-α * logFamily c 0 x))
    (fun k ↦ (Real.continuous_exp.comp
      (continuous_const.mul (contDiff_logFamily c (hε k)).continuous)).measurable)
    one_pos (by rw [hd]; push_cast; rfl)
    (fun x _ hx0 ↦ by
      have hx2 : ‖x‖ ^ 2 + 0 ≠ 0 := by simpa using hx0
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact (Real.continuous_exp.tendsto _).comp (((((h0.const_add _).log hx2).sub
        ((h0.const_add 4).log (by norm_num))).const_mul c).const_mul (-α)))
    (fun x hx hx0 ↦ by
      have : Real.log ‖x‖ ≤ 0 :=
        Real.log_nonpos (norm_nonneg x) (mem_ball_zero_iff.1 hx).le
      rw [one_mul, Real.rpow_def_of_pos (norm_pos_iff.2 hx0), logFamily, add_zero, add_zero,
        Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      rw [← mul_assoc, neg_mul, hαc]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (finrank ℂ E))
        (Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num))]) C
  refine ⟨logFamily c (1 / ((k : ℝ) + 1)), contDiff_logFamily c (hε k),
    re_leviForm_logFamily_nonneg hc0 (hε k), fun z hz ↦ logFamily_nonpos hc0 (hε k) hz,
    (setLIntegral_ball_le_of_le_mul_rpow_neg_one (by omega) (by positivity)
      fun z hz hz0 ↦ neg_logFamily_le hc0 (hε k) hz hz0).trans (ENNReal.ofReal_le_ofReal ?_), hk⟩
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) hK) hα
  rw [← hαc]
  ring

-- No exponent `α > 0` serves every bound `A`, even with a constant depending on `A`.
example : ¬ ∃ α : ℝ, 0 < α ∧ ∀ A : ℝ, ∃ C : ℝ, ∀ u : E → ℝ, ContDiff ℝ ∞ u →
    (∀ z v, 0 ≤ (leviForm u z v v).re) → (∀ z ∈ ball (0 : E) 2, u z ≤ 0) →
    ∫⁻ z in ball (0 : E) 2, ENNReal.ofReal (-u z) ∂μ ≤ ENNReal.ofReal A →
    ∫⁻ z in ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * u z)) ∂μ ≤ ENNReal.ofReal C := by
  rintro ⟨α, hα, h⟩
  obtain ⟨K, hK⟩ := exists_forall_exists_lt_setLIntegral_exp_neg_mul μ
  obtain ⟨C, hC⟩ := h (K / α)
  obtain ⟨u, hu, hL, hu0, hint, hlt⟩ := hK α (K / α) hα (mul_div_cancel₀ K hα.ne').ge C
  exact hlt.not_ge (hC u hu hL hu0 hint)

end Plurisubharmonic

section Subharmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The function `-(‖x‖² + ε) ^ (-1/2)` has nonnegative Laplacian in dimension at least three. -/
private theorem laplacian_neg_rpow_nonneg (hE : 3 ≤ finrank ℝ E) {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ Δ (fun y : E ↦ -(‖y‖ ^ 2 + ε) ^ (-(1 / 2) : ℝ)) x := by
  have hE' : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have hpos (t : ℝ) (ht : -ε < t) : 0 < t + ε := by linarith
  have hx : -ε < ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
  have h1 (t : ℝ) (ht : -ε < t) : HasDerivAt (fun t : ℝ ↦ -(t + ε) ^ (-(1 / 2) : ℝ))
      (1 / 2 * (t + ε) ^ (-(3 / 2) : ℝ)) t := by
    refine (((hasDerivAt_id t).add_const ε).rpow_const (p := -(1 / 2))
      (.inl (hpos t ht).ne')).neg.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * (t + ε) ^ (-(3 / 2) : ℝ))
      (-(3 / 4) * (‖x‖ ^ 2 + ε) ^ (-(5 / 2) : ℝ)) (‖x‖ ^ 2) := by
    refine ((((hasDerivAt_id (‖x‖ ^ 2)).add_const ε).rpow_const (p := -(3 / 2))
      (.inl (hpos _ hx).ne')).const_mul (1 / 2)).congr_deriv ?_
    norm_num
    ring
  have hd : deriv (fun t : ℝ ↦ -(t + ε) ^ (-(1 / 2) : ℝ)) =ᶠ[𝓝 (‖x‖ ^ 2)]
      fun t ↦ 1 / 2 * (t + ε) ^ (-(3 / 2) : ℝ) := by
    filter_upwards [lt_mem_nhds hx] with t ht using (h1 t ht).deriv
  have hρ : ContDiffAt ℝ 2 (fun t : ℝ ↦ -(t + ε) ^ (-(1 / 2) : ℝ)) (‖x‖ ^ 2) :=
    ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (hpos _ hx).ne').neg
  have hsplit : (‖x‖ ^ 2 + ε) ^ (-(3 / 2) : ℝ) =
      (‖x‖ ^ 2 + ε) ^ (-(5 / 2) : ℝ) * (‖x‖ ^ 2 + ε) := by
    rw [← Real.rpow_add_one (hpos _ hx).ne']
    norm_num
  rw [hρ.laplacian_comp_norm_sq, hd.deriv_eq, h2.deriv, (h1 _ hx).deriv, hsplit]
  have hP : 0 ≤ (‖x‖ ^ 2 + ε) ^ (-(5 / 2) : ℝ) := by positivity
  have hQ : 0 ≤ finrank ℝ E * (‖x‖ ^ 2 + ε) - 3 * ‖x‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hE' (hpos _ hx).le]
  calc (0 : ℝ) ≤ (‖x‖ ^ 2 + ε) ^ (-(5 / 2) : ℝ) *
        (finrank ℝ E * (‖x‖ ^ 2 + ε) - 3 * ‖x‖ ^ 2) := mul_nonneg hP hQ
    _ = _ := by ring

/-- **Subharmonic is not enough.** On a real inner product space of dimension at least three there
is a bound `A` such that for every `α > 0` the integrals `∫_{B(0,1)} e^{-αu}` are unbounded over the
smooth functions `u ≤ 0` with nonnegative Laplacian and `∫_{B(0,2)} (-u) ≤ A`. So in
`TauCeti.exists_setLIntegral_exp_neg_mul_le_of_plurisubharmonic` positivity of the Levi form
cannot be weakened to positivity of the Laplacian once the complex dimension is at least two. -/
theorem exists_forall_exists_laplacian_nonneg_lt_setLIntegral_exp_neg_mul [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 3 ≤ finrank ℝ E) :
    ∃ A : ℝ, ∀ α : ℝ, 0 < α → ∀ C : ℝ, ∃ u : E → ℝ, ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ Δ u x) ∧
      (∀ x, u x ≤ 0) ∧ ∫⁻ x in ball (0 : E) 2, ENNReal.ofReal (-u x) ∂μ ≤ ENNReal.ofReal A ∧
      ENNReal.ofReal C < ∫⁻ x in ball (0 : E) 1, ENNReal.ofReal (Real.exp (-α * u x)) ∂μ := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E
  have hε (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hcd (k : ℕ) :
      ContDiff ℝ ∞ fun x : E ↦ -(‖x‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (-(1 / 2) : ℝ) :=
    (((contDiff_norm_sq ℝ).add contDiff_const).rpow_const_of_ne fun x ↦ by positivity).neg
  have hinv (x : E) : (‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) = ‖x‖ ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  refine ⟨1 * ∫ x in ball (0 : E) 2, ‖x‖ ^ (-1 : ℝ) ∂μ, fun α hα C ↦ ?_⟩
  -- As `ε ↓ 0`, `e^{-αu_ε}` tends to `e^{α / ‖x‖} ≥ (α / ‖x‖) ^ d / d!`.
  obtain ⟨k, hk⟩ := exists_lt_setLIntegral_ball_of_tendsto (μ := μ) (κ := α ^ d / d.factorial)
    (s := -d)
    (F := fun k x ↦ Real.exp (-α * -(‖x‖ ^ 2 + 1 / ((k : ℝ) + 1)) ^ (-(1 / 2) : ℝ)))
    (L := fun x ↦ Real.exp (-α * -(‖x‖ ^ 2 + 0) ^ (-(1 / 2) : ℝ)))
    (fun k ↦ by fun_prop)
    (by positivity) le_rfl
    (fun x _ hx0 ↦ (Real.continuous_exp.tendsto _).comp
      (((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add _).rpow_const
        (.inl (by simpa using hx0))).neg).const_mul (-α)))
    (fun x _ hx0 ↦ by
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      rw [add_zero, hinv, neg_mul_neg, Real.rpow_neg_one, Real.rpow_neg hpos.le, Real.rpow_natCast]
      refine le_trans (le_of_eq ?_)
        (Real.pow_div_factorial_le_exp (α * ‖x‖⁻¹) (by positivity) d)
      rw [mul_pow, inv_pow]
      ring) C
  refine ⟨_, hcd k, laplacian_neg_rpow_nonneg hE (hε k),
    fun x ↦ neg_nonpos.2 (by positivity),
    setLIntegral_ball_le_of_le_mul_rpow_neg_one (by omega) zero_le_one fun x _ hx0 ↦ ?_, hk⟩
  rw [neg_neg, one_mul, ← hinv]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hε k]) (by norm_num)

-- The counterexample on `ℂ²`, a real inner product space of dimension four.
attribute [local instance] InnerProductSpace.complexToReal in
example : ∃ A : ℝ, ∀ α : ℝ, 0 < α → ∀ C : ℝ, ∃ u : EuclideanSpace ℂ (Fin 2) → ℝ,
    ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ Δ u x) ∧ (∀ x, u x ≤ 0) ∧
      ∫⁻ x in ball (0 : EuclideanSpace ℂ (Fin 2)) 2, ENNReal.ofReal (-u x) ≤ ENNReal.ofReal A ∧
      ENNReal.ofReal C <
        ∫⁻ x in ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ENNReal.ofReal (Real.exp (-α * u x)) :=
  exists_forall_exists_laplacian_nonneg_lt_setLIntegral_exp_neg_mul volume
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; norm_num)

end Subharmonic

end TauCeti
