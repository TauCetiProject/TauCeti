/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# The Cauchy–Schwarz inequality for real integrals

For square-integrable real functions `f` and `g`,

`(∫ f g)² ≤ (∫ f²) (∫ g²)`

(`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`). Mathlib states Hölder's inequality
for real integrals with real exponents and roots
(`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`); this is the squared form for `p = q = 2`,
without roots or sign conditions, as it is used in energy estimates. Applied to `u²` and `v²`,
the Cauchy–Schwarz inequality gives the fourth-moment form `∫ u² v² ≤ √(∫ u⁴) √(∫ v⁴)`
(`TauCeti.integral_sq_mul_sq_le_sqrt_mul_sqrt`).

Against the constant function `1` it gives the set-integral form
`(∫ x in S, f x ∂μ)² ≤ μ(S) ∫ x in S, f x² ∂μ` on a set of finite measure
(`TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq`), which needs only `f²`
to be integrable on `S`. Applied to `|f|`, it bounds the integral of `|f|` over a measurable set
`S` of finite measure by `√(∫ f² dμ) √(μ S)` for `f ∈ L²(μ)`
(`TauCeti.integral_abs_indicator_le_sqrt_mul`), and for a norm-valued function on a subset
`s ⊆ Q` with `μ s < ∞` and `‖F‖²` integrable on `Q`,
`∫ x in s, ‖F x‖ ∂μ ≤ √(μ.real s) * √(∫ x in Q, ‖F x‖ ^ 2 ∂μ)`
(`TauCeti.setIntegral_norm_le_sqrt_mul_sqrt`). For a measure of total mass at most `1`, such as
a probability measure or its restriction to an event, the set-integral form becomes the
first-moment bound `|∫ g dμ| ≤ √(∫ g² dμ)` for `g`
with `g²` integrable (`MeasureTheory.Integrable.abs_integral_le_sqrt_integral_sq`). Its
consequence for absolute moments is `∫ ‖f‖ᵏ dμ ≤ √(∫ ‖f‖²ᵏ dμ)` for `f` with `‖f‖²ᵏ` integrable
(`MeasureTheory.Integrable.integral_norm_pow_le_sqrt_integral_norm_pow_two_mul`).

Against an almost everywhere nonnegative weight `k` of positive mass, for a function `w` with
values in a real normed space and `k • w` integrable, `‖∫ k • w‖² / ∫ k ≤ ∫⁻ k ‖w‖²`
(`TauCeti.ofReal_norm_integral_smul_sq_div_le_lintegral`).
-/

public section

open MeasureTheory

namespace TauCeti

/-- **The Cauchy–Schwarz inequality** `(∫ f g)² ≤ (∫ f²) (∫ g²)` for square-integrable real
functions. -/
theorem sq_integral_mul_le_integral_sq_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x ↦ abs_nonneg (f x))
    (Filter.Eventually.of_forall fun x ↦ abs_nonneg (g x))
    (by simpa [Real.norm_eq_abs] using hf.norm) (by simpa [Real.norm_eq_abs] using hg.norm)
  have hF : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hG : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
  calc (∫ x, f x * g x ∂μ) ^ 2 = |∫ x, f x * g x ∂μ| ^ 2 := (sq_abs _).symm
    _ ≤ (∫ x, |f x| * |g x| ∂μ) ^ 2 := by
        gcongr
        calc |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
          _ = ∫ x, |f x| * |g x| ∂μ := by simp_rw [abs_mul]
    _ ≤ (√(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun x ↦ by positivity) h 2
    _ = (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
        rw [mul_pow, Real.sq_sqrt hF, Real.sq_sqrt hG]

/-- **The Cauchy–Schwarz inequality for products of squares**,
`∫ u² v² ≤ √(∫ u⁴) √(∫ v⁴)`, for real functions with integrable fourth powers. -/
theorem integral_sq_mul_sq_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hu4 : Integrable (fun x ↦ u x ^ 4) μ) (hv4 : Integrable (fun x ↦ v x ^ 4) μ) :
    ∫ x, u x ^ 2 * v x ^ 2 ∂μ ≤ √(∫ x, u x ^ 4 ∂μ) * √(∫ x, v x ^ 4 ∂μ) := by
  have h := sq_integral_mul_le_integral_sq_mul_integral_sq
    ((memLp_two_iff_integrable_sq (f := fun x ↦ u x ^ 2) (by fun_prop)).2
      (by simpa only [← pow_mul] using hu4))
    ((memLp_two_iff_integrable_sq (f := fun x ↦ v x ^ 2) (by fun_prop)).2
      (by simpa only [← pow_mul] using hv4))
  simp only [← pow_mul] at h
  rw [← Real.sqrt_mul (integral_nonneg fun x ↦ by positivity)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

/-- If `v` is almost everywhere strongly measurable and `w` is positive almost everywhere,
integrability of `w * v²` and `w⁻¹` implies integrability of `v`. The square of the integral of `v`
is at most the product of the integrals of `w * v²` and `w⁻¹`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_and_sq_integral_le_weighted
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {v w : α → ℝ} (hv : AEStronglyMeasurable v μ)
    (hpos : ∀ᵐ x ∂μ, 0 < w x) (hE : Integrable (fun x ↦ w x * v x ^ 2) μ)
    (hinv : Integrable (fun x ↦ (w x)⁻¹) μ) :
    Integrable v μ ∧ (∫ x, v x ∂μ) ^ 2 ≤ (∫ x, w x * v x ^ 2 ∂μ) * ∫ x, (w x)⁻¹ ∂μ := by
  let f (x : α) := Real.sqrt (w x) * v x
  let g (x : α) := (Real.sqrt (w x))⁻¹
  have hw : AEMeasurable w μ := aemeasurable_inv_iff.mp hinv.aemeasurable
  have hf_sq : (fun x ↦ f x ^ 2) =ᵐ[μ] fun x ↦ w x * v x ^ 2 := by
    filter_upwards [hpos] with x hx
    simp [f, mul_pow, Real.sq_sqrt hx.le]
  have hg_sq : (fun x ↦ g x ^ 2) =ᵐ[μ] fun x ↦ (w x)⁻¹ := by
    filter_upwards [hpos] with x hx
    simp [g, inv_pow, Real.sq_sqrt hx.le]
  have hfg : (fun x ↦ f x * g x) =ᵐ[μ] v := by
    filter_upwards [hpos] with x hx
    dsimp [f, g]
    rw [mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne', one_mul]
  have hroot := hw.sqrt
  have hf₂ : MemLp f 2 μ := (memLp_two_iff_integrable_sq
    (hroot.aestronglyMeasurable.mul hv)).2 (hE.congr hf_sq.symm)
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hroot.inv.aestronglyMeasurable).2
    (hinv.congr hg_sq.symm)
  refine ⟨(hf₂.integrable_mul hg₂).congr hfg, ?_⟩
  simpa only [integral_congr_ae hfg, integral_congr_ae hf_sq, integral_congr_ae hg_sq]
    using sq_integral_mul_le_integral_sq_mul_integral_sq hf₂ hg₂

/-- Cauchy--Schwarz for a real-valued set integral over a set of finite measure, in squared form.
Only `f²` needs to be integrable on `S`. -/
theorem sq_setIntegral_le_measureReal_mul_setIntegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (f : Ω → ℝ) (S : Set Ω) (hS_top : μ S ≠ ⊤)
    (hf_sq : IntegrableOn (fun x => f x ^ 2) S μ) :
    (∫ x in S, f x ∂μ) ^ 2 ≤ μ.real S * ∫ x in S, f x ^ 2 ∂μ := by
  by_cases hf : AEStronglyMeasurable f (μ.restrict S)
  · have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS_top
    have h := sq_integral_mul_le_integral_sq_mul_integral_sq
      ((memLp_two_iff_integrable_sq hf).2 hf_sq) (memLp_const (1 : ℝ))
    simpa [mul_comm] using h
  · rw [integral_non_aestronglyMeasurable hf]
    simpa using mul_nonneg measureReal_nonneg (integral_nonneg fun x => sq_nonneg (f x))

/-- Cauchy–Schwarz on a set of finite measure: for `f ∈ L²(μ)` and a measurable set `s` with
`μ s < ∞`, the integral of `|f|` over `s` is at most `√(∫ f² dμ) √(μ s)`. -/
theorem integral_abs_indicator_le_sqrt_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∫ x, |s.indicator f x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(μ.real s) := by
  have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := μ) (fun x ↦ |f x|) s hμs
    (by simpa only [sq_abs] using hf.integrable_sq.integrableOn)
  have hsq : ∫ x in s, |f x| ^ 2 ∂μ ≤ ∫ x, f x ^ 2 ∂μ := by
    simpa only [sq_abs] using
      setIntegral_le_integral hf.integrable_sq (ae_of_all _ fun x ↦ sq_nonneg (f x))
  have heq : ∫ x, |s.indicator f x| ∂μ = ∫ x in s, |f x| ∂μ := by
    rw [← integral_indicator hs]
    congr 1 with x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq, mul_comm, ← Real.sqrt_mul measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le (hcs.trans (by gcongr))

/-- Cauchy–Schwarz for the set integral of `‖F‖` over a finite-measure subset `s ⊆ Q`:
`∫ x in s, ‖F x‖ ∂μ ≤ √(μ.real s) * √(∫ x in Q, ‖F x‖ ^ 2 ∂μ)`. -/
theorem setIntegral_norm_le_sqrt_mul_sqrt {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    {μ : Measure Ω} {s Q : Set Ω} {F : Ω → E} (hs : μ s ≠ ⊤) (hsQ : s ⊆ Q)
    (hF : IntegrableOn (fun x => ‖F x‖ ^ 2) Q μ) :
    ∫ x in s, ‖F x‖ ∂μ ≤ √(μ.real s) * √(∫ x in Q, ‖F x‖ ^ 2 ∂μ) := by
  have hcs := sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := μ)
    (fun x => ‖F x‖) s hs (hF.mono_set hsQ)
  have hmono : ∫ x in s, ‖F x‖ ^ 2 ∂μ ≤ ∫ x in Q, ‖F x‖ ^ 2 ∂μ :=
    setIntegral_mono_set hF (ae_of_all _ fun x => sq_nonneg ‖F x‖) (ae_of_all _ fun _ hx => hsQ hx)
  rw [← Real.sqrt_mul measureReal_nonneg]
  exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left hmono measureReal_nonneg))

/-- **Cauchy–Schwarz against a weight.** For an almost everywhere nonnegative weight `k` of
positive total mass `R = ∫ k` and a function `w` with values in a real normed space such that
`k • w` is integrable, `‖∫ k • w‖² / R ≤ ∫⁻ k ‖w‖²`. Since `‖∫ k • w‖ ≤ m = ∫ k ‖w‖`, it follows
with `c = m / R` by integrating `k (2 c ‖w‖ - c²) ≤ k ‖w‖²`. -/
theorem ofReal_norm_integral_smul_sq_div_le_lintegral {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : α → ℝ} {w : α → E}
    (hk : 0 ≤ᵐ[μ] k) (hkw : Integrable (fun a ↦ k a • w a) μ) (hR : 0 < ∫ a, k a ∂μ) :
    ENNReal.ofReal (‖∫ a, k a • w a ∂μ‖ ^ 2 / ∫ a, k a ∂μ) ≤
      ∫⁻ a, ENNReal.ofReal (k a * ‖w a‖ ^ 2) ∂μ := by
  set R := ∫ a, k a ∂μ
  have hki : Integrable k μ := Integrable.of_integral_ne_zero hR.ne'
  have hnorm : (fun a ↦ ‖k a • w a‖) =ᵐ[μ] fun a ↦ k a * ‖w a‖ :=
    hk.mono fun a ha ↦ by simp only [norm_smul, Real.norm_of_nonneg ha]
  have hkn : Integrable (fun a ↦ k a * ‖w a‖) μ := hkw.norm.congr hnorm
  set m := ∫ a, k a * ‖w a‖ ∂μ
  set c := m / R
  have hV : ‖∫ a, k a • w a ∂μ‖ ≤ m :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae hnorm)
  have hint : ∫ a, (2 * c * (k a * ‖w a‖) - k a * c ^ 2) ∂μ = m ^ 2 / R := by
    rw [integral_sub (hkn.const_mul _) (hki.mul_const _), integral_const_mul, integral_mul_const]
    change 2 * c * m - R * c ^ 2 = _
    simp only [c]
    field_simp
    ring
  calc ENNReal.ofReal (‖∫ a, k a • w a ∂μ‖ ^ 2 / R) ≤ ENNReal.ofReal (m ^ 2 / R) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hV 2) hR.le)
    _ ≤ ∫⁻ a, ENNReal.ofReal (k a * ‖w a‖ ^ 2) ∂μ := by
      rw [← hint]
      refine MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
        (lintegral_mono_ae (hk.mono fun a ha ↦ ENNReal.ofReal_le_ofReal ?_))
      -- `2 c ‖w‖ - c² ≤ ‖w‖²` since `(‖w‖ - c)² ≥ 0`.
      nlinarith [mul_nonneg ha (sq_nonneg (‖w a‖ - c))]

end TauCeti

namespace MeasureTheory.Integrable

/-- For a measure of total mass at most `1`, the absolute value of the mean of a real function with
integrable square is at most the square root of its second moment. -/
theorem abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable (fun x => g x ^ 2) μ) (hμ : μ Set.univ ≤ 1) :
    |∫ x, g x ∂μ| ≤ √(∫ x, g x ^ 2 ∂μ) := by
  apply Real.abs_le_sqrt
  have h := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq g Set.univ
    (hμ.trans_lt ENNReal.one_lt_top).ne hg.integrableOn
  rw [Measure.restrict_univ] at h
  exact h.trans (mul_le_of_le_one_left (integral_nonneg fun x => sq_nonneg _)
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])))

/-- For a measure of total mass at most `1`, the `k`-th absolute moment of a function is at most
the square root of its `2k`-th absolute moment, provided `‖f‖ ^ (2 * k)` is integrable. -/
theorem integral_norm_pow_le_sqrt_integral_norm_pow_two_mul {Ω E : Type*} [MeasurableSpace Ω]
    [Norm E] {μ : Measure Ω} {f : Ω → E} {k : ℕ}
    (hf : Integrable (fun x => ‖f x‖ ^ (2 * k)) μ) (hμ : μ Set.univ ≤ 1) :
    ∫ x, ‖f x‖ ^ k ∂μ ≤ √(∫ x, ‖f x‖ ^ (2 * k) ∂μ) := by
  simp only [pow_mul'] at hf ⊢
  exact le_of_abs_le (hf.abs_integral_le_sqrt_integral_sq hμ)

end MeasureTheory.Integrable
