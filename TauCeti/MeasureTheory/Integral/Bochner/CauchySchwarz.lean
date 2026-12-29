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
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.HolderEquality

/-!
# The Cauchy–Schwarz inequality for real integrals

For square-integrable real functions `f` and `g`,

`(∫ f g)² ≤ (∫ f²) (∫ g²)`

(`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq`). Mathlib states Hölder's inequality
for real integrals with real exponents and roots
(`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`); this is the squared form for `p = q = 2`,
without roots or sign conditions, as it is used in energy estimates. Applied to `u²` and `v²`,
the Cauchy–Schwarz inequality gives the fourth-moment form `∫ u² v² ≤ √(∫ u⁴) √(∫ v⁴)`
(`TauCeti.integral_sq_mul_sq_le_sqrt_mul_sqrt`). If `fᵢ` and `gᵢ` are square-integrable,
`∫ fᵢ² → 0` and the integrals `∫ gᵢ²` are bounded, then `∫ fᵢ gᵢ → 0`
(`TauCeti.tendsto_integral_mul_of_integral_sq_le`).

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
For any measure, `MeasureTheory.Integrable.sq_integral_norm_pow_succ_le` gives log-convexity of
consecutive absolute moments.

Suppose `w` is positive almost everywhere and both `w v²` and `w⁻¹` are integrable.
If `v` is a.e. strongly measurable, then `(∫ v)² ≤ (∫ w v²) (∫ w⁻¹)`
(`MeasureTheory.AEStronglyMeasurable.integrable_and_sq_integral_le_weighted`).
Even without the measurability assumption on `v`, equality holds exactly when `w v` is
almost everywhere constant (`MeasureTheory.sq_integral_eq_weighted_iff`).
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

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

/-- For square-integrable real functions `f i` and `g i`: if the integrals of `(f i)²` tend to zero
and the integrals of `(g i)²` are bounded, then the integrals of `f i * g i` tend to zero. -/
theorem tendsto_integral_mul_of_integral_sq_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} {f g : ι → α → ℝ} {C : ℝ} (hf : ∀ᶠ i in l, MemLp (f i) 2 μ)
    (hg : ∀ᶠ i in l, MemLp (g i) 2 μ) (hf0 : Tendsto (fun i ↦ ∫ x, f i x ^ 2 ∂μ) l (𝓝 0))
    (hgC : ∀ᶠ i in l, ∫ x, g i x ^ 2 ∂μ ≤ C) :
    Tendsto (fun i ↦ ∫ x, f i x * g i x ∂μ) l (𝓝 0) := by
  refine Real.tendsto_sq_nhds_zero_iff.1 <|
    squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _) ?_ (by simpa using hf0.mul_const C)
  filter_upwards [hf, hg, hgC] with i h1 h2 h3
  exact (sq_integral_mul_le_integral_sq_mul_integral_sq h1 h2).trans
    (mul_le_mul_of_nonneg_left h3 (integral_nonneg fun _ ↦ sq_nonneg _))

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

private theorem weighted_factors {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {v w : α → ℝ} (hv : AEStronglyMeasurable v μ)
    (hpos : ∀ᵐ x ∂μ, 0 < w x) (hE : Integrable (fun x ↦ w x * v x ^ 2) μ)
    (hinv : Integrable (fun x ↦ (w x)⁻¹) μ) :
    ∃ f g : α → ℝ, MemLp f 2 μ ∧ MemLp g 2 μ ∧ (fun x ↦ f x * g x) =ᵐ[μ] v ∧
      (fun x ↦ f x ^ 2) =ᵐ[μ] (fun x ↦ w x * v x ^ 2) ∧
      (fun x ↦ g x ^ 2) =ᵐ[μ] fun x ↦ (w x)⁻¹ := by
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
  exact ⟨f, g, hf₂, hg₂, hfg, hf_sq, hg_sq⟩

/-- If `v` is almost everywhere strongly measurable and `w` is positive almost everywhere,
integrability of `w * v²` and `w⁻¹` implies integrability of `v`. The square of the integral of `v`
is at most the product of the integrals of `w * v²` and `w⁻¹`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_and_sq_integral_le_weighted
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {v w : α → ℝ} (hv : AEStronglyMeasurable v μ)
    (hpos : ∀ᵐ x ∂μ, 0 < w x) (hE : Integrable (fun x ↦ w x * v x ^ 2) μ)
    (hinv : Integrable (fun x ↦ (w x)⁻¹) μ) :
    Integrable v μ ∧ (∫ x, v x ∂μ) ^ 2 ≤ (∫ x, w x * v x ^ 2 ∂μ) * ∫ x, (w x)⁻¹ ∂μ := by
  obtain ⟨f, g, hf₂, hg₂, hfg, hf_sq, hg_sq⟩ := weighted_factors hv hpos hE hinv
  refine ⟨(hf₂.integrable_mul hg₂).congr hfg, ?_⟩
  simpa only [integral_congr_ae hfg, integral_congr_ae hf_sq, integral_congr_ae hg_sq]
    using sq_integral_mul_le_integral_sq_mul_integral_sq hf₂ hg₂

private theorem exists_mul_eq_const_of_weighted_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {v w : α → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (hE : Integrable (fun x ↦ w x * v x ^ 2) μ) (hinv : Integrable (fun x ↦ (w x)⁻¹) μ)
    (hne : (∫ x, v x ∂μ) ≠ 0)
    (heq : (∫ x, v x ∂μ) ^ 2 = (∫ x, w x * v x ^ 2 ∂μ) * (∫ x, (w x)⁻¹ ∂μ)) :
    ∃ k : ℝ, ∀ᵐ x ∂μ, w x * v x = k := by
  have hv : AEStronglyMeasurable v μ := of_not_not fun h ↦ hne (integral_non_aestronglyMeasurable h)
  obtain ⟨f, g, hf, hg, hfg, hf_sq, hg_sq⟩ := weighted_factors hv hpos hE hinv
  have hn : ¬ (fun x ↦ f x * g x) =ᵐ[μ] 0 := fun h ↦
    hne (by simpa using integral_congr_ae (hfg.symm.trans h))
  have hf0 : ¬ f =ᵐ[μ] 0 := fun h ↦ hn (h.mono fun x hx ↦ by simp [hx])
  have hg0 : ¬ g =ᵐ[μ] 0 := fun h ↦ hn (h.mono fun x hx ↦ by simp [hx])
  -- Hölder gives proportional squares and a common sign for the product.
  have h := eNorm_integral_mul_eq_iff Real.HolderConjugate.two_two (by simpa using hg :
    MemLp g (.ofReal 2) μ) hf0 hg0
  simp only [ENNReal.ofReal_ofNat, hf.eLpNorm_two_eq_ofReal_sqrt_integral,
    hg.eLpNorm_two_eq_ofReal_sqrt_integral, Real.norm_eq_abs, Real.rpow_two, sq_abs,
    integral_congr_ae hfg, integral_congr_ae hf_sq, integral_congr_ae hg_sq] at h
  have hEpos : 0 ≤ ∫ x, w x * v x ^ 2 ∂μ :=
    integral_nonneg_of_ae (hpos.mono fun _ hx ↦ mul_nonneg hx.le (sq_nonneg _))
  obtain ⟨⟨c, -, hprop⟩, hs⟩ := h.mp (by
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul hEpos, ← heq, Real.sqrt_sq_eq_abs])
  have habs : ∀ᵐ x ∂μ, |w x * v x| = Real.sqrt c := by
    filter_upwards [hpos, hf_sq, hg_sq, hprop] with x hx hfx hgx hcx
    have hsquare : (w x * v x) ^ 2 = c := by
      calc
        _ = w x * (w x * v x ^ 2) := by ring
        _ = w x * (c * (w x)⁻¹) := by rw [← hfx, hcx, hgx]
        _ = c := by field_simp
    rw [← Real.sqrt_sq_eq_abs, hsquare]
  rcases hs with hs | hs
  · refine ⟨Real.sqrt c, ?_⟩
    filter_upwards [hpos, hfg, hs, habs] with x hx he hsx ha
    rwa [abs_of_nonneg (mul_nonneg hx.le (he ▸ hsx : 0 ≤ v x))] at ha
  · refine ⟨-Real.sqrt c, ?_⟩
    filter_upwards [hpos, hfg, hs, habs] with x hx he hsx ha
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx.le (he ▸ hsx : v x ≤ 0))] at ha
    exact neg_eq_iff_eq_neg.mp ha

/-- Suppose `w` is positive almost everywhere and both `w v²` and `w⁻¹` are integrable.
Equality in weighted Cauchy–Schwarz holds exactly when `w v` is almost everywhere constant
with value `(∫ v) / (∫ w⁻¹)`. If `v` is not almost everywhere strongly measurable, both sides
of the equivalence are false. -/
theorem _root_.MeasureTheory.sq_integral_eq_weighted_iff
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {v w : α → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < w x)
    (hE : Integrable (fun x ↦ w x * v x ^ 2) μ) (hinv : Integrable (fun x ↦ (w x)⁻¹) μ) :
    (∫ x, v x ∂μ) ^ 2 = (∫ x, w x * v x ^ 2 ∂μ) * (∫ x, (w x)⁻¹ ∂μ) ↔
      ∀ᵐ x ∂μ, w x * v x = (∫ t, v t ∂μ) / ∫ t, (w t)⁻¹ ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  have hL : (∫ x, (w x)⁻¹ ∂μ) ≠ 0 := by
    have h := setIntegral_pos_of_ae_pos (s := Set.univ) (by simpa using hμ) hinv.integrableOn
      (by simpa using hpos)
    rw [Measure.restrict_univ] at h
    exact h.ne'
  constructor
  · intro heq
    by_cases hne : (∫ x, v x ∂μ) = 0
    · rw [hne, zero_pow two_ne_zero] at heq
      have hE0 := (integral_eq_zero_iff_of_nonneg_ae
        (hpos.mono fun _ hx ↦ mul_nonneg hx.le (sq_nonneg _)) hE).1
          ((mul_eq_zero.1 heq.symm).resolve_right hL)
      filter_upwards [hE0] with x hx
      simp only [Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff two_ne_zero] at hx
      simpa [hne] using hx
    obtain ⟨k, hk⟩ := exists_mul_eq_const_of_weighted_eq hpos hE hinv hne heq
    have hv : v =ᵐ[μ] fun x ↦ k * (w x)⁻¹ := by
      filter_upwards [hpos, hk] with x hx he
      rw [← he, mul_right_comm, mul_inv_cancel₀ hx.ne', one_mul]
    have hi := integral_congr_ae hv
    rw [integral_const_mul] at hi
    rwa [hi, mul_div_cancel_right₀ _ hL]
  · intro h
    have he : (fun x ↦ w x * v x ^ 2) =ᵐ[μ]
        fun x ↦ ((∫ t, v t ∂μ) / ∫ t, (w t)⁻¹ ∂μ) * v x := by
      filter_upwards [h] with x hx
      rw [sq, ← mul_assoc, hx]
    rw [integral_congr_ae he, integral_const_mul, mul_right_comm, div_mul_cancel₀ _ hL, sq]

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

/-- **Log-convexity of absolute moments.** If the moments of `‖f‖` of orders `n` and `n + 2` are
finite, then `(∫ ‖f‖ ^ (n + 1)) ^ 2 ≤ (∫ ‖f‖ ^ n) * ∫ ‖f‖ ^ (n + 2)`. -/
theorem sq_integral_norm_pow_succ_le {α E : Type*} [MeasurableSpace α] [SeminormedAddGroup E]
    {μ : Measure α} {f : α → E} {n : ℕ} (hn : Integrable (fun x ↦ ‖f x‖ ^ n) μ)
    (hn2 : Integrable (fun x ↦ ‖f x‖ ^ (n + 2)) μ) :
    (∫ x, ‖f x‖ ^ (n + 1) ∂μ) ^ 2 ≤ (∫ x, ‖f x‖ ^ n ∂μ) * ∫ x, ‖f x‖ ^ (n + 2) ∂μ := by
  have hsq (k : ℕ) (x : α) : √(‖f x‖ ^ k) ^ 2 = ‖f x‖ ^ k := Real.sq_sqrt (by positivity)
  have hmem {k : ℕ} (hk : Integrable (fun x ↦ ‖f x‖ ^ k) μ) :
      MemLp (fun x ↦ √(‖f x‖ ^ k)) 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hk.aestronglyMeasurable)).2 (by simpa [hsq])
  have hmul (x : α) : √(‖f x‖ ^ n) * √(‖f x‖ ^ (n + 2)) = ‖f x‖ ^ (n + 1) := by
    have hexp : n + (n + 2) = (n + 1) * 2 := by ring
    rw [← Real.sqrt_mul (by positivity), ← pow_add, hexp,
      pow_mul, Real.sqrt_sq (by positivity)]
  simpa only [hmul, hsq] using TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (hmem hn) (hmem hn2)

end MeasureTheory.Integrable
