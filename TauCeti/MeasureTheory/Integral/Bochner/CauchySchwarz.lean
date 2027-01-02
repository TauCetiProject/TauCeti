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
(`TauCeti.setIntegral_norm_le_sqrt_mul_sqrt`), hence also the integral of a function dominated by
`c ‖F‖` (`TauCeti.abs_setIntegral_le_mul_sqrt`). On a finite measure space the integrals of `f`
against the members `ψ z` of a finite partition of unity satisfy
`(∑ z, |∫ f ψ z dμ|)² ≤ μ(X) ∫ f² dμ`, whatever the number of members
(`TauCeti.sq_sum_abs_integral_mul_le`). For a measure of total mass at most `1`, such as
a probability measure or its restriction to an event, the set-integral form becomes the
first-moment bound `|∫ g dμ| ≤ √(∫ g² dμ)` for `g`
with `g²` integrable (`MeasureTheory.Integrable.abs_integral_le_sqrt_integral_sq`). Its
consequence for absolute moments is `∫ ‖f‖ᵏ dμ ≤ √(∫ ‖f‖²ᵏ dμ)` for `f` with `‖f‖²ᵏ` integrable
(`MeasureTheory.Integrable.integral_norm_pow_le_sqrt_integral_norm_pow_two_mul`).
For any measure, `MeasureTheory.Integrable.sq_integral_norm_pow_succ_le` gives log-convexity of
consecutive absolute moments, and a square-integrable function with nonzero integral has a positive
second moment (`MeasureTheory.MemLp.integral_sq_pos_of_integral_ne_zero`).
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

/-- A square-integrable real function with nonzero integral has a positive second moment. -/
theorem _root_.MeasureTheory.MemLp.integral_sq_pos_of_integral_ne_zero {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) (h : ∫ x, f x ∂μ ≠ 0) :
    0 < ∫ x, f x ^ 2 ∂μ :=
  (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' fun h0 ↦ h <| integral_eq_zero_of_ae <|
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).1 h0).mono
      fun x hx ↦ by simpa using hx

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

/-- **Cauchy–Schwarz for a function localized by a partition of unity.** On a finite measure space
let the functions `ψ z` be nonnegative with sum at most one, almost everywhere. Then the integrals
of `f ∈ L²(μ)` against them satisfy `(∑ z, |∫ f ψ z|)² ≤ μ(X) ∫ f²`. The number of functions does
not enter, and they need not be measurable: an integral that does not exist is zero. -/
theorem sq_sum_abs_integral_mul_le {X ι : Type*} [Fintype ι] {_ : MeasurableSpace X}
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) {ψ : ι → X → ℝ}
    (h0 : ∀ z, 0 ≤ᵐ[μ] ψ z) (hs : ∀ᵐ x ∂μ, ∑ z, ψ z x ≤ 1) :
    (∑ z, |∫ x, f x * ψ z x ∂μ|) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  classical
  let s := Finset.univ.filter fun z ↦ Integrable (fun x ↦ f x * ψ z x) μ
  have hi (z) (hz : z ∈ s) : Integrable (fun x ↦ |f x * ψ z x|) μ := (Finset.mem_filter.1 hz).2.abs
  have hle : ∑ z, |∫ x, f x * ψ z x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    calc _ = ∑ z ∈ s, |∫ x, f x * ψ z x ∂μ| :=
          (Finset.sum_subset s.subset_univ fun z _ hz ↦ by
            rw [integral_undef fun h ↦ hz (Finset.mem_filter.2 ⟨Finset.mem_univ z, h⟩),
              abs_zero]).symm
      _ ≤ ∑ z ∈ s, ∫ x, |f x * ψ z x| ∂μ :=
          Finset.sum_le_sum fun z _ ↦ abs_integral_le_integral_abs
      _ = ∫ x, ∑ z ∈ s, |f x * ψ z x| ∂μ := (integral_finsetSum s hi).symm
      _ ≤ _ := by
          refine integral_mono_ae (integrable_finsetSum s hi) (hf.integrable one_le_two).abs ?_
          filter_upwards [hs, eventually_all.2 h0] with x hx h0x
          simp only [abs_mul, abs_of_nonneg (h0x _), ← Finset.mul_sum]
          exact mul_le_of_le_one_right (abs_nonneg _) ((Finset.sum_le_sum_of_subset_of_nonneg
            s.subset_univ fun z _ _ ↦ h0x z).trans hx)
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hle 2).trans ?_
  simpa only [Measure.restrict_univ, sq_abs] using sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x ↦ |f x|) Set.univ (measure_ne_top μ _) (by simpa using hf.integrable_sq)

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

/-- Cauchy–Schwarz on a set of finite measure, for a function dominated by a square-integrable one:
if `|φ| ≤ c ‖g‖` almost everywhere on `s`, then `|∫ x in s, φ x ∂μ|` is at most
`c * (√(μ.real s) * √(∫ x in s, ‖g x‖ ^ 2 ∂μ))`. -/
theorem abs_setIntegral_le_mul_sqrt {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {s : Set α} (hs : μ s ≠ ⊤) {g : α → G}
    (hg : MemLp g 2 (μ.restrict s)) {φ : α → ℝ} {c : ℝ}
    (h : ∀ᵐ x ∂μ.restrict s, |φ x| ≤ c * ‖g x‖) :
    |∫ x in s, φ x ∂μ| ≤ c * (√(μ.real s) * √(∫ x in s, ‖g x‖ ^ 2 ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hint : Integrable g (μ.restrict s) := hg.integrable one_le_two
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` both functions vanish almost everywhere.
    have hg0 : ∀ᵐ x ∂μ.restrict s, ‖g x‖ = 0 := h.mono fun x hx ↦
      le_antisymm (nonpos_of_mul_nonneg_right ((abs_nonneg _).trans hx) hc) (norm_nonneg _)
    have hφ : ∫ x in s, φ x ∂μ = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [h, hg0] with x hx hx0
      simpa [hx0] using hx
    have hg2 : ∫ x in s, ‖g x‖ ^ 2 ∂μ = 0 := integral_eq_zero_of_ae <| by
      filter_upwards [hg0] with x hx0
      simp [hx0]
    simp [hφ, hg2]
  calc |∫ x in s, φ x ∂μ| ≤ ∫ x in s, c * ‖g x‖ ∂μ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le (hint.norm.const_mul c) h)
    _ = c * ∫ x in s, ‖g x‖ ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_norm_le_sqrt_mul_sqrt hs subset_rfl
        ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)) hc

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
