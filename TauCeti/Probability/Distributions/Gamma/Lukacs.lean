/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Beta
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Lukacs' characterization of the gamma law

For independent, almost surely positive random variables `X` and `Y`, with `X` not almost surely
constant, the ratio `X / (X + Y)` is independent of the sum `X + Y` if and only if `X` and `Y` are
gamma distributed with a common rate (`TauCeti.Probability.indepFun_div_add_add_iff`). The
backward direction is the gamma–beta factorization
`TauCeti.Probability.indepFun_div_add_of_hasLaw_gammaMeasure`; this file proves the forward
direction, `TauCeti.Probability.exists_hasLaw_gammaMeasure_of_indepFun_div_add`.

Only `X` is assumed non-degenerate. If both variables are constant the ratio is constant, hence
independent of everything; if `X` is not constant, neither is the ratio, and this is all the proof
uses.

## Proof

Write `U = X + Y`, `V = X / U`, `c = E V` and `d = E V²`. For `t < 0` all exponential moments
`E[Zⁿ exp (t Z)]` of `Z ∈ {X, Y, U}` are finite. Since `Xⁿ exp (t U) = Vⁿ · Uⁿ exp (t U)`, the
independence of `V` and `U` and of `X` and `Y` give
`E[Xⁿ exp (t X)] · E[exp (t Y)] = E[Vⁿ] · E[Uⁿ exp (t U)]`.
Dividing by the moment-generating function `E[exp (t U)] = E[exp (t X)] E[exp (t Y)]`, the cases
`n = 1, 2` express the first two derivatives of the cumulant-generating functions
`x = cgf X` and `w = cgf U` on `(-∞, 0)`:
`x' = c w'` and `x'' + x'² = d (w'' + w'²)`. Differentiating the first, `x'' = c w''`, so
`(c - d) w'' = (d - c²) w'²`. Here `c - d = E[V (1 - V)] > 0`, and `d - c² = Var V > 0` because a
constant ratio would make `X` a multiple of the independent `Y`, hence constant. So
`w'' = κ w'²` with `κ > 0`, and `1 / w'` is affine: `1 / w'(t) = α - κ t`. The case `α = 0` would
make `w` unbounded above near `0`, against `w ≤ 0`; so `α > 0`, and with `w(0⁻) = 0` this gives
`w(t) = -κ⁻¹ log (1 - t / r)` for `r = α / κ`. Then `cgf X = c w` and `cgf Y = (1 - c) w` are the
cumulant-generating functions of gamma laws of rate `r`, and a finite measure on `[0, ∞)` is
determined by its moment-generating function on `(-∞, 0)`
(`TauCeti.Measure.ext_of_mgf_eqOn_Iio`).

## References

* E. Lukacs, *A characterization of the gamma distribution*, Ann. Math. Statist. 26 (1955),
  319–324.
* R. Ger, J. Misiewicz, J. Wesołowski, *The Lukacs theorem and the Olkin–Baker equation*,
  arXiv:1112.1226 (2012), §1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace TauCeti.Probability

/-! ### Two facts about functions on the negative half-line -/

/-- Two functions differentiable on `(-∞, 0)` with equal derivatives there and the same limit `0`
at `0⁻` coincide on `(-∞, 0)`. -/
private lemma eqOn_Iio_of_deriv_eq {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Iio 0))
    (hg : DifferentiableOn ℝ g (Iio 0)) (hfg : EqOn (deriv f) (deriv g) (Iio 0))
    (hf0 : Tendsto f (𝓝[<] 0) (𝓝 0)) (hg0 : Tendsto g (𝓝[<] 0) (𝓝 0)) :
    EqOn f g (Iio 0) := by
  obtain ⟨a, ha⟩ := isOpen_Iio.exists_eq_add_of_deriv_eq isPreconnected_Iio hf hg hfg
  have ha0 : a = 0 := by
    have h : Tendsto f (𝓝[<] 0) (𝓝 (0 + a)) :=
      (hg0.add_const a).congr' (eventuallyEq_nhdsWithin_of_eqOn ha).symm
    simpa using tendsto_nhds_unique h hf0
  intro t ht
  simpa [ha0] using ha ht

/-- **The Riccati equation `u' = κ u²` on `(-∞, 0)`.** A positive solution `u` with `κ > 0`
has an affine reciprocal `1 / u t = α - κ t`, and `α ≥ 0`. -/
private lemma exists_deriv_eq_inv_of_deriv_deriv_eq {w : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hw' : DifferentiableOn ℝ (deriv w) (Iio 0)) (hpos : ∀ t < 0, 0 < deriv w t)
    (hode : ∀ t < 0, deriv (deriv w) t = k * deriv w t ^ 2) :
    ∃ α, 0 ≤ α ∧ ∀ t < 0, deriv w t = (α - k * t)⁻¹ := by
  -- `1 / w' + k t` has derivative `0`, so `1 / w'` is affine.
  have hinv : ∀ t < 0, HasDerivAt (fun s ↦ (deriv w s)⁻¹ + k * s) 0 t := by
    intro t ht
    have h1 := (hw'.differentiableAt (isOpen_Iio.mem_nhds ht)).hasDerivAt.inv (hpos t ht).ne'
    refine (h1.add ((hasDerivAt_id' t).const_mul k)).congr_deriv ?_
    have := (hpos t ht).ne'
    rw [hode t ht]
    field_simp
    ring
  obtain ⟨α, hα⟩ := isOpen_Iio.exists_is_const_of_deriv_eq_zero isPreconnected_Iio
    (fun t ht ↦ (hinv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hinv t ht).deriv)
  have hu : ∀ t < 0, deriv w t = (α - k * t)⁻¹ := fun t ht ↦ by
    rw [← inv_inv (deriv w t)]
    congr 1
    linarith [hα t ht]
  have hαk : ∀ t < 0, 0 < α - k * t := fun t ht ↦ by
    simpa [hu t ht] using hpos t ht
  refine ⟨α, ?_, hu⟩
  by_contra! h
  have h1 := hαk (α / (2 * k)) (div_neg_of_neg_of_pos h (by positivity))
  have h2 : k * (α / (2 * k)) = α / 2 := by
    field_simp
  linarith

/-- **Integration of `w'' = κ w'²` on `(-∞, 0)`.** If `w` is increasing, nonpositive and tends to
`0` at `0⁻`, and solves `w'' = κ w'²` with `κ > 0`, then `w t = -κ⁻¹ log (1 - t / r)` for some
`r > 0`: `w` is the cumulant-generating function of a gamma law of shape `κ⁻¹` and rate `r`. -/
private lemma exists_eq_neg_mul_log_of_deriv_deriv_eq {w : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hw : DifferentiableOn ℝ w (Iio 0)) (hw' : DifferentiableOn ℝ (deriv w) (Iio 0))
    (hpos : ∀ t < 0, 0 < deriv w t) (hle : ∀ t < 0, w t ≤ 0)
    (h0 : Tendsto w (𝓝[<] 0) (𝓝 0))
    (hode : ∀ t < 0, deriv (deriv w) t = k * deriv w t ^ 2) :
    ∃ r > 0, ∀ t < 0, w t = -k⁻¹ * log (1 - t / r) := by
  obtain ⟨α, hα0, hu⟩ := exists_deriv_eq_inv_of_deriv_deriv_eq hk hw' hpos hode
  have hαk : ∀ t < 0, 0 < α - k * t := fun t ht ↦ by
    simpa [hu t ht] using hpos t ht
  rcases hα0.eq_or_lt with rfl | hα
  · -- If `α = 0`, then `w t = C - k⁻¹ log (-t)` is unbounded above near `0`.
    exfalso
    obtain ⟨C, hC⟩ := isOpen_Iio.exists_eq_add_of_deriv_eq (g := fun t ↦ -k⁻¹ * log (-t))
      isPreconnected_Iio hw
      (fun t ht ↦ (((hasDerivAt_neg t).log (neg_ne_zero.mpr (ne_of_lt ht))).const_mul
        (-k⁻¹)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ≠ 0 := ne_of_lt ht
        rw [(((hasDerivAt_neg t).log (neg_ne_zero.mpr ht')).const_mul (-k⁻¹)).deriv, hu t ht]
        field_simp
        ring)
    set t₀ := -exp (-(k * (|C| + 1)))
    have ht₀ : t₀ < 0 := neg_lt_zero.mpr (exp_pos _)
    have h := hle t₀ ht₀
    rw [hC ht₀] at h
    simp only [t₀, neg_neg, log_exp] at h
    field_simp at h
    linarith [neg_abs_le C]
  · refine ⟨α / k, div_pos hα hk, fun t ht ↦ ?_⟩
    have hg : ∀ s < 0, HasDerivAt (fun s ↦ -k⁻¹ * log (1 - s / (α / k)))
        (-k⁻¹ * ((-(1 / (α / k))) / (1 - s / (α / k)))) s := fun s hs ↦ by
      have hpos : 0 < 1 - s / (α / k) := by
        have := div_neg_of_neg_of_pos hs (div_pos hα hk)
        linarith
      convert ((((hasDerivAt_id' s).div_const (α / k)).const_sub 1).log hpos.ne').const_mul
        (-k⁻¹) using 2
    refine eqOn_Iio_of_deriv_eq hw
      (fun s hs ↦ (hg s hs).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_) h0 ?_ ht
    · rw [(hg s hs).deriv, hu s hs]
      have := (hαk s hs).ne'
      field_simp
    · have hc : ContinuousAt (fun s ↦ -k⁻¹ * log (1 - s / (α / k))) 0 :=
        (continuousAt_const.sub (continuousAt_id.div_const _)).log (by simp) |>.const_mul _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Exponential moments of a nonnegative variable on the negative half-line -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ}

/-- The cumulant-generating function of an almost surely positive variable is strictly increasing
on `(-∞, 0)`: its derivative is the mean of the exponentially tilted law. -/
private lemma deriv_cgf_pos (hZ : AEMeasurable Z P) (hZpos : ∀ᵐ ω ∂P, 0 < Z ω) {t : ℝ}
    (ht : t < 0) : 0 < deriv (cgf Z P) t := by
  have hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω := hZpos.mono fun _ h ↦ h.le
  have hi := Iio_subset_interior_integrableExpSet 0 hZ hZ0 ht
  rw [deriv_cgf hi]
  refine div_pos ?_ (mgf_pos (integrable_exp_mul_of_ge t 0 ht.le hZ hZ0))
  have hint := integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi 1
  simp only [pow_one] at hint
  simpa using TauCeti.setIntegral_pos_of_ae_pos (s := univ) (by simp) hint.integrableOn
    (by
      rw [Measure.restrict_univ]
      filter_upwards [hZpos] with ω h
      exact mul_pos h (exp_pos _))

/-- The cumulant-generating function of an almost surely nonnegative variable is nonpositive on
`(-∞, 0]`, as `mgf Z t = E[exp (-(-t Z))] ≤ 1` there. -/
private lemma cgf_nonpos (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω) {t : ℝ} (ht : t ≤ 0) : cgf Z P t ≤ 0 := by
  rw [cgf]
  refine log_nonpos mgf_nonneg ?_
  simpa [mgf] using TauCeti.MeasureTheory.integral_exp_neg_le_one_of_ae_nonneg (μ := P)
    (f := fun ω ↦ -(t * Z ω))
    (hZ0.mono fun _ h ↦ neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg ht h))

/-- **Identification from the cumulant-generating function.** An almost surely nonnegative
variable whose cumulant-generating function on `(-∞, 0)` is `t ↦ -a log (1 - t / r)` has the
gamma law of shape `a` and rate `r`. -/
private lemma hasLaw_gammaMeasure_of_cgf_eq (hZ : AEMeasurable Z P) (hZ0 : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (h : ∀ t < 0, cgf Z P t = -a * log (1 - t / r)) :
    HasLaw Z (gammaMeasure a r) P := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  refine ⟨hZ, Measure.ext_of_mgf_eqOn_Iio ((ae_map_iff hZ measurableSet_Ici).2 hZ0)
    ((ae_pos_gammaMeasure a r).mono fun _ hx ↦ hx.le) fun t (ht : t < 0) ↦ ?_⟩
  have h1 : 0 < 1 - t / r := by
    have := div_neg_of_neg_of_pos ht hr
    linarith
  rw [mgf_id_map hZ, mgf_id_gammaMeasure ha hr (ht.trans hr),
    ← exp_cgf (integrable_exp_mul_of_ge t 0 ht.le hZ hZ0), h t ht, rpow_def_of_pos h1, mul_comm]

end Moments

/-! ### Lukacs' theorem -/

section Lukacs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- **The moment identity behind Lukacs' theorem.** If `X ⟂ Y` and `X / (X + Y) ⟂ X + Y`, then
`E[Xⁿ exp (t X)] · E[exp (t Y)] = E[(X / (X + Y))ⁿ] · E[(X + Y)ⁿ exp (t (X + Y))]`. No
integrability is needed: both sides are Bochner integrals of products of independent factors. -/
private lemma integral_pow_mul_exp_mul_mgf_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hU : ∀ᵐ ω ∂P, X ω + Y ω ≠ 0) (n : ℕ) (t : ℝ) :
    (∫ ω, X ω ^ n * exp (t * X ω) ∂P) * mgf Y P t =
      (∫ ω, (X ω / (X ω + Y ω)) ^ n ∂P) *
        ∫ ω, (X ω + Y ω) ^ n * exp (t * (X ω + Y ω)) ∂P := by
  have h1 := hXY.integral_fun_comp_mul_comp hX hY (f := fun x ↦ x ^ n * exp (t * x))
    (g := fun y ↦ exp (t * y)) (by fun_prop) (by fun_prop)
  have h2 := hind.integral_fun_comp_mul_comp (hX.div (hX.add hY)) (hX.add hY)
    (f := fun v ↦ v ^ n) (g := fun u ↦ u ^ n * exp (t * u)) (by fun_prop) (by fun_prop)
  rw [mgf, ← h1, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [hU] with ω hω
  simp only [mul_add, exp_add, div_pow]
  field_simp

/-- After division by the moment-generating functions, the moment identity reads
`E[Xⁿ exp (t X)] / E[exp (t X)] = E[(X / (X + Y))ⁿ] · E[Uⁿ exp (t U)] / E[exp (t U)]` for
`U = X + Y` and `t < 0`. -/
private lemma integral_pow_mul_exp_div_mgf_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (n : ℕ) {t : ℝ} (ht : t < 0) :
    (∫ ω, X ω ^ n * exp (t * X ω) ∂P) / mgf X P t =
      (∫ ω, (X ω / (X ω + Y ω)) ^ n ∂P) *
        ((∫ ω, (X ω + Y ω) ^ n * exp (t * (X ω + Y ω)) ∂P) / mgf (X + Y) P t) := by
  have hU : ∀ᵐ ω ∂P, X ω + Y ω ≠ 0 := by
    filter_upwards [hXpos, hYpos] with ω h1 h2
    positivity
  have hmX : 0 < mgf X P t :=
    mgf_pos (integrable_exp_mul_of_ge t 0 ht.le hX (hXpos.mono fun _ h ↦ h.le))
  have hmY : 0 < mgf Y P t :=
    mgf_pos (integrable_exp_mul_of_ge t 0 ht.le hY (hYpos.mono fun _ h ↦ h.le))
  have key := integral_pow_mul_exp_mul_mgf_eq hX hY hXY hind hU n t
  rw [hXY.mgf_add' hX.aestronglyMeasurable hY.aestronglyMeasurable, div_eq_iff hmX.ne',
    ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff (mul_pos hmX hmY).ne', ← key]
  ring

/-- The first two moments `c = E V` and `d = E V²` of the ratio `V = X / (X + Y)` of independent
positive variables, `X` not almost surely constant, satisfy `0 < c < 1` and `c² < d < c`. The
strict inequality `c² < d` says that `V` is not almost surely constant. -/
private lemma moments_div_add (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c) :
    0 < ∫ ω, X ω / (X ω + Y ω) ∂P ∧ ∫ ω, X ω / (X ω + Y ω) ∂P < 1 ∧
      ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P < ∫ ω, X ω / (X ω + Y ω) ∂P ∧
      (∫ ω, X ω / (X ω + Y ω) ∂P) ^ 2 < ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P := by
  set V : Ω → ℝ := fun ω ↦ X ω / (X ω + Y ω) with hVdef
  set c := ∫ ω, V ω ∂P with hc
  have hV : AEMeasurable V P := hX.div (hX.add hY)
  have hV01 : ∀ᵐ ω ∂P, 0 < V ω ∧ V ω < 1 := by
    filter_upwards [hXpos, hYpos] with ω h1 h2
    exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).2 (lt_add_of_pos_right _ h2)⟩
  have hVL : MemLp V 2 P := MemLp.of_bound hV.aestronglyMeasurable 1 (hV01.mono fun _ h ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2])
  have hVi : Integrable V P := hVL.integrable one_le_two
  have hV2i : Integrable (fun ω ↦ V ω ^ 2) P := hVL.integrable_sq
  have pos {f : Ω → ℝ} (hf : Integrable f P) (h : ∀ᵐ ω ∂P, 0 < f ω) : 0 < ∫ ω, f ω ∂P := by
    simpa using TauCeti.setIntegral_pos_of_ae_pos (s := univ) (by simp) hf.integrableOn
      (by rwa [Measure.restrict_univ])
  have hc1 : c < 1 := by
    have := pos (f := fun ω ↦ 1 - V ω) ((integrable_const 1).sub hVi)
      (hV01.mono fun _ h ↦ sub_pos.2 h.2)
    rw [integral_sub (integrable_const 1) hVi] at this
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
    linarith
  refine ⟨pos hVi (hV01.mono fun _ h ↦ h.1), hc1, ?_, ?_⟩
  · have := pos (f := fun ω ↦ V ω - V ω ^ 2) (hVi.sub hV2i)
      (hV01.mono fun _ h ↦ by nlinarith [h.1, h.2])
    rw [integral_sub hVi hV2i] at this
    linarith
  · have hvar : variance V P = ∫ ω, V ω ^ 2 ∂P - c ^ 2 := by
      rw [variance_eq_sub hVL]
      simp only [Pi.pow_apply, hc]
    refine lt_of_le_of_ne (by linarith [variance_nonneg V P]) fun h ↦ ?_
    have hV0 : variance V P = 0 := by rw [hvar, h, sub_self]
    -- A constant ratio `V = c` makes `X = c / (1 - c) · Y`, independent of `X` itself.
    have hXY' : X =ᵐ[P] fun ω ↦ c / (1 - c) * Y ω := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hVL hV0, hXpos, hYpos] with ω hω h1 h2
      have hs : X ω + Y ω ≠ 0 := by positivity
      have h1c : 1 - c ≠ 0 := by linarith
      simp only [hVdef] at hω
      rw [div_eq_iff hs] at hω
      field_simp
      linarith
    have hself : IndepFun X X P :=
      (hXY.comp measurable_id (measurable_const_mul (c / (1 - c)))).congr
        EventuallyEq.rfl hXY'.symm
    obtain ⟨a, ha⟩ := hself.exists_ae_eq_const hX
    exact hXc a ha

/-- **The first-order equation.** Under the hypotheses of Lukacs' theorem, on `(-∞, 0)` the
derivative of `cgf X` is `E[X / (X + Y)]` times that of `cgf (X + Y)`. -/
private lemma deriv_cgf_eq_mul (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {t : ℝ} (ht : t < 0) :
    deriv (cgf X P) t = (∫ ω, X ω / (X ω + Y ω) ∂P) * deriv (cgf (X + Y) P) t := by
  have h := integral_pow_mul_exp_div_mgf_eq hX hY hXY hind hXpos hYpos 1 ht
  simp only [pow_one] at h
  rw [deriv_cgf (Iio_subset_interior_integrableExpSet 0 hX (hXpos.mono fun _ h ↦ h.le) ht),
    deriv_cgf (Iio_subset_interior_integrableExpSet 0 (hX.add hY)
      ((hXpos.and hYpos).mono fun _ h ↦ (add_pos h.1 h.2).le) ht), h]
  simp only [Pi.add_apply]

/-- **The Riccati equation for `cgf (X + Y)`.** Under the hypotheses of Lukacs' theorem, with
`c = E V` and `d = E V²` for `V = X / (X + Y)`, the function `w = cgf (X + Y)` satisfies
`(c - d) w'' = (d - c²) w'²` on `(-∞, 0)`. -/
private lemma deriv_deriv_cgf_add_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {t : ℝ} (ht : t < 0) :
    ((∫ ω, X ω / (X ω + Y ω) ∂P) - ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) *
        deriv (deriv (cgf (X + Y) P)) t =
      ((∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) - (∫ ω, X ω / (X ω + Y ω) ∂P) ^ 2) *
        deriv (cgf (X + Y) P) t ^ 2 := by
  have hdd (f : ℝ → ℝ) : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXpos.mono fun _ h ↦ h.le
  have hU0 : ∀ᵐ ω ∂P, 0 ≤ (X + Y) ω := (hXpos.and hYpos).mono fun _ h ↦ (add_pos h.1 h.2).le
  -- With `x = cgf X` and `w = cgf (X + Y)`: `x' = c w'`, `x'' + x'² = d (w'' + w'²)`, and,
  -- differentiating the first identity on the open half-line, `x'' = c w''`.
  have h1 := deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos ht
  have h2 := integral_pow_mul_exp_div_mgf_eq hX hY hXY hind hXpos hYpos 2 ht
  have ex := iteratedDeriv_two_cgf (Iio_subset_interior_integrableExpSet 0 hX hX0 ht)
  have eu := iteratedDeriv_two_cgf (Iio_subset_interior_integrableExpSet 0 (hX.add hY) hU0 ht)
  simp only [Pi.add_apply] at eu
  have heq : deriv (cgf X P) =ᶠ[𝓝 t]
      fun s ↦ (∫ ω, X ω / (X ω + Y ω) ∂P) * deriv (cgf (X + Y) P) s :=
    eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦
      deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos hs
  have hx2 : iteratedDeriv 2 (cgf X P) t =
      (∫ ω, X ω / (X ω + Y ω) ∂P) * iteratedDeriv 2 (cgf (X + Y) P) t := by
    rw [← hdd, ← hdd, heq.deriv_eq, deriv_const_mul_field']
  rw [hdd]
  generalize (∫ ω, X ω / (X ω + Y ω) ∂P) = c at h1 hx2 ⊢
  generalize (∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) = d at h2 ⊢
  linear_combination (-1) * hx2 + ex + h2 - d * eu -
    (deriv (cgf X P) t + c * deriv (cgf (X + Y) P) t) * h1

/-- **Lukacs' characterization of the gamma law, forward direction.** Let `X` and `Y` be
independent and almost surely positive, with `X` not almost surely constant. If `X / (X + Y)` is
independent of `X + Y`, then `X` and `Y` are gamma distributed with a common rate. -/
theorem exists_hasLaw_gammaMeasure_of_indepFun_div_add (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧
      HasLaw X (gammaMeasure a r) P ∧ HasLaw Y (gammaMeasure b r) P := by
  obtain ⟨hc, hc1, hdc, hcd⟩ := moments_div_add hX hY hXY hXpos hYpos hXc
  set c := ∫ ω, X ω / (X ω + Y ω) ∂P
  set d := ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXpos.mono fun _ h ↦ h.le
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := hYpos.mono fun _ h ↦ h.le
  have hU : AEMeasurable (X + Y) P := hX.add hY
  have hU0 : ∀ᵐ ω ∂P, 0 ≤ (X + Y) ω := by
    filter_upwards [hX0, hY0] with ω h1 h2
    exact add_nonneg h1 h2
  have hUlim : Tendsto (cgf (X + Y) P) (𝓝[<] 0) (𝓝 0) :=
    tendsto_cgf_nhdsLT_zero (by norm_num) (integrable_exp_mul_of_ge (-1) 0 (by norm_num) hU hU0)
  -- `w = cgf (X + Y)` solves `w'' = κ w'²` with `κ = (d - c²) / (c - d) > 0`.
  set k := (d - c ^ 2) / (c - d) with hk
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have han : AnalyticOnNhd ℝ (cgf (X + Y) P) (Iio 0) :=
    analyticOnNhd_cgf.mono fun t ht ↦ Iio_subset_interior_integrableExpSet 0 hU hU0 ht
  obtain ⟨r, hr, hwr⟩ := exists_eq_neg_mul_log_of_deriv_deriv_eq hk0 han.differentiableOn
    han.deriv.differentiableOn
    (fun t ht ↦ deriv_cgf_pos hU ((hXpos.and hYpos).mono fun _ h ↦ add_pos h.1 h.2) ht)
    (fun t ht ↦ cgf_nonpos hU0 ht.le) hUlim fun t ht ↦ by
      have h := deriv_deriv_cgf_add_eq hX hY hXY hind hXpos hYpos ht
      have : c - d ≠ 0 := by linarith
      rw [hk]
      field_simp
      linear_combination h
  -- `cgf X = c · cgf (X + Y)` and `cgf Y = (1 - c) · cgf (X + Y)` on `(-∞, 0)`.
  have hx : ∀ t < 0, cgf X P t = c * cgf (X + Y) P t := fun t ht ↦ by
    have hanX : AnalyticOnNhd ℝ (cgf X P) (Iio 0) :=
      analyticOnNhd_cgf.mono fun t ht ↦ Iio_subset_interior_integrableExpSet 0 hX hX0 ht
    refine eqOn_Iio_of_deriv_eq (g := fun s ↦ c * cgf (X + Y) P s) hanX.differentiableOn
      (han.differentiableOn.const_mul c) (fun s hs ↦ ?_)
      (tendsto_cgf_nhdsLT_zero (by norm_num) (integrable_exp_mul_of_ge (-1) 0 (by norm_num) hX hX0))
      (by simpa using hUlim.const_mul c) ht
    rw [deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos hs, deriv_const_mul_field']
  have hy : ∀ t < 0, cgf Y P t = (1 - c) * cgf (X + Y) P t := fun t ht ↦ by
    have h := hXY.cgf_add (integrable_exp_mul_of_ge t 0 ht.le hX hX0)
      (integrable_exp_mul_of_ge t 0 ht.le hY hY0)
    rw [hx t ht] at h
    linear_combination -1 * h
  have hb : 0 < (1 - c) * k⁻¹ := mul_pos (by linarith) (inv_pos.2 hk0)
  refine ⟨c * k⁻¹, (1 - c) * k⁻¹, r, by positivity, hb, hr,
    hasLaw_gammaMeasure_of_cgf_eq hX hX0 (by positivity) hr fun t ht ↦ ?_,
    hasLaw_gammaMeasure_of_cgf_eq hY hY0 hb hr fun t ht ↦ ?_⟩
  · rw [hx t ht, hwr t ht]
    ring
  · rw [hy t ht, hwr t ht]
    ring

/-- **Lukacs' characterization of the gamma law** (E. Lukacs, 1955). Let `X` and `Y` be
independent and almost surely positive, with `X` not almost surely constant. Then `X / (X + Y)`
is independent of `X + Y` if and only if `X` and `Y` are gamma distributed with a common rate. -/
theorem indepFun_div_add_add_iff (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c) :
    IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P ↔
      ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧
        HasLaw X (gammaMeasure a r) P ∧ HasLaw Y (gammaMeasure b r) P := by
  refine ⟨exists_hasLaw_gammaMeasure_of_indepFun_div_add hX hY hXY hXpos hYpos hXc, ?_⟩
  rintro ⟨a, b, r, ha, hb, hr, hXa, hYb⟩
  exact indepFun_div_add_of_hasLaw_gammaMeasure ha hb hr hXY hXa hYb

end Lukacs

end TauCeti.Probability
