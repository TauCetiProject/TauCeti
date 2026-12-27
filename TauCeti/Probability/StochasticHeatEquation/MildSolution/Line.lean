/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.GaussWeierstrass
public import TauCeti.Probability.StochasticHeatEquation.MildSolution.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Bochner.Holder

/-!
# Mild solutions of the stochastic heat equation on the line

Let `ξ` be a space-time white noise on `ℝ × ℝ`. This file defines the mild solutions of the
stochastic heat equation

`∂_t Z = (κ/2) ∂²_x Z + β Z ξ` on `(t₀, t₀ + T] × ℝ`

with a random initial measure `Z₀` of Gaussian growth: almost surely `∫ exp (-c y²) Z₀(dy) < ∞` for
every `c > 0`. This class contains the point masses and the measures `exp (h₀ y) dy` for functions
`h₀` of less than quadratic growth. The diffusivity `κ` is meant to be positive, and this overview
assumes `κ > 0`; a theorem states the hypothesis where it needs it.

The kernel is `p_t(x, y) = (2πκt)^(-1/2) exp (-(x - y)² / (2κt))`, which is
`TauCeti.heatKernel (κ t / 2) (x - y)`, because `TauCeti.heatKernel` is the kernel of `∂_t = Δ`; it
is also the density of the Gaussian law of variance `κ t`
(`TauCeti.heatKernel_real_eq_gaussianPDFReal`). So the flow of the initial datum is
`TauCeti.gaussWeierstrass (Z₀ ω) (κ r / 2) x`.

The kernel has the finite energy `∫_(0,r) ∫ p_(r-s)(x, y)² dy ds = √(r / (πκ))`. Hence a solution
with bounded second moments has the mean `∫ p_r(x, y) Z₀(dy)` for a deterministic datum. For the
initial datum `δ_{x₀}` bounded second moments would therefore force the mean `(2πκr)^(-1/2)` at
`x₀`, which is unbounded as `r → 0`. So, for `T > 0`, no solution from a point mass has bounded
second moments: uniqueness classes for such data have to allow a singularity at `r = 0`. The mean of
a solution from a point mass is not computed here.

## Main definitions

* `TauCeti.IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z`: the field `Z` is a mild solution on the
  line.

## Main results

* `TauCeti.isLineWalshMildSolution_iff`: the definition in terms of the Gauss–Weierstrass integral.
* `TauCeti.IsLineWalshMildSolution.add`, `TauCeti.IsLineWalshMildSolution.mul_of_measurable_zero`,
  `TauCeti.IsLineWalshMildSolution.const_smul` and
  `TauCeti.isLineWalshMildSolution_translateTime_iff`: superposition, random factors
  known at the initial time, and translation in time.
* `TauCeti.lintegral_enorm_heatKernel_sub_sq_timeMeasure`: the energy of the kernel.
* `TauCeti.IsLineWalshMildSolution.integral_eq_integral_gaussWeierstrass`: the mean of a solution
  for which the stochastic convolution has finite mean energy, which holds for almost everywhere
  bounded second moments (`TauCeti.lintegral_fieldEnergy_duhamelField_heatKernel_ne_top`).
* `TauCeti.IsLineWalshMildSolution.not_forall_lintegral_enorm_sq_le_of_dirac`: solutions from a
  point mass have unbounded second moments, for `κ > 0` and `T > 0`.
* `TauCeti.isLineWalshMildSolution_gaussWeierstrass`: for `β = 0` the heat flow of a deterministic
  datum with bounded density is a solution; for `κ > 0`, a nonnegative constant is a solution
  (`TauCeti.isLineWalshMildSolution_const`).

## References

* G. Amir, I. Corwin, J. Quastel, *Probability distribution of the free energy of the continuum
  directed random polymer in 1+1 dimensions*, Comm. Pure Appl. Math. 64 (2011), arXiv:1003.0443,
  (1.5).
* T. Alberts, K. Khanin, J. Quastel, *The continuum directed random polymer*, J. Stat. Phys. 154
  (2014), arXiv:1202.4403, (14) and (18).
-/

public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace TauCeti

open WhiteNoise

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {κ β t₀ : ℝ} {W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ}
  {r T : ℝ≥0} {x : ℝ} {Z₀ Z₀' : Ω → Measure ℝ} {Z Z' : ℝ≥0 → ℝ → Ω → ℝ} {μ₀ : Measure ℝ}

/-- **Mild solutions on the line.** The random field `Z` is a mild solution on `(t₀, t₀ + T] × ℝ`,
with times counted from `t₀`, of the stochastic heat equation `∂_t Z = (κ/2) ∂²_x Z + β Z ξ` driven
by the space-time noise `W`, with initial datum the random measure `Z₀`, which has Gaussian growth.
It is meant for `κ > 0`. -/
structure IsLineWalshMildSolution (κ β : ℝ) (ℱ : Filtration ℝ≥0 mΩ) (t₀ : ℝ)
    (W : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) → Ω → ℝ) (P : Measure Ω)
    (T : ℝ≥0) (Z₀ : Ω → Measure ℝ) (Z : ℝ≥0 → ℝ → Ω → ℝ) : Prop
    extends
      IsWalshMildSolution (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) univ β ℱ t₀ W P T Z₀ Z where
  /-- The initial datum has Gaussian growth, at every rate. -/
  ae_integrable_exp : ∀ᵐ ω ∂P, ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) (Z₀ ω)

/-- The kernel of `∂_t = (κ/2) ∂²_x` with one of its points fixed is measurable. -/
private theorem measurable_lineKernel (κ x : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ heatKernel (κ * p.1 / 2) (x - p.2) :=
  (measurable_heatKernel_sub ℝ).comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦
    (κ * p.1 / 2, x, p.2))

/-- The kernel of `∂_t = (κ/2) ∂²_x` with one of its points fixed is measurable in the reversed time
`r - s` and the other point. -/
private theorem measurable_lineKernel_sub (κ x : ℝ) (r : ℝ≥0) :
    Measurable fun z : ℝ≥0 × ℝ ↦ heatKernel (κ * (r - z.1) / 2) (x - z.2) :=
  (measurable_lineKernel κ x).comp
    ((measurable_const.sub measurable_fst.coe_nnreal_real).prodMk measurable_snd)

/-- A random field is a mild solution on the line when it is predictable, the initial datum is known
at the initial time and has Gaussian growth, and almost surely `Z(r, x)` is the heat flow of the
initial datum plus `β` times the stochastic convolution. -/
theorem isLineWalshMildSolution_iff : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z ↔
    IsPredictableField ℱ Z ∧ Measurable[ℱ 0] Z₀ ∧
      (∀ᵐ ω ∂P, ∀ c > 0, Integrable (fun y ↦ exp (-c * y ^ 2)) (Z₀ ω)) ∧
        ∀ r ∈ Ioc 0 T, ∀ x, ∃ I : Ω → ℝ, IsWalshIntegral ℱ t₀ W P r
          (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) I ∧
            Z r x =ᵐ[P] fun ω ↦ gaussWeierstrass (Z₀ ω) (κ * r / 2) x + β * I ω := by
  simp only [gaussWeierstrass_def]
  refine ⟨fun h ↦ ⟨h.isPredictableField, h.measurable_initial, h.ae_integrable_exp,
    fun r hr x ↦ h.exists_isWalshIntegral r hr x (mem_univ x)⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨⟨h₁, h₂, fun _ _ x _ ↦ ?_, fun r hr x _ ↦ h₄ r hr x⟩, h₃⟩⟩
  exact h₃.mono fun ω h ↦ integrable_heatKernel_sub_of_forall_real h _ x

/-- **Translation in time.** The mild solutions after `t₀ + c` driven by the noise translated by `c`
are the mild solutions after `t₀` driven by the original noise. -/
@[simp]
theorem isLineWalshMildSolution_translateTime_iff (c : ℝ) :
    IsLineWalshMildSolution κ β ℱ (t₀ + c) (fun φ ↦ W (translateTime volume c φ)) P T Z₀ Z ↔
      IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z :=
  ⟨fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).1 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩,
    fun h ↦ ⟨(isWalshMildSolution_translateTime_iff c).2 h.toIsWalshMildSolution,
      h.ae_integrable_exp⟩⟩

namespace IsLineWalshMildSolution

/-- A solution up to the time `T` is a solution up to every earlier time. -/
theorem mono (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z) {S : ℝ≥0} (hS : S ≤ T) :
    IsLineWalshMildSolution κ β ℱ t₀ W P S Z₀ Z :=
  ⟨hZ.toIsWalshMildSolution.mono hS Subset.rfl, hZ.ae_integrable_exp⟩

/-- **Modifications.** A predictable field that agrees with a solution almost surely at every time
in `(0, T]` and every point is a solution. -/
theorem congr [SFinite P] (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsPredictableField ℱ Z') (h : ∀ r ∈ Ioc 0 T, ∀ x, Z r x =ᵐ[P] Z' r x) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z' :=
  ⟨hZ.toIsWalshMildSolution.congr (fun x _ ↦ measurable_lineKernel κ x) (.of_forall mem_univ) hZ'
    fun r hr x _ ↦ h r hr x, hZ.ae_integrable_exp⟩

/-- **Superposition.** The sum of two solutions driven by the same noise is a solution, whose
initial datum is the sum of the initial data. -/
protected theorem add (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hZ' : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀' Z') :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (Z₀ + Z₀') (Z + Z') :=
  ⟨hZ.toIsWalshMildSolution.add hZ'.toIsWalshMildSolution, by
    filter_upwards [hZ.ae_integrable_exp, hZ'.ae_integrable_exp] with ω h h' c hc
    exact (h c hc).add_measure (h' c hc)⟩

/-- **Random factors.** A nonnegative factor `c` known at the initial time may multiply a solution
and its initial datum. -/
theorem mul_of_measurable_zero (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {c : Ω → ℝ≥0} (hc : Measurable[ℱ 0] c) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (fun ω ↦ c ω • Z₀ ω) (fun s y ω ↦ c ω * Z s y ω) :=
  ⟨hZ.toIsWalshMildSolution.mul_of_measurable_zero hW hc,
    hZ.ae_integrable_exp.mono fun _ h a ha ↦ (h a ha).smul_measure_nnreal⟩

/-- Nonnegative multiples of a solution are solutions. -/
protected theorem const_smul (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z) (c : ℝ≥0) :
    IsLineWalshMildSolution κ β ℱ t₀ W P T (c • Z₀) (c • Z) :=
  ⟨hZ.toIsWalshMildSolution.const_smul c,
    hZ.ae_integrable_exp.mono fun _ h a ha ↦ (h a ha).smul_measure_nnreal⟩

end IsLineWalshMildSolution

/-! ### The energy of the kernel and the mean of solutions -/

/-- **The energy of the heat kernel.** The kernel `p_t(x, y)` of `∂_t = (κ/2) ∂²_x` satisfies
`∫_(0,r) ∫ p_(r-s)(x, y)² dy ds = √(r / (πκ))`. For `κ ≤ 0` both sides are zero by convention. -/
theorem lintegral_enorm_heatKernel_sub_sq_timeMeasure (κ : ℝ) (r : ℝ≥0) (x : ℝ) :
    ∫⁻ z, ‖heatKernel (κ * (r - z.1) / 2) (x - z.2)‖ₑ ^ 2
      ∂(Probability.timeMeasure r).prod (volume : Measure ℝ) = ENNReal.ofReal √(r / (π * κ)) := by
  have hm : Measurable fun z : ℝ≥0 × ℝ ↦ ‖heatKernel (κ * (r - z.1) / 2) (x - z.2)‖ₑ ^ 2 :=
    (measurable_lineKernel_sub κ x r).eNorm.pow_const 2
  -- integrate over space, at every time, and reverse the time
  rw [lintegral_prod _ hm.aemeasurable, Probability.lintegral_sub_coe_timeMeasure r
    fun u ↦ ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y)‖ₑ ^ 2]
  rcases le_or_gt κ 0 with hκ | hκ
  · rw [sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos r.coe_nonneg
      (mul_nonpos_of_nonneg_of_nonpos pi_pos.le hκ)), ENNReal.ofReal_zero]
    refine setLIntegral_eq_zero measurableSet_Ioo fun u hu ↦ ?_
    have hu' : κ * u / 2 ≤ 0 := by linarith [mul_nonpos_of_nonpos_of_nonneg hκ hu.1.le]
    simp [hu']
  · have hspace : ∀ u ∈ Ioo 0 (r : ℝ), ∫⁻ y, ‖heatKernel (κ * u / 2) (x - y)‖ₑ ^ 2 =
        ENNReal.ofReal (2 * √(π * κ))⁻¹ * ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) := fun u hu ↦ by
      have hu₀ := hu.1
      have hsqrt : √(4 * π * (2 * (κ * u / 2))) = 2 * √(π * κ) * √u := by
        rw [show 4 * π * (2 * (κ * u / 2)) = 2 ^ 2 * (π * κ) * u by ring, sqrt_mul (by positivity),
          sqrt_mul (by positivity), sqrt_sq zero_le_two]
      rw [lintegral_enorm_heatKernel_sub_sq (by positivity), heatKernel_real_zero, hsqrt, mul_inv,
        ENNReal.ofReal_mul (by positivity), inv_sqrt_eq_rpow]
    rw [setLIntegral_congr_fun measurableSet_Ioo hspace, lintegral_const_mul _ (by fun_prop),
      lintegral_ofReal_rpow_Ioo (by norm_num) r.coe_nonneg, ← ENNReal.ofReal_mul (by positivity),
      show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow, sqrt_div r.coe_nonneg]
    congr 1
    field_simp

/-- If the second moments of an almost everywhere jointly measurable field are bounded at almost
every point of `(0, r] × ℝ`, then the integrand of the stochastic integral in the heat equation on
the line has finite mean energy. -/
theorem lintegral_fieldEnergy_duhamelField_heatKernel_ne_top [SFinite P]
    (hZ : AEMeasurable (fun p : (ℝ≥0 × Ω) × ℝ ↦ Z p.1.1 p.2 p.1.2)
      (((Probability.timeMeasure r).prod P).prod volume)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ᵐ z ∂(Probability.timeMeasure r).prod volume, ∫⁻ ω, ‖Z z.1 z.2 ω‖ₑ ^ 2 ∂P ≤ M) (x : ℝ) :
    ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞ := by
  have hK := measurable_lineKernel_sub κ x r
  refine ne_top_of_le_ne_top ?_ (lintegral_fieldEnergy_duhamelField_le (M := fun _ _ ↦ M) hZ
    hK.aemeasurable h)
  rw [lintegral_const_mul _ (hK.eNorm.pow_const 2), lintegral_enorm_heatKernel_sub_sq_timeMeasure]
  exact ENNReal.mul_ne_top hM ENNReal.ofReal_ne_top

namespace IsLineWalshMildSolution

/-- **The mean of a solution.** If the integrand of the stochastic integral at `(r, x)` has finite
mean energy, then `E Z(r, x)` is the mean of the heat flow of the initial datum. For a deterministic
datum `μ₀` the right-hand side is `gaussWeierstrass μ₀ (κ r / 2) x`. The energy is finite if the
second moments of the solution are bounded at almost every point of `(0, r] × ℝ`, see
`TauCeti.lintegral_fieldEnergy_duhamelField_heatKernel_ne_top`; for bounds that depend on the point
see `TauCeti.lintegral_fieldEnergy_duhamelField_le`. -/
theorem integral_eq_integral_gaussWeierstrass (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T Z₀ Z)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hr : r ∈ Ioc 0 T)
    (hfin : ∫⁻ ω, (volume : Measure ℝ).fieldEnergy
      (duhamelField (fun t x y ↦ heatKernel (κ * t / 2) (x - y)) r x Z) r ω ∂P ≠ ∞) :
    ∫ ω, Z r x ω ∂P = ∫ ω, gaussWeierstrass (Z₀ ω) (κ * r / 2) x ∂P := by
  simpa only [gaussWeierstrass_def] using
    hZ.toIsWalshMildSolution.integral_eq hW hr (mem_univ x) hfin

/-- **Point masses.** Let `κ > 0` and `T > 0`. The second moments of a solution whose initial datum
is the point mass at `x₀` are not uniformly bounded on `(0, T] × ℝ`: a uniform bound would force the
mean of the solution at the time `r` and the point `x₀` to be `(2πκr)^(-1/2)`, whose square exceeds
the bound for small `r`. -/
theorem not_forall_lintegral_enorm_sq_le_of_dirac {x₀ : ℝ}
    (hZ : IsLineWalshMildSolution κ β ℱ t₀ W P T (fun _ ↦ .dirac x₀) Z) (hκ : 0 < κ)
    (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) (hT : 0 < T) {M : ℝ≥0∞} (hM : M ≠ ∞) :
    ¬ ∀ s ∈ Ioc 0 T, ∀ y, ∫⁻ ω, ‖Z s y ω‖ₑ ^ 2 ∂P ≤ M := by
  intro h
  have := hW.isProbabilityMeasure
  have key (r : ℝ≥0) (hr : r ∈ Ioc 0 T) : (2 * π * κ * r)⁻¹ ≤ M.toReal := by
    have hr₀ : (0 : ℝ) < r := NNReal.coe_pos.2 hr.1
    have hmean := hZ.integral_eq_integral_gaussWeierstrass hW hr
      (lintegral_fieldEnergy_duhamelField_heatKernel_ne_top
        hZ.isPredictableField.measurable.aemeasurable hM
        ((Probability.ae_mem_Ioc_timeMeasure_prod volume r).mono fun z hz ↦
          h _ (Ioc_subset_Ioc_right hr.2 hz) _) x₀)
    have hK : heatKernel (κ * r / 2) (0 : ℝ) ^ 2 = (2 * π * κ * r)⁻¹ := by
      rw [heatKernel_real_zero, inv_pow, sq_sqrt (by positivity)]
      ring
    simp only [gaussWeierstrass_def, integral_dirac, sub_self, integral_const, probReal_univ,
      one_smul] at hmean
    rw [← hK, ← ENNReal.ofReal_le_iff_le_toReal hM, ← sq_abs, ← hmean, ← Real.norm_eq_abs,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine le_trans ?_ (h r hr x₀)
    simpa using enorm_integral_rpow_le_measure_univ_rpow_mul (μ := P) (Z r x₀) one_le_two
  -- the bound fails at a time `r ≤ (2πκ(M + 1))⁻¹`
  set m := M.toReal + 1
  have hm₀ : 0 < m := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  set r : ℝ≥0 := min T (2 * π * κ * m)⁻¹.toNNReal
  have hr₀ : 0 < r := lt_min hT (Real.toNNReal_pos.2 (by positivity))
  have hle : (r : ℝ) ≤ (2 * π * κ * m)⁻¹ :=
    (NNReal.coe_le_coe.2 (min_le_right _ _)).trans_eq (Real.coe_toNNReal _ (by positivity))
  have hbound : m ≤ (2 * π * κ * r)⁻¹ := by
    rw [le_inv_comm₀ hm₀ (by have := NNReal.coe_pos.2 hr₀; positivity)]
    calc 2 * π * κ * (r : ℝ) ≤ 2 * π * κ * (2 * π * κ * m)⁻¹ := by gcongr
      _ = m⁻¹ := by field_simp
  linarith [key r ⟨hr₀, min_le_left _ _⟩]

end IsLineWalshMildSolution

/-! ### Solutions of the heat equation without noise -/

/-- **Zero coupling.** For `β = 0` and a deterministic initial measure with bounded density, the
heat flow of the initial measure is a mild solution. -/
theorem isLineWalshMildSolution_gaussWeierstrass (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P) {C : ℝ≥0}
    (hμ : μ₀ ≤ C • volume) (κ : ℝ) (T : ℝ≥0) :
    IsLineWalshMildSolution κ 0 ℱ t₀ W P T (fun _ ↦ μ₀)
      fun r x _ ↦ gaussWeierstrass μ₀ (κ * r / 2) x := by
  have := hW.isProbabilityMeasure
  have : IsLocallyFiniteMeasure μ₀ := Measure.isLocallyFiniteMeasure_of_le hμ
  have hexp (c : ℝ) (hc : c > 0) : Integrable (fun y ↦ exp (-c * y ^ 2)) μ₀ :=
    ((integrable_exp_neg_mul_sq hc).smul_measure_nnreal (c := C)).mono_measure hμ
  have hpred : IsPredictableField ℱ fun (r : ℝ≥0) x (_ : Ω) ↦ gaussWeierstrass μ₀ (κ * r / 2) x :=
    .of_measurable (f := fun r x ↦ gaussWeierstrass μ₀ (κ * r / 2) x)
      ((measurable_gaussWeierstrass μ₀).comp
        (by fun_prop : Measurable fun z : ℝ≥0 × ℝ ↦ (κ * z.1 / 2, z.2)))
  have hbound (t x : ℝ) : ‖gaussWeierstrass μ₀ t x‖ₑ ≤ C := by
    rcases le_or_gt t 0 with ht | ht
    · simp [gaussWeierstrass_def, ht]
    · rw [Real.eNorm_of_nonneg (gaussWeierstrass_nonneg ht.le x), ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (gaussWeierstrass_le_of_le_smul_volume hμ ht x)
  refine ⟨(isWalshMildSolution_zero_coupling_iff hW fun x _ ↦ measurable_lineKernel κ x).2
    ⟨hpred, measurable_const, fun r _ x _ ↦
      ⟨.of_forall fun _ ↦ integrable_heatKernel_sub_of_forall_real hexp _ x, ?_,
        .of_forall fun _ ↦ gaussWeierstrass_def _ _ _⟩⟩, .of_forall fun _ ↦ hexp⟩
  refine ae_lt_top' (((hpred.duhamelField (measurable_lineKernel κ x) r).measurable_fieldEnergy
    r).mono (ℱ.le r) le_rfl).aemeasurable
    (lintegral_fieldEnergy_duhamelField_heatKernel_ne_top hpred.measurable.aemeasurable
      (M := (C : ℝ≥0∞) ^ 2) (by finiteness) (.of_forall fun z ↦ ?_) x)
  simpa using pow_le_pow_left (hbound (κ * z.1 / 2) z.2) 2

/-- For `κ > 0`, `β = 0` and the initial datum `C dy` with `C ≥ 0`, the constant `C` is a mild
solution. -/
theorem isLineWalshMildSolution_const (hκ : 0 < κ) (hW : IsSpaceTimeWhiteNoise ℱ t₀ W P)
    (C T : ℝ≥0) :
    IsLineWalshMildSolution κ 0 ℱ t₀ W P T (fun _ ↦ C • volume) fun _ _ _ ↦ C :=
  have := hW.isProbabilityMeasure
  (isLineWalshMildSolution_gaussWeierstrass hW le_rfl κ T).congr (.of_measurable measurable_const)
    fun r hr x ↦ .of_forall fun _ ↦ gaussWeierstrass_smul_volume C
      (by have := NNReal.coe_pos.2 hr.1; positivity) x

end TauCeti
