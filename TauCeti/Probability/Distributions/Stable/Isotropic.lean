/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Stable.Basic
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LinearCombination
import TauCeti.Probability.Distributions.Stable.Moments
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.HasLaw

/-!
# Isotropic complex symmetric stable laws

For `0 < α < 2`, the isotropic complex symmetric `α`-stable law of unit scale is the law on `ℂ`
of `√A * G`, where `A` is a totally skewed `α / 2`-stable variable supported on `[0, ∞)` and `G`
is an independent standard proper complex Gaussian. It is characterized by its real projections:
for every `w : ℂ`, the variable `Re (w * Z)` has the real symmetric stable law
`stableMeasure α 0 ‖w‖₊ 0` (`TauCeti.Probability.map_re_mul_isotropicComplexStableMeasure` and
`TauCeti.Probability.eq_isotropicComplexStableMeasure_iff`). In particular it is invariant under
rotations.

The projection law is a subordination computation. Conditionally on `A = a`, the projection
`Re (w * √a * G)` is a centered Gaussian of variance `a ‖w‖ ^ 2 / 2`, so its characteristic
function at `t` is `exp (-(‖w‖ ^ 2 t ^ 2 / 4) a)`. Averaging over `A` gives the Laplace transform
`exp (-(s λ) ^ (α / 2) / cos (π α / 4))` of the subordinator at `λ = ‖w‖ ^ 2 t ^ 2 / 4`, which is
`exp (-|‖w‖ t| ^ α)` for the scale `s = 4 cos (π α / 4) ^ (2 / α)` chosen in the definition.

Since real projections of independent sums are independent sums of real projections, a complex
linear combination `∑ i ∈ s, a i * Z i` of independent variables `Z i` with the law of `Z`
scaled by `σ i` has the law of `Z` scaled by `(∑ i ∈ s, (‖a i‖ * σ i) ^ α) ^ (1 / α)`
(`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_isotropicComplexStableMeasure`). For `0 < p < α`
the law has finite nonzero `Lᵖ` norm `c`, so the `Lᵖ` norm of the combination is `c` times the
`ℓ^α` norm of `(‖a i‖ * σ i)`. This is the complex counterpart of
`ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_stableMeasure`, behind the isometric embeddings of
complex `ℓ^α` into `Lᵖ` for `1 ≤ p < α < 2`.

## Main results

* `TauCeti.Probability.isotropicComplexStableMeasure`: the isotropic complex symmetric stable law.
* `TauCeti.Probability.map_re_mul_isotropicComplexStableMeasure`: its real projections are real
  symmetric stable laws, and `TauCeti.Probability.eq_isotropicComplexStableMeasure_iff`: this
  characterizes it among finite measures.
* `TauCeti.Probability.map_mul_isotropicComplexStableMeasure`: rotation invariance.
* `TauCeti.Probability.memLp_id_isotropicComplexStableMeasure`,
  `TauCeti.Probability.toReal_eLpNorm_id_isotropicComplexStableMeasure_pos`: moments of order
  `p < α`.
* `ProbabilityTheory.iIndepFun.hasLaw_sum_mul_isotropicComplexStableMeasure`,
  `ProbabilityTheory.iIndepFun.eLpNorm_sum_mul_isotropicComplexStableMeasure` and
  `TauCeti.Probability.norm_sum_smul_isotropicComplexStableMeasure`: linear combinations of
  independent copies.

## References

* G. Samorodnitsky, M. S. Taqqu, *Stable Non-Gaussian Random Processes*, Chapman & Hall, 1994,
  Proposition 1.3.1 (subordination of a Gaussian by a totally skewed stable law) and section 2.5
  (sub-Gaussian stable vectors).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The scale `4 cos (π α / 4) ^ (2 / α)` of the subordinator, chosen so that the real
projections `Re (w * Z)` have scale exactly `‖w‖`. -/
private def subordinatorScale (α : ℝ) : ℝ≥0 :=
  (4 * Real.cos (Real.pi * α / 4) ^ (2 / α)).toNNReal

/-- The totally skewed `α / 2`-stable subordinator, with `S₁` location zero. -/
private def subordinator (α : ℝ) : Measure ℝ :=
  stableMeasure (α / 2) 1 (subordinatorScale α)
    (subordinatorScale α * Real.tan (Real.pi * α / 4))

/-- **The isotropic complex symmetric `α`-stable law** of unit scale: the law of `√A * G` for a
totally skewed `α / 2`-stable variable `A ≥ 0` and an independent standard proper complex Gaussian
`G`. For `0 < α < 2`, each real projection `Re (w * Z)` has law `stableMeasure α 0 ‖w‖₊ 0`
(`TauCeti.Probability.map_re_mul_isotropicComplexStableMeasure`), and this property characterizes
the law (`TauCeti.Probability.eq_isotropicComplexStableMeasure_iff`). -/
def isotropicComplexStableMeasure (α : ℝ) : Measure ℂ :=
  ((subordinator α).prod properComplexGaussianScalar).map fun x ↦ (Real.sqrt x.1 : ℂ) * x.2

variable {α : ℝ}

private theorem cos_pi_mul_div_four_pos (hα : α ∈ Ioo 0 2) : 0 < Real.cos (Real.pi * α / 4) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1], by nlinarith [Real.pi_pos, hα.2]⟩

private theorem subordinatorScale_pos (hα : α ∈ Ioo 0 2) : 0 < subordinatorScale α := by
  have := cos_pi_mul_div_four_pos hα
  simp only [subordinatorScale, Real.toNNReal_pos]
  positivity

private theorem isProbabilityMeasure_subordinator (hα : α ∈ Ioo 0 2) :
    IsProbabilityMeasure (subordinator α) :=
  isProbabilityMeasure_stableMeasure ⟨by linarith [hα.1], by linarith [hα.2]⟩ (by simp) _ _

/-- The location of the subordinator was chosen so that its `S₁` location is zero. -/
private theorem stableS1Location_subordinator (hα : α ∈ Ioo 0 2) :
    stableS1Location (α / 2) 1 (subordinatorScale α)
      (subordinatorScale α * Real.tan (Real.pi * α / 4)) = 0 := by
  rw [stableS1Location_of_ne_one (by linarith [hα.2])]
  ring_nf

/-- The subordinator is supported on `[0, ∞)`. -/
private theorem ae_nonneg_subordinator (hα : α ∈ Ioo 0 2) : ∀ᵐ a ∂subordinator α, 0 ≤ a := by
  have hsupp : (subordinator α).support = Ici 0 := by
    rw [subordinator, support_stableMeasure_one_of_lt_one ⟨by linarith [hα.1], by linarith [hα.2]⟩
      (subordinatorScale_pos hα), stableS1Location_subordinator hα]
  filter_upwards [(subordinator α).support_mem_ae] with a ha
  rw [hsupp] at ha
  exact ha

/-- The Laplace transform of the subordinator:
`E exp (-λ A) = exp (-(s λ) ^ (α / 2) / cos (π α / 4))` for `λ ≥ 0`, with `s` its scale. -/
private theorem mgf_subordinator (hα : α ∈ Ioo 0 2) {u : ℝ} (hu : u ≤ 0) :
    mgf id (subordinator α) u =
      Real.exp (-(subordinatorScale α * |u|) ^ (α / 2) / Real.cos (Real.pi * α / 4)) := by
  rw [subordinator, mgf_id_stableMeasure_of_ne_one ⟨by linarith [hα.1], by linarith [hα.2]⟩
    (by linarith [hα.2]) (by simp) _ _ (by simpa using hu), stableS1Location_subordinator hα,
    zero_mul, zero_sub]
  congr 1
  ring_nf

/-- The exponent identity behind the choice of scale: for `λ = (‖w‖ t) ^ 2 / 4`,
`(s λ) ^ (α / 2) / cos (π α / 4) = |‖w‖ t| ^ α`. -/
private theorem subordinatorScale_rpow (hα : α ∈ Ioo 0 2) (r : ℝ) :
    ((subordinatorScale α : ℝ) * |-(r ^ 2 / 4)|) ^ (α / 2) / Real.cos (Real.pi * α / 4) =
      |r| ^ α := by
  have hc := cos_pi_mul_div_four_pos hα
  have hα0 : α ≠ 0 := hα.1.ne'
  have hs : (subordinatorScale α : ℝ) * |-(r ^ 2 / 4)| =
      Real.cos (Real.pi * α / 4) ^ (2 / α) * |r| ^ (2 : ℝ) := by
    rw [subordinatorScale, Real.coe_toNNReal _ (by positivity), abs_neg,
      abs_of_nonneg (by positivity), Real.rpow_two, sq_abs]
    ring
  rw [hs, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
    ← Real.rpow_mul (abs_nonneg r)]
  field_simp
  simp [mul_comm]

/-- The isotropic complex stable law is a probability measure for `0 < α < 2`. -/
theorem isProbabilityMeasure_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2) :
    IsProbabilityMeasure (isotropicComplexStableMeasure α) := by
  have := isProbabilityMeasure_subordinator hα
  rw [isotropicComplexStableMeasure]
  infer_instance

/-- **Real projections of the isotropic complex stable law.** For `0 < α < 2` and `w : ℂ`, the
real projection `z ↦ Re (w * z)` maps the isotropic complex symmetric `α`-stable law to the real
symmetric stable law `stableMeasure α 0 ‖w‖₊ 0`. -/
theorem map_re_mul_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2) (w : ℂ) :
    (isotropicComplexStableMeasure α).map (fun z ↦ (w * z).re) = stableMeasure α 0 ‖w‖₊ 0 := by
  have := isProbabilityMeasure_subordinator hα
  have := isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩ (by simp) ‖w‖₊ 0
  have hg : Measurable fun x : ℝ × ℂ ↦ Real.sqrt x.1 * (w * x.2).re := by fun_prop
  rw [isotropicComplexStableMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  -- The projection of `√a * g` is `√a * Re (w * g)`.
  have hcomp : (fun z : ℂ ↦ (w * z).re) ∘ (fun x : ℝ × ℂ ↦ (Real.sqrt x.1 : ℂ) * x.2) =
      fun x ↦ Real.sqrt x.1 * (w * x.2).re := by
    funext x
    simp only [Function.comp_apply, mul_left_comm w, Complex.re_ofReal_mul]
  rw [hcomp]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, integral_map hg.aemeasurable (by fun_prop),
    integral_prod _ ((integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]))]
  -- Conditionally on `A = a ≥ 0`, the characteristic function is a Gaussian one.
  have hinner : ∀ᵐ a ∂subordinator α,
      ∫ g, Complex.exp (t * ((Real.sqrt a * (w * g).re : ℝ) : ℂ) * Complex.I)
          ∂properComplexGaussianScalar =
        (Real.exp (-(‖w‖ ^ 2 * t ^ 2 / 4) * id a) : ℂ) := by
    filter_upwards [ae_nonneg_subordinator hα] with a ha
    have h := charFun_apply_real (μ := properComplexGaussianScalar.map fun g ↦ (w * g).re)
      (t * Real.sqrt a)
    rw [integral_map (by fun_prop) (by fun_prop), map_re_mul_properComplexGaussianScalar,
      charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)] at h
    have hint : (fun g : ℂ ↦ Complex.exp (t * ((Real.sqrt a * (w * g).re : ℝ) : ℂ) *
        Complex.I)) = fun g ↦ Complex.exp (((t * Real.sqrt a : ℝ) : ℂ) * (w * g).re *
          Complex.I) := by
      funext g
      push_cast
      ring_nf
    rw [hint, ← h, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [mul_pow, ← Complex.ofReal_pow (Real.sqrt a), Real.sq_sqrt ha]
    simp only [id]
    ring
  refine (integral_congr_ae hinner).trans ?_
  rw [integral_complex_ofReal, ← mgf, mgf_subordinator hα (by nlinarith [sq_nonneg (‖w‖ * t)]),
    charFun_stableMeasure_zero_skew_zero_location ⟨hα.1, hα.2.le⟩, coe_nnNorm]
  have := subordinatorScale_rpow hα (‖w‖ * t)
  rw [mul_pow] at this
  rw [neg_div, this]

/-- A random variable with the isotropic complex stable law has real symmetric stable real
projections. -/
theorem _root_.ProbabilityTheory.HasLaw.re_mul_isotropicComplexStableMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℂ}
    (hZ : HasLaw Z (isotropicComplexStableMeasure α) P) (hα : α ∈ Ioo 0 2) (w : ℂ) :
    HasLaw (fun ω ↦ (w * Z ω).re) (stableMeasure α 0 ‖w‖₊ 0) P := by
  rw [← map_re_mul_isotropicComplexStableMeasure hα w]
  exact (hasLaw_map (X := fun z : ℂ ↦ (w * z).re) (by fun_prop)).comp hZ

/-- **Characterization by real projections.** For `0 < α < 2`, a finite measure on `ℂ` is the
isotropic complex symmetric `α`-stable law exactly when, for every `w : ℂ`, the real projection
`z ↦ Re (w * z)` maps it to `stableMeasure α 0 ‖w‖₊ 0`. -/
theorem eq_isotropicComplexStableMeasure_iff (hα : α ∈ Ioo 0 2) {μ : Measure ℂ} :
    μ = isotropicComplexStableMeasure α ↔
      ∀ w : ℂ, μ.map (fun z ↦ (w * z).re) = stableMeasure α 0 ‖w‖₊ 0 := by
  have := isProbabilityMeasure_isotropicComplexStableMeasure hα
  refine ⟨fun h w ↦ h ▸ map_re_mul_isotropicComplexStableMeasure hα w, fun h ↦ ?_⟩
  -- The projection `w = 0` shows that `μ` is a probability measure.
  have : IsProbabilityMeasure μ := by
    have := isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩ (by simp) ‖(0 : ℂ)‖₊ 0
    have h0 := h 0
    constructor
    rw [← preimage_univ (f := fun z : ℂ ↦ (0 * z).re), ← Measure.map_apply (by fun_prop)
      MeasurableSet.univ, h0, measure_univ]
  exact Measure.ext_of_map_re_mul fun w ↦ by
    simp only [RCLike.re_to_complex]
    rw [h, map_re_mul_isotropicComplexStableMeasure hα]

/-- **Rotation invariance.** Multiplication by a complex number of modulus one preserves the
isotropic complex symmetric `α`-stable law, `0 < α < 2`. -/
theorem map_mul_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2) {u : ℂ} (hu : ‖u‖ = 1) :
    (isotropicComplexStableMeasure α).map (u * ·) = isotropicComplexStableMeasure α := by
  have := isProbabilityMeasure_isotropicComplexStableMeasure hα
  refine (eq_isotropicComplexStableMeasure_iff hα).2 fun w ↦ ?_
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, ← mul_assoc]
  rw [map_re_mul_isotropicComplexStableMeasure hα (w * u), nnNorm_mul,
    (NNReal.coe_eq_one (r := ‖u‖₊)).1 hu, mul_one]

/-- For `0 < α < 2` and `p < α`, `p ≠ ∞`, the isotropic complex stable law lies in `Lᵖ`: its
real and imaginary parts are real symmetric stable variables. -/
theorem memLp_id_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hpα : p.toReal < α) : MemLp id p (isotropicComplexStableMeasure α) := by
  have hre (w : ℂ) : MemLp (fun z ↦ (w * z).re) p (isotropicComplexStableMeasure α) := by
    have h := (memLp_id_stableMeasure_iff (β := 0) (s := ‖w‖₊) (m := 0) ⟨hα.1, hα.2.le⟩
      (by simp) hp).2 (Or.inr (Or.inr hpα))
    rw [← map_re_mul_isotropicComplexStableMeasure hα w] at h
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 h
  -- `z = Re (1 * z) + Re (-I * z) * I`.
  convert (hre 1).ofReal.add ((hre (-Complex.I)).ofReal.mul_const Complex.I) using 1
  funext z
  simp [Complex.re_add_im]

/-- For `0 < α < 2`, the isotropic complex stable law has nonzero `Lᵖ` norm for every `p ≠ 0`. -/
theorem eLpNorm_id_isotropicComplexStableMeasure_ne_zero (hα : α ∈ Ioo 0 2) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) : eLpNorm id p (isotropicComplexStableMeasure α) ≠ 0 := by
  -- The real part already has nonzero `Lᵖ` norm, and `|Re z| ≤ ‖z‖`.
  have hre : eLpNorm (fun z : ℂ ↦ (1 * z).re) p (isotropicComplexStableMeasure α) ≠ 0 := by
    rw [← Function.id_comp (fun z : ℂ ↦ (1 * z).re),
      ← eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop),
      map_re_mul_isotropicComplexStableMeasure hα, nnNorm_one]
    exact eLpNorm_id_stableMeasure_ne_zero ⟨hα.1, hα.2.le⟩ (by simp) 0 one_ne_zero hp₀
  refine fun h ↦ hre (le_antisymm ?_ zero_le)
  rw [← h]
  exact eLpNorm_mono (by fun_prop) fun z ↦ by simpa using Complex.abs_re_le_norm z

/-- For `0 < α < 2` and `0 < p < α`, `p ≠ ∞`, the isotropic complex stable law has positive finite
`Lᵖ` norm. -/
theorem toReal_eLpNorm_id_isotropicComplexStableMeasure_pos (hα : α ∈ Ioo 0 2) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hpα : p.toReal < α) :
    0 < (eLpNorm id p (isotropicComplexStableMeasure α)).toReal :=
  ENNReal.toReal_pos (eLpNorm_id_isotropicComplexStableMeasure_ne_zero hα hp₀)
    (memLp_id_isotropicComplexStableMeasure hα hp hpα).eLpNorm_lt_top.ne

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} {α : ℝ}
  {X : ι → Ω → ℂ} {σ : ι → ℝ≥0}

/-- **Linear combinations of independent isotropic complex stable variables.** For `0 < α < 2`,
if the variables indexed by `s` are independent and `X i` has the isotropic complex symmetric
`α`-stable law scaled by `σ i`, then `∑ i ∈ s, a i * X i` has the law of such a variable scaled
by `(∑ i ∈ s, (‖a i‖ * σ i) ^ α) ^ (1 / α)`. -/
theorem hasLaw_sum_mul_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2)
    (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i)
      ((isotropicComplexStableMeasure α).map fun z ↦ ((σ i : ℝ≥0) : ℂ) * z) P) (a : ι → ℂ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      ((isotropicComplexStableMeasure α).map
        fun z ↦ (((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹ : ℝ≥0) : ℂ) * z) P := by
  have := hInd.isProbabilityMeasure
  have := isProbabilityMeasure_isotropicComplexStableMeasure hα
  have hmeas : AEMeasurable (fun ω ↦ ∑ i ∈ s, a i * X i ω) P :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hLaw i hi).aemeasurable.const_mul _
  refine ⟨hmeas, Measure.ext_of_map_re_mul fun w ↦ ?_⟩
  -- Each real projection `Re (w * ∑ i, a i * X i)` is a sum of independent real symmetric
  -- stable variables `Re ((w * a i) * X i)` of scales `‖w‖ * ‖a i‖ * σ i`.
  have hY (i : ι) (hi : i ∈ s) :
      HasLaw (fun ω ↦ ((w * a i) * X i ω).re) (stableMeasure α 0 (‖w * a i‖₊ * σ i) 0) P := by
    -- Scaling by `σ i` multiplies the scale of every real projection by `σ i`.
    have h := (hasLaw_map (X := fun z : ℂ ↦ ((w * a i) * z).re) (by fun_prop)).comp (hLaw i hi)
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h
    simp only [Function.comp_def, ← mul_assoc] at h
    rwa [map_re_mul_isotropicComplexStableMeasure hα, nnNorm_mul (w * a i), Complex.nnNorm_real,
      NNReal.nnNorm_eq] at h
  have hYInd : iIndepFun (s.restrict fun i ω ↦ ((w * a i) * X i ω).re) P :=
    hInd.comp (fun i z ↦ ((w * a i) * z).re) fun _ ↦ by fun_prop
  have h := hYInd.hasLaw_sum_mul_stableMeasure ⟨hα.1, hα.2.le⟩ hY fun _ ↦ 1
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmeas,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, ← mul_assoc, RCLike.re_to_complex]
  rw [map_re_mul_isotropicComplexStableMeasure hα]
  have hsum : (fun ω ↦ (w * ∑ i ∈ s, a i * X i ω).re) =
      fun ω ↦ ∑ i ∈ s, 1 * ((w * a i) * X i ω).re := by
    funext ω
    simp [Finset.mul_sum, Complex.re_sum, mul_assoc]
  rw [hsum, h.map_eq]
  congr 1
  -- The scales agree: `(∑ i, (‖w‖ ‖a i‖ σ i) ^ α) ^ (1 / α) = ‖w‖ * c`.
  simp only [nnNorm_one, one_mul, nnNorm_mul, NNReal.mul_rpow, mul_assoc]
  rw [← Finset.mul_sum, NNReal.mul_rpow, NNReal.rpow_rpow_inv hα.1.ne', Complex.nnNorm_real,
    NNReal.nnNorm_eq]

/-- The `Lᵖ` norm, for every exponent, of a complex linear combination of independent isotropic
complex symmetric `α`-stable variables of scales `σ i`, `0 < α < 2`, is
`(∑ i ∈ s, (‖a i‖ * σ i) ^ α) ^ (1 / α)` times the `Lᵖ` norm of a unit-scale one. -/
theorem eLpNorm_sum_mul_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2)
    (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i)
      ((isotropicComplexStableMeasure α).map fun z ↦ ((σ i : ℝ≥0) : ℂ) * z) P) (a : ι → ℂ)
    (p : ℝ≥0∞) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, a i * X i ω) p P =
      ((∑ i ∈ s, (‖a i‖₊ * σ i) ^ α) ^ α⁻¹ : ℝ≥0) *
        eLpNorm id p (isotropicComplexStableMeasure α) := by
  rw [(hInd.hasLaw_sum_mul_isotropicComplexStableMeasure hα hLaw a).eLpNorm_eq_enorm_mul_of_map_mul]
  simp only [eNorm_eq_nnNorm, Complex.nnNorm_real, NNReal.nnNorm_eq]

end ProbabilityTheory.iIndepFun

namespace TauCeti.Probability

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {α : ℝ}

/-- In complex `Lᵖ`, a linear combination of independent isotropic complex symmetric `α`-stable
variables of scales `σ i`, `0 < α < 2`, has norm `c * (∑ i ∈ s, (‖a i‖ * σ i) ^ α) ^ (1 / α)`,
where `c` is the `Lᵖ` norm of a unit-scale one. -/
theorem norm_sum_smul_isotropicComplexStableMeasure (hα : α ∈ Ioo 0 2) {σ : ι → ℝ≥0}
    (g : ι → Lp ℂ p P) (s : Finset ι) (hInd : iIndepFun (s.restrict fun i ↦ (g i : Ω → ℂ)) P)
    (hLaw : ∀ i ∈ s, HasLaw (g i)
      ((isotropicComplexStableMeasure α).map fun z ↦ ((σ i : ℝ≥0) : ℂ) * z) P) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i • g i‖ = (eLpNorm id p (isotropicComplexStableMeasure α)).toReal *
      (∑ i ∈ s, (‖a i‖ * σ i) ^ α) ^ α⁻¹ := by
  rw [Lp.norm_sum_smul_eq_toReal_eLpNorm]
  simp only [smul_eq_mul]
  rw [hInd.eLpNorm_sum_mul_isotropicComplexStableMeasure hα hLaw a p,
    ENNReal.toReal_mul, ENNReal.coe_toReal, mul_comm]
  simp [NNReal.coe_rpow, NNReal.coe_sum]

end TauCeti.Probability
