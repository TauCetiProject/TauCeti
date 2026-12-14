/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.MeasureTheory.Integral.Entropy.Pi

/-!
# Poincaré and log-Sobolev tensorization on finite Hilbert products

A finite product of probability measures satisfying Poincaré inequalities with a common
nonnegative constant satisfies the same inequality on the Hilbert product `PiLp 2 E`.
For different factor constants, their finite maximum is valid. The product law is transported
from `Measure.pi` to `PiLp 2 E`; its derivative energy uses the squared Hilbert norm, with no
factor one half. The statements include the empty product, whose maximum constant is zero.
Conversely, every marginal of the product inherits the inequality of the product.

The same three statements hold for the logarithmic Sobolev inequality
`MeasureTheory.Measure.LogSobolevInequality`. There the Efron–Stein inequality is replaced by
the subadditivity of entropy on finite products (`TauCeti.entropy_pi_le`): the entropy of `f²`
under the product is at most the sum of the mean entropies of its one-coordinate sections, and
each section satisfies the factor inequality with the matching coordinate of the gradient.

## Main results

* `MeasureTheory.Measure.PoincareInequality.piLp` and
  `MeasureTheory.Measure.LogSobolevInequality.piLp`: tensorization with a common constant.
* `MeasureTheory.Measure.PoincareInequality.piLp_sup` and
  `MeasureTheory.Measure.LogSobolevInequality.piLp_sup`: tensorization with the maximum of the
  factor constants.
* `MeasureTheory.Measure.PoincareInequality.of_piLp` and
  `MeasureTheory.Measure.LogSobolevInequality.of_piLp`: the marginals inherit the inequality.

The finite-product statement and Hilbert-space normalization are adapted from the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/65810c73f9dd7945fc646ab484cb19d673f5291d/formalization/FunctionalInequalities/Poincare/FiniteProduct/Tensorization.lean).
The fixed-constant tensorization principle is Proposition 4.3.1 in Bakry, Gentil and Ledoux,
*Analysis and Geometry of Markov Diffusion Operators* (2014). Here it is proved directly for
smooth L² tests of finite derivative energy using the Efron–Stein inequality; no identification
with a Markov-generator domain or an optimal spectral-gap constant is asserted. For the
tensorization of logarithmic Sobolev inequalities see §2.3 of Anderson, Guionnet and Zeitouni,
*An Introduction to Random Matrices* (2010).
-/

public section

noncomputable section

open ProbabilityTheory
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory.Measure


section Marginals

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- The projection of a finite `PiLp 2` product onto a coordinate pushes the product law to the
factor law. -/
private theorem measurePreserving_proj_map_pi (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i)
      ((Measure.pi μ).map (WithLp.toLp 2)) (μ i) := by
  classical
  refine ⟨(PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable, ?_⟩
  rw [Measure.map_map (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable
    (WithLp.measurable_toLp 2 _)]
  exact (measurePreserving_eval μ i).map_eq

omit [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, SecondCountableTopology (E i)] in
/-- Precomposition with a coordinate projection of `PiLp 2 E` preserves the norm of the
derivative of a differentiable function. -/
private theorem norm_fderiv_comp_proj {i : ι} {f : E i → ℝ} (hf : Differentiable ℝ f)
    (x : PiLp 2 E) :
    ‖fderiv ℝ (fun y : PiLp 2 E ↦ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) y)) x‖ =
      ‖fderiv ℝ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) x)‖ := by
  classical
  let q := (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i)
  have hderiv : fderiv ℝ (fun y : PiLp 2 E ↦ f (q y)) x = (fderiv ℝ f (q x)).comp q := by
    simpa only [Function.comp_def] using ((hf (q x)).hasFDerivAt.comp x q.hasFDerivAt).fderiv
  rw [hderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ f (q x))) fun y ↦ ?_
    exact ((fderiv ℝ f (q x)).le_opNorm (q y)).trans
      (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (norm_nonneg _))
  · refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg ((fderiv ℝ f (q x)).comp q)) fun y ↦ ?_
    have hle := ((fderiv ℝ f (q x)).comp q).le_opNorm (PiLp.single 2 i y)
    simpa only [ContinuousLinearMap.comp_apply, q, PiLp.proj_apply,
      PiLp.ofLp_single, Pi.single_eq_same, PiLp.norm_single] using hle

/-- A test function of finite derivative energy on a factor, lifted to a finite `PiLp 2`
product through the coordinate projection, keeps its finite derivative energy and the same
energy. -/
private theorem memLp_and_integral_norm_fderiv_comp_proj (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {f : E i → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdf : MemLp (fun y ↦ ‖fderiv ℝ f y‖) 2 (μ i)) :
    MemLp (fun x : PiLp 2 E ↦ ‖fderiv ℝ (fun y ↦ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) y))
      x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2)) ∧
    (∫ x, ‖fderiv ℝ (fun y ↦ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) y)) x‖ ^ 2
      ∂(Measure.pi μ).map (WithLp.toLp 2)) = ∫ y, ‖fderiv ℝ f y‖ ^ 2 ∂μ i := by
  set ρ := (Measure.pi μ).map (WithLp.toLp 2)
  set q := (PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i)
  have hm : MeasurePreserving q ρ (μ i) := measurePreserving_proj_map_pi μ i
  have hn (x : PiLp 2 E) :
      ‖fderiv ℝ (fun y : PiLp 2 E ↦ f (q y)) x‖ = ‖fderiv ℝ f (q x)‖ :=
    norm_fderiv_comp_proj (hf.differentiable (by simp)) x
  refine ⟨?_, ?_⟩
  · simp only [hn]
    exact hdf.comp_measurePreserving hm
  · simp only [hn]
    have hint : AEStronglyMeasurable (fun y ↦ ‖fderiv ℝ f y‖ ^ 2) (ρ.map q) :=
      hm.map_eq.symm ▸ hdf.integrable_sq.aestronglyMeasurable
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hint]

/-- Every marginal of a finite `PiLp 2` product inherits its Poincaré inequality. -/
theorem PoincareInequality.of_piLp {μ : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ}
    (h : PoincareInequality ((Measure.pi μ).map (WithLp.toLp 2)) C) (i : ι) :
    PoincareInequality (μ i) C := by
  have hm := measurePreserving_proj_map_pi μ i
  rw [PoincareInequality_def]
  intro f hf hfL hdf
  obtain ⟨hd, he⟩ := memLp_and_integral_norm_fderiv_comp_proj μ i hf hdf
  have hv := h.apply (fun x ↦ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) x))
    (hf.comp (ContinuousLinearMap.contDiff _)) (hfL.comp_measurePreserving hm) hd
  rwa [hm.variance_fun_comp hfL.aemeasurable, he] at hv

/-- Every marginal of a finite `PiLp 2` product inherits its logarithmic Sobolev inequality. -/
theorem LogSobolevInequality.of_piLp {μ : ∀ i, Measure (E i)}
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ}
    (h : LogSobolevInequality ((Measure.pi μ).map (WithLp.toLp 2)) C) (i : ι) :
    LogSobolevInequality (μ i) C := by
  have hm := measurePreserving_proj_map_pi μ i
  rw [LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  obtain ⟨hd, he⟩ := memLp_and_integral_norm_fderiv_comp_proj μ i hf hdf
  have hv := h.apply (fun x ↦ f ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i) x))
    (hf.comp (ContinuousLinearMap.contDiff _)) hd
    (hm.integrable_comp_of_integrable hf2) (hm.integrable_comp_of_integrable hf2log)
  rwa [hm.entropy_comp (g := fun y ↦ f y ^ 2) (hf.continuous.pow 2).aemeasurable, he] at hv

end Marginals

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

/-- The norms of the coordinates of the gradient of a smooth function on `PiLp 2 E` of finite
derivative energy are square-integrable under the product measure. -/
private theorem memLp_norm_gradient_toLp_apply (μ : ∀ i, Measure (E i))
    {f : PiLp 2 E → ℝ}
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2))) (i : ι) :
    MemLp (fun x ↦ ‖gradient f (WithLp.toLp 2 x) i‖) 2 (Measure.pi μ) := by
  have hm : MeasurePreserving (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) (Measure.pi μ)
      ((Measure.pi μ).map (WithLp.toLp 2)) := ⟨WithLp.measurable_toLp 2 _, rfl⟩
  have hGL : MemLp (fun x ↦ ‖gradient f (WithLp.toLp 2 x)‖) 2 (Measure.pi μ) := by
    simpa only [Function.comp_def, TauCeti.norm_gradient_eq_norm_fderiv] using
      hD.comp_measurePreserving hm
  exact hGL.mono' (((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable.comp
      ((TauCeti.measurable_gradient f).comp hm.measurable)).norm.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using
        PiLp.norm_apply_le (gradient f (WithLp.toLp 2 x)) i)

/-- The derivative energy of a smooth function on `PiLp 2 E` under the product law is the sum
over the coordinates of the energies of the corresponding coordinates of its gradient. -/
private theorem sum_lintegral_norm_gradient_toLp_apply_sq (μ : ∀ i, Measure (E i))
    {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2))) :
    (∑ i, ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ) =
      ENNReal.ofReal (∫ z, ‖fderiv ℝ f z‖ ^ 2 ∂(Measure.pi μ).map (WithLp.toLp 2)) := by
  classical
  have hGim (i : ι) : Measurable (fun x ↦ ‖gradient f (WithLp.toLp 2 x) i‖) :=
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable.comp
      ((TauCeti.measurable_gradient f).comp (WithLp.measurable_toLp 2 _))).norm
  rw [ofReal_integral_eq_lintegral_ofReal hD.integrable_sq (ae_of_all _ fun z ↦ sq_nonneg _),
    lintegral_map'
      ((hf.continuous_fderiv (by simp)).norm.measurable.pow_const 2).ennreal_ofReal.aemeasurable
      (WithLp.measurable_toLp 2 _).aemeasurable,
    ← lintegral_finsetSum' _ (fun i _ ↦ ((hGim i).ennreal_ofReal.pow_const 2).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [] with x
  rw [← TauCeti.norm_gradient_eq_norm_fderiv, PiLp.norm_sq_eq_of_L2 E]
  simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _)]

/-- The mean variance of the one-coordinate sections of a smooth `f` on `PiLp 2 E` of finite
derivative energy is bounded by the Poincaré inequality of the factor applied to each section. -/
private theorem lintegral_evariance_update_le [DecidableEq ι] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ≥0} (i : ι) (hμ : (μ i).PoincareInequality C)
    {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2)))
    (hFL : MemLp (fun x ↦ f (WithLp.toLp 2 x)) 2 (Measure.pi μ)) :
    (∫⁻ x, evariance (fun y ↦ f (WithLp.toLp 2 (Function.update x i y))) (μ i)
        ∂Measure.pi μ) ≤
      (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ := by
  have hGim : Measurable (fun x ↦ ‖gradient f (WithLp.toLp 2 x) i‖) :=
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable.comp
      ((TauCeti.measurable_gradient f).comp (WithLp.measurable_toLp 2 _))).norm
  have hsec : ∀ᵐ x ∂Measure.pi μ,
      evariance (fun y ↦ f (WithLp.toLp 2 (Function.update x i y))) (μ i) ≤
        (C : ℝ≥0∞) * ∫⁻ y, (ENNReal.ofReal
          ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i := by
    filter_upwards [TauCeti.ae_memLp_pi_update μ i hFL,
      TauCeti.ae_memLp_pi_update μ i (memLp_norm_gradient_toLp_apply μ hD i)] with x hxF hxG
    have hs : ContDiff ℝ ∞ (fun y ↦ f (WithLp.toLp 2 (Function.update x i y))) :=
      hf.comp (PiLp.contDiff_toLp.comp (contDiff_update ∞ x i))
    have hnorm (y : E i) :
        ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖ =
          ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ :=
      PiLp.norm_fderiv_update f x i y (hf.differentiable (by simp) _)
    have hsecD : MemLp (fun y ↦ ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z)))
        y‖) 2 (μ i) := by simpa only [hnorm] using hxG
    have hv := hμ.apply _ hs hxF hsecD
    rw [← hxF.ofReal_variance_eq]
    calc
      _ ≤ ENNReal.ofReal ((C : ℝ) *
          ∫ y, ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ ^ 2 ∂μ i) :=
        ENNReal.ofReal_le_ofReal (by simpa only [hnorm] using hv)
      _ = _ := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ofReal_integral_eq_lintegral_ofReal hxG.integrable_sq
            (ae_of_all _ fun y ↦ sq_nonneg _)]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  calc
    _ ≤ ∫⁻ x, (C : ℝ≥0∞) * ∫⁻ y, (ENNReal.ofReal
          ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i ∂Measure.pi μ :=
      lintegral_mono_ae hsec
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        TauCeti.lintegral_pi_update μ (hGim.ennreal_ofReal.pow_const 2) i]

/-- A finite Hilbert product of probability measures with a common nonnegative Poincaré
constant satisfies the same Poincaré inequality. -/
theorem PoincareInequality.piLp (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ℝ≥0) (hμ : ∀ i, (μ i).PoincareInequality C) :
    ((Measure.pi μ).map (WithLp.toLp 2)).PoincareInequality C := by
  classical
  rw [PoincareInequality_def]
  intro f hf hL hD
  have hm : MeasurePreserving (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) (Measure.pi μ)
      ((Measure.pi μ).map (WithLp.toLp 2)) := ⟨WithLp.measurable_toLp 2 _, rfl⟩
  have hFL : MemLp (fun x ↦ f (WithLp.toLp 2 x)) 2 (Measure.pi μ) :=
    hL.comp_measurePreserving hm
  have hFm : Measurable fun x ↦ f (WithLp.toLp 2 x) := hf.continuous.measurable.comp hm.measurable
  have hv := (TauCeti.Probability.efronStein μ hFm hFL).trans
    (Finset.sum_le_sum fun i _ ↦ lintegral_evariance_update_le μ i (hμ i) hf hD hFL)
  rw [← Finset.mul_sum, sum_lintegral_norm_gradient_toLp_apply_sq μ hf hD,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← hFL.ofReal_variance_eq, hm.variance_fun_comp hf.continuous.measurable.aemeasurable] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hv

/-- A finite Hilbert product satisfies the Poincaré inequality with the maximum of its
nonnegative factor constants. For an empty family the maximum is zero. -/
theorem PoincareInequality.piLp_sup (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (C : ι → ℝ≥0)
    (hμ : ∀ i, (μ i).PoincareInequality (C i)) :
    ((Measure.pi μ).map (WithLp.toLp 2)).PoincareInequality (Finset.univ.sup C : ℝ≥0) := by
  classical
  apply PoincareInequality.piLp μ (Finset.univ.sup C)
  intro i
  exact (hμ i).mono (by exact_mod_cast Finset.le_sup (f := C) (Finset.mem_univ i))

/-- The mean entropy of the one-coordinate sections of `f²`, for a smooth `f` on `PiLp 2 E` of
finite derivative energy, is bounded by the log-Sobolev inequality of the factor applied to each
section: the derivative of a section is the matching coordinate of the gradient of `f`. -/
private theorem lintegral_entropyAlong_sq_le [DecidableEq ι] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] {C : ℝ≥0} (i : ι) (hμ : (μ i).LogSobolevInequality C)
    {f : PiLp 2 E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hD : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 ((Measure.pi μ).map (WithLp.toLp 2)))
    (hF2 : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2) (Measure.pi μ))
    (hF2log : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2 *
      Real.log (f (WithLp.toLp 2 x) ^ 2)) (Measure.pi μ)) :
    (∫⁻ x, ENNReal.ofReal
        (TauCeti.entropyAlong μ (fun x ↦ f (WithLp.toLp 2 x) ^ 2) i x) ∂Measure.pi μ) ≤
      ENNReal.ofReal (2 * C) *
        ∫⁻ x, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 x) i‖) ^ 2 ∂Measure.pi μ := by
  have hGim : Measurable (fun x ↦ ‖gradient f (WithLp.toLp 2 x) i‖) :=
    ((PiLp.proj 2 E i : PiLp 2 E →L[ℝ] E i).continuous.measurable.comp
      ((TauCeti.measurable_gradient f).comp (WithLp.measurable_toLp 2 _))).norm
  have hsec : ∀ᵐ x ∂Measure.pi μ,
      ENNReal.ofReal (TauCeti.entropyAlong μ (fun x ↦ f (WithLp.toLp 2 x) ^ 2) i x) ≤
        ENNReal.ofReal (2 * C) *
          ∫⁻ y, (ENNReal.ofReal
            ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i := by
    filter_upwards [TauCeti.ae_memLp_pi_update μ i (memLp_one_iff_integrable.2 hF2),
      TauCeti.ae_memLp_pi_update μ i (memLp_one_iff_integrable.2 hF2log),
      TauCeti.ae_memLp_pi_update μ i (memLp_norm_gradient_toLp_apply μ hD i)]
      with x hx2 hxlog hxG
    have hs : ContDiff ℝ ∞ (fun y ↦ f (WithLp.toLp 2 (Function.update x i y))) :=
      hf.comp (PiLp.contDiff_toLp.comp (contDiff_update ∞ x i))
    have hnorm (y : E i) :
        ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z))) y‖ =
          ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ :=
      PiLp.norm_fderiv_update f x i y (hf.differentiable (by simp) _)
    have hsecD : MemLp (fun y ↦ ‖fderiv ℝ (fun z ↦ f (WithLp.toLp 2 (Function.update x i z)))
        y‖) 2 (μ i) := by simpa only [hnorm] using hxG
    have hv := hμ.apply _ hs hsecD (memLp_one_iff_integrable.1 hx2)
      (memLp_one_iff_integrable.1 hxlog)
    rw [TauCeti.entropyAlong_def]
    calc
      _ ≤ ENNReal.ofReal (2 * C *
          ∫ y, ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖ ^ 2 ∂μ i) :=
        ENNReal.ofReal_le_ofReal (by simpa only [hnorm] using hv)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
          hxG.integrable_sq (ae_of_all _ fun y ↦ sq_nonneg _)]
        simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2 * C) *
        ∫⁻ y, (ENNReal.ofReal ‖gradient f (WithLp.toLp 2 (Function.update x i y)) i‖) ^ 2 ∂μ i
          ∂Measure.pi μ := lintegral_mono_ae hsec
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        TauCeti.lintegral_pi_update μ (hGim.ennreal_ofReal.pow_const 2) i]

/-- **Tensorization of the logarithmic Sobolev inequality.** A finite Hilbert product of
probability measures with a common nonnegative log-Sobolev constant satisfies the same
log-Sobolev inequality. The entropy of `f²` under the product is at most the sum of the mean
entropies of its one-coordinate sections (`TauCeti.entropy_pi_le`), and each section entropy is
bounded by the factor inequality applied to the section, whose gradient is the corresponding
coordinate of the gradient of `f`. -/
theorem LogSobolevInequality.piLp (μ : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (μ i)]
    (C : ℝ≥0) (hμ : ∀ i, (μ i).LogSobolevInequality C) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality C := by
  classical
  rw [LogSobolevInequality_def]
  intro f hf hD hf2 hf2log
  have hm : MeasurePreserving (WithLp.toLp 2 : (∀ i, E i) → PiLp 2 E) (Measure.pi μ)
      ((Measure.pi μ).map (WithLp.toLp 2)) := ⟨WithLp.measurable_toLp 2 _, rfl⟩
  have hF2log : Integrable (fun x ↦ f (WithLp.toLp 2 x) ^ 2 *
      Real.log (f (WithLp.toLp 2 x) ^ 2)) (Measure.pi μ) :=
    hm.integrable_comp_of_integrable hf2log
  have hent : (Measure.pi μ).entropy (fun x ↦ f (WithLp.toLp 2 x) ^ 2) =
      ((Measure.pi μ).map (WithLp.toLp 2)).entropy (fun z ↦ f z ^ 2) :=
    hm.entropy_comp (g := fun z ↦ f z ^ 2) (hf.continuous.pow 2).aemeasurable
  have hv := (TauCeti.entropy_pi_le μ (ae_of_all _ fun x ↦ sq_nonneg (f (WithLp.toLp 2 x)))
    ((hf.continuous.measurable.comp hm.measurable).pow_const 2).aestronglyMeasurable
      hF2log).trans (Finset.sum_le_sum fun i _ ↦ lintegral_entropyAlong_sq_le μ i (hμ i) hf hD
        (hm.integrable_comp_of_integrable hf2) hF2log)
  rw [← Finset.mul_sum, sum_lintegral_norm_gradient_toLp_apply_sq μ hf hD,
    ← ENNReal.ofReal_mul (by positivity), hent] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ sq_nonneg _))).mp hv

/-- A finite Hilbert product satisfies the logarithmic Sobolev inequality with the maximum of
its nonnegative factor constants. For an empty family the maximum is zero. -/
theorem LogSobolevInequality.piLp_sup (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (C : ι → ℝ≥0)
    (hμ : ∀ i, (μ i).LogSobolevInequality (C i)) :
    ((Measure.pi μ).map (WithLp.toLp 2)).LogSobolevInequality (Finset.univ.sup C : ℝ≥0) := by
  classical
  apply LogSobolevInequality.piLp μ (Finset.univ.sup C)
  intro i
  exact (hμ i).mono (by exact_mod_cast Finset.le_sup (f := C) (Finset.mem_univ i))

end MeasureTheory.Measure
