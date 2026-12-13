/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Sobolev.GraphStep.Density
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Comp
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Ladyzhenskaya's inequality in dimension two

Let `E` be a two-dimensional real inner product space with its volume measure. Ladyzhenskaya's
inequality bounds the `L⁴` norm of a function on `E` by its `L²` norm and the `L²` norm of its
derivative,

`‖u‖₄² ≤ ‖u‖₂ ‖∇u‖₂`, that is, `∫ ‖u‖⁴ ≤ (∫ ‖u‖²) (∫ ‖∇u‖²)`.

This is the two-dimensional Gagliardo–Nirenberg inequality with the exponent `θ = 1 / 2` forced by
scaling. It is the estimate that controls the convective term of the two-dimensional
Navier–Stokes equations in the energy space. Here `‖∇u x‖` is the operator norm of
`fderiv ℝ u x`, which is at most its Hilbert–Schmidt norm; with the Hilbert–Schmidt norm the
classical statement carries the constant `2`, which the inequality above improves.

## Main results

* `OrthonormalBasis.lintegral_eNorm_pow_four_le`: the product form
  `∫ ‖u‖⁴ ≤ (∫ ‖u‖ ‖∂₁u‖) (∫ ‖u‖ ‖∂₂u‖)` for the partial derivatives along an orthonormal
  basis, for a compactly supported `C¹` map `u` with values in a real inner product space.
* `TauCeti.eLpNorm_four_sq_le_of_finrank_eq_two` and
  `TauCeti.integral_norm_pow_four_le_of_finrank_eq_two`: Ladyzhenskaya's inequality for compactly
  supported `C¹` maps, in `eLpNorm` and in integral form.
* `TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_of_finrank_eq_two`: the inequality for fields in
  `L²`, with values in a real Hilbert space, that have a weak derivative in `L²`.
* `TauCeti.W1p.eLpNorm_value_four_sq_le_of_finrank_eq_two` and
  `TauCeti.W1p.memLp_value_four_of_finrank_eq_two`: the inequality on `W^{1,2}(E)`, so
  `W^{1,2}(E)` embeds in `L⁴(E)`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two`: the inequality
  `‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂` for fields of operators `V` with weak derivative `W`, with pointwise
  operator norms, from the inequality for the two columns of `V` in an orthonormal basis, and
  the resulting embedding `TauCeti.HasWeakFDerivOn.memLp_four_of_finrank_eq_two` into `L⁴`.

## Proof

By the one-dimensional bound `‖v s‖² ≤ ∫ ‖v‖ ‖v'‖`
(`HasCompactSupport.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv`), applied on the horizontal and
the vertical line through a point of the coordinate plane, `‖u (s, t)‖² ≤ A t` and
`‖u (s, t)‖² ≤ B s`, where `A t` and `B s` integrate `‖u‖ ‖∂₁u‖` and `‖u‖ ‖∂₂u‖` along these
lines. Multiplying and integrating by Tonelli's theorem gives the product form, which transfers to
`E` through an orthonormal basis. Hölder's inequality `∫ ‖u‖ ‖∇u‖ ≤ ‖u‖₂ ‖∇u‖₂`
(`TauCeti.lintegral_enorm_mul_enorm_le`) bounds each factor. The inequality extends to fields with
a weak derivative by the density of smooth compactly supported fields
(`TauCeti.HasWeakFDerivOn.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff`), and `W^{1,2}(E)` is
the real-valued case.

## References

* O. A. Ladyzhenskaya, *The Mathematical Theory of Viscous Incompressible Flow*, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
-/

public section

open MeasureTheory Set Filter Topology Module TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Ladyzhenskaya's inequality on the coordinate plane `ℝ × ℝ`, in product form. -/
private theorem lintegral_eNorm_pow_four_le_prod {w : ℝ × ℝ → F} (hc : HasCompactSupport w)
    (hw : ContDiff ℝ 1 w) :
    ∫⁻ p, ‖w p‖ₑ ^ 4 ≤ (∫⁻ p, ‖w p‖ₑ * ‖fderiv ℝ w p (1, 0)‖ₑ) *
      ∫⁻ p, ‖w p‖ₑ * ‖fderiv ℝ w p (0, 1)‖ₑ := by
  have hdiff := hw.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ w) := hw.continuous_fderiv one_ne_zero
  set f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖w p‖ₑ * ‖fderiv ℝ w p (1, 0)‖ₑ with hf_def
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ‖w p‖ₑ * ‖fderiv ℝ w p (0, 1)‖ₑ with hg_def
  have hw' : Measurable fun p ↦ ‖w p‖ₑ := (continuous_eNorm.comp hw.continuous).measurable
  have hf : Measurable f :=
    hw'.mul (continuous_eNorm.comp (hcont.clm_apply continuous_const)).measurable
  have hg : Measurable g :=
    hw'.mul (continuous_eNorm.comp (hcont.clm_apply continuous_const)).measurable
  -- Bound `‖w‖²` by the integrals along the horizontal and the vertical line through a point.
  have hA (s t : ℝ) : ‖w (s, t)‖ₑ ^ 2 ≤ ∫⁻ r, f (r, t) := by
    have hcs : HasCompactSupport fun r ↦ w (r, t) :=
      HasCompactSupport.intro (hc.image continuous_fst) fun r hr ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hr ⟨_, h, rfl⟩
    have hder (r : ℝ) : deriv (fun r ↦ w (r, t)) r = fderiv ℝ w (r, t) (1, 0) :=
      ((hdiff (r, t)).hasFDerivAt.comp_hasDerivAt r
        (HasDerivAt.prodMk (hasDerivAt_id r) (hasDerivAt_const r t))).deriv
    simpa only [hf_def, hder] using hcs.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv
      (hw.comp (contDiff_id.prodMk contDiff_const)) s
  have hB (s t : ℝ) : ‖w (s, t)‖ₑ ^ 2 ≤ ∫⁻ r, g (s, r) := by
    have hcs : HasCompactSupport fun r ↦ w (s, r) :=
      HasCompactSupport.intro (hc.image continuous_snd) fun r hr ↦
        image_eq_zero_of_notMem_tsupport fun h ↦ hr ⟨_, h, rfl⟩
    have hder (r : ℝ) : deriv (fun r ↦ w (s, r)) r = fderiv ℝ w (s, r) (0, 1) :=
      ((hdiff (s, r)).hasFDerivAt.comp_hasDerivAt r
        (HasDerivAt.prodMk (hasDerivAt_const r s) (hasDerivAt_id r))).deriv
    simpa only [hg_def, hder] using hcs.eNorm_sq_le_lintegral_eNorm_mul_eNorm_deriv
      (hw.comp (contDiff_const.prodMk contDiff_id)) t
  calc ∫⁻ p, ‖w p‖ₑ ^ 4 ≤ ∫⁻ p, (∫⁻ r, g (p.1, r)) * ∫⁻ r, f (r, p.2) :=
        -- `‖w p‖⁴ = ‖w p‖² ‖w p‖²`, with one squared factor bounded along each coordinate line.
        lintegral_mono fun p ↦ (pow_add _ 2 2).trans_le (mul_le_mul' (hB p.1 p.2) (hA p.1 p.2))
    _ = (∫⁻ s, ∫⁻ r, g (s, r)) * ∫⁻ t, ∫⁻ r, f (r, t) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hg.lintegral_prod_right'.aemeasurable
          hf.lintegral_prod_left'.aemeasurable
    _ = (∫⁻ p, f p) * ∫⁻ p, g p := by
        rw [Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable,
          lintegral_prod_symm _ hf.aemeasurable, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ladyzhenskaya's inequality in product form.** For an orthonormal basis `b` of a
two-dimensional real inner product space and a compactly supported `C¹` map `u`,
`∫ ‖u‖⁴ ≤ (∫ ‖u‖ ‖∂_{b 0} u‖) (∫ ‖u‖ ‖∂_{b 1} u‖)`. -/
theorem _root_.OrthonormalBasis.lintegral_eNorm_pow_four_le (b : OrthonormalBasis (Fin 2) ℝ E)
    {u : E → F} (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∫⁻ x, ‖u x‖ₑ ^ 4 ≤ (∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x (b 0)‖ₑ) *
      ∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x (b 1)‖ₑ := by
  -- Transport to the coordinate plane by `(s, t) ↦ s • b 0 + t • b 1`, which preserves volume.
  let e : (ℝ × ℝ) ≃L[ℝ] E := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.trans
      b.repr.symm.toContinuousLinearEquiv)
  have he : MeasurePreserving e volume volume := by
    convert (b.measurePreserving_repr_symm.comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).symm).comp
      (volume_preserving_finTwoArrow ℝ).symm
    funext p
    simp [e]
  have he0 : e (1, 0) = b 0 := by
    simp [e, ← b.sum_repr_symm]
  have he1 : e (0, 1) = b 1 := by
    simp [e, ← b.sum_repr_symm]
  have hcu : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have key := lintegral_eNorm_pow_four_le_prod (hc.comp_homeomorph e.toHomeomorph)
    (hu.comp e.contDiff)
  simp only [e.comp_right_fderiv_apply, he0, he1, Function.comp_apply,
    ContinuousLinearEquiv.coe_toHomeomorph] at key
  have hu' : Measurable fun x ↦ ‖u x‖ₑ := (continuous_eNorm.comp hu.continuous).measurable
  rwa [he.lintegral_comp (hu'.pow_const 4),
    he.lintegral_comp (f := fun x ↦ ‖u x‖ₑ * ‖fderiv ℝ u x (b 0)‖ₑ)
      (hu'.mul (continuous_eNorm.comp (hcu.clm_apply continuous_const)).measurable),
    he.lintegral_comp (f := fun x ↦ ‖u x‖ₑ * ‖fderiv ℝ u x (b 1)‖ₑ)
      (hu'.mul (continuous_eNorm.comp (hcu.clm_apply continuous_const)).measurable)] at key

/-- **Ladyzhenskaya's inequality.** On a two-dimensional real inner product space, a compactly
supported `C¹` map `u` with values in a real inner product space satisfies
`‖u‖₄² ≤ ‖u‖₂ ‖∇u‖₂`, where `∇u = fderiv ℝ u` carries the operator norm. -/
theorem eLpNorm_four_sq_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {u : E → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    eLpNorm u 4 volume ^ 2 ≤ eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
  let b : OrthonormalBasis (Fin 2) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  have hfac (i : Fin 2) :
      ∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x (b i)‖ₑ ≤ ∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ :=
    lintegral_mono fun x ↦ by
      gcongr
      simpa [b.norm_eq_one] using (fderiv ℝ u x).le_opENorm (b i)
  have h4 : eLpNorm u 4 volume ^ 4 = ∫⁻ x, ‖u x‖ₑ ^ 4 := by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 4) (by norm_num)
      hu.continuous.aestronglyMeasurable
  have hholder : ∫⁻ x, ‖u x‖ₑ * ‖fderiv ℝ u x‖ₑ ≤
      eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume :=
    lintegral_enorm_mul_enorm_le hu.continuous.aestronglyMeasurable
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, ← pow_mul, h4, sq]
  exact (b.lintegral_eNorm_pow_four_le hc hu).trans
    (mul_le_mul' ((hfac 0).trans hholder) ((hfac 1).trans hholder))

/-- **Ladyzhenskaya's inequality**, integral form: on a two-dimensional real inner product space,
a compactly supported `C¹` map `u` with values in a real inner product space satisfies
`∫ ‖u‖⁴ ≤ (∫ ‖u‖²) (∫ ‖∇u‖²)`. -/
theorem integral_norm_pow_four_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {u : E → F}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∫ x, ‖u x‖ ^ 4 ≤ (∫ x, ‖u x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have hu_m := hu.continuous.aestronglyMeasurable (μ := volume)
  have hDu := hu.continuous_fderiv one_ne_zero
  have h4 := lpNorm_natCast_pow_eq_integral_norm_pow hu_m four_ne_zero
  have h2 := lpNorm_natCast_pow_eq_integral_norm_pow hu_m two_ne_zero
  have h2' := lpNorm_natCast_pow_eq_integral_norm_pow (μ := volume) hDu.aestronglyMeasurable
    two_ne_zero
  simp only [Nat.cast_ofNat] at h4 h2 h2'
  -- Square the inequality for `eLpNorm`, using `‖u‖₄⁴ = (‖u‖₄²)²`.
  have key : eLpNorm u 4 volume ^ 4 ≤
      (eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume) ^ 2 :=
    (pow_mul _ 2 2).trans_le (pow_le_pow_left (eLpNorm_four_sq_le_of_finrank_eq_two hE hc hu) 2)
  have hfin : (eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top
      (hu.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top
      (hDu.memLp_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))).eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hfin key
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, toReal_eLpNorm] at hreal
  rwa [mul_pow, h4, h2, h2'] at hreal

/-- **Ladyzhenskaya's inequality for weak derivatives.** On a two-dimensional real inner product
space, a field `u ∈ L²` with values in a real Hilbert space and with a weak derivative `U ∈ L²`
satisfies `‖u‖₄² ≤ ‖u‖₂ ‖U‖₂`. -/
theorem HasWeakFDerivOn.eLpNorm_four_sq_le_of_finrank_eq_two (hE : finrank ℝ E = 2) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u 4 volume ^ 2 ≤ eLpNorm u 2 volume * eLpNorm U 2 volume := by
  have hsqrt {a b c : ℝ≥0∞} : a ≤ (1 : ℝ≥0) * b ^ (1 - 1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) ↔
      a ^ 2 ≤ b * c := by
    rw [ENNReal.coe_one, one_mul, sub_half, one_div, ENNReal.sq_le_mul_iff]
  exact hsqrt.1 <| hu.eLpNorm_le_mul_rpow_mul_rpow_of_forall_contDiff one_le_two
    ENNReal.ofNat_ne_top ⟨by norm_num, by norm_num⟩ (fun φ hφ hφc ↦ hsqrt.2 <|
      TauCeti.eLpNorm_four_sq_le_of_finrank_eq_two hE hφc
        (hφ.of_le (by exact_mod_cast le_top))) hu2 hU

/-- **Ladyzhenskaya's inequality on `W^{1,2}(E)`.** On a two-dimensional real inner product
space, every `u ∈ W^{1,2}(E)` satisfies `‖u‖₄² ≤ ‖u‖₂ ‖∇u‖₂`. -/
theorem W1p.eLpNorm_value_four_sq_le_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) :
    eLpNorm (W1p.value u) 4 volume ^ 2 ≤
      eLpNorm (W1p.value u) 2 volume * eLpNorm (W1p.gradient u) 2 volume := by
  have hg : MemLp (fun x ↦ innerSL ℝ (W1p.gradient u x)) 2 volume :=
    (innerSL ℝ).comp_memLp' (Lp.memLp_of_restrict_coe_opens_top _)
  have hnorm : eLpNorm (fun x ↦ innerSL ℝ (W1p.gradient u x)) 2 volume =
      eLpNorm (W1p.gradient u) 2 volume :=
    eLpNorm_congr_norm_ae hg.aestronglyMeasurable
      (Lp.memLp_of_restrict_coe_opens_top _).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ innerSL_apply_norm ℝ _)
  rw [← hnorm]
  exact (W1p.hasWeakFDerivOn u).eLpNorm_four_sq_le_of_finrank_eq_two hE
    (Lp.memLp_of_restrict_coe_opens_top _) hg

/-- On a two-dimensional real inner product space, `W^{1,2}(E)` embeds in `L⁴(E)`. -/
theorem W1p.memLp_value_four_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (u : W1p (volume : Measure E) ⊤ 2) : MemLp (W1p.value u) 4 volume := by
  have h := (W1p.eLpNorm_value_four_sq_le_of_finrank_eq_two hE u).trans_lt (ENNReal.mul_lt_top
    (W1p.memLp_value u).eLpNorm_lt_top (W1p.memLp_gradient u).eLpNorm_lt_top)
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero)

section OperatorField

variable [CompleteSpace F]

/-- Ladyzhenskaya's inequality for one column `V (e)` of a field of operators, `‖e‖ = 1`. -/
private theorem eLpNorm_apply_four_sq_le (hE : finrank ℝ E = 2) {V : E → E →L[ℝ] F}
    {W : E → E →L[ℝ] E →L[ℝ] F} (hV : HasWeakFDerivOn volume ⊤ V W) (hV2 : MemLp V 2)
    (hW2 : MemLp W 2) {e : E} (he : ‖e‖ = 1) :
    eLpNorm (fun x ↦ V x e) 4 volume ^ 2 ≤ eLpNorm V 2 volume * eLpNorm W 2 volume := by
  set L := ContinuousLinearMap.apply ℝ F e
  have hle (A : E →L[ℝ] F) : ‖A e‖ ≤ ‖A‖ := by
    simpa [he] using A.le_opNorm e
  have hL : ‖L‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by simpa [L] using hle A
  have hLW (x : E) : ‖L.comp (W x)‖ ≤ ‖W x‖ :=
    (L.opNorm_comp_le (W x)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  have h2 : MemLp (fun x ↦ L (V x)) 2 volume := L.comp_memLp' hV2
  have hW' : MemLp (fun x ↦ L.comp (W x)) 2 volume := hW2.const_clm_comp L
  have h := (hV.clm_comp L).eLpNorm_four_sq_le_of_finrank_eq_two hE h2 hW'
  refine h.trans (mul_le_mul' (eLpNorm_mono h2.aestronglyMeasurable fun x ↦ ?_)
    (eLpNorm_mono (f := fun x ↦ L.comp (W x)) (g := W) hW'.aestronglyMeasurable hLW))
  simpa [L] using hle (V x)

/-- **Ladyzhenskaya's inequality for fields of operators.** Let `E` have dimension two, and let
`V ∈ L²`, a field of operators `E →L[ℝ] F` into an inner product space, have a weak derivative
`W ∈ L²`. Then `‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂`, with pointwise operator norms. The proof applies the scalar
inequality to the two columns of `V` in an orthonormal basis. -/
theorem HasWeakFDerivOn.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two (hE : finrank ℝ E = 2)
    {V : E → E →L[ℝ] F} {W : E → E →L[ℝ] E →L[ℝ] F} (hV : HasWeakFDerivOn volume ⊤ V W)
    (hV2 : MemLp V 2) (hW2 : MemLp W 2) :
    eLpNorm V 4 volume ^ 2 ≤ 4 * (eLpNorm V 2 volume * eLpNorm W 2 volume) := by
  set b := (stdOrthonormalBasis ℝ E).reindex (finCongr hE)
  set P := eLpNorm V 2 volume * eLpNorm W 2 volume
  have hm (i : Fin 2) : AEStronglyMeasurable (fun x ↦ V x (b i)) volume :=
    (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp_aestronglyMeasurable
      hV2.aestronglyMeasurable
  -- Pointwise, `‖V x‖ ≤ ‖V x (b 0)‖ + ‖V x (b 1)‖`.
  have hpt (x : E) : ‖V x‖ ≤ ‖‖V x (b 0)‖ + ‖V x (b 1)‖‖ := by
    have h := (V x).opNorm_sq_le_sum_norm_apply_sq_orthonormalBasis b
    rw [Fin.sum_univ_two] at h
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (V x (b 0)), norm_nonneg (V x (b 1)), norm_nonneg (V x)]
  have h4 : eLpNorm V 4 volume ≤
      eLpNorm (fun x ↦ V x (b 0)) 4 volume + eLpNorm (fun x ↦ V x (b 1)) 4 volume := by
    calc eLpNorm V 4 volume ≤ eLpNorm (fun x ↦ ‖V x (b 0)‖ + ‖V x (b 1)‖) 4 volume :=
          eLpNorm_mono hV2.aestronglyMeasurable hpt
      _ ≤ eLpNorm (fun x ↦ ‖V x (b 0)‖) 4 volume + eLpNorm (fun x ↦ ‖V x (b 1)‖) 4 volume :=
          eLpNorm_add_le (by norm_num)
      _ = _ := by rw [eLpNorm_norm _ (hm 0), eLpNorm_norm _ (hm 1)]
  have hcol (i : Fin 2) := eLpNorm_apply_four_sq_le hE hV hV2 hW2 (b.orthonormal.1 i)
  have hsq := ENNReal.rpow_add_le_mul_rpow_add_rpow (eLpNorm (fun x ↦ V x (b 0)) 4 volume)
    (eLpNorm (fun x ↦ V x (b 1)) 4 volume) (p := 2) one_le_two
  simp only [ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one] at hsq
  calc eLpNorm V 4 volume ^ 2
      ≤ (eLpNorm (fun x ↦ V x (b 0)) 4 volume + eLpNorm (fun x ↦ V x (b 1)) 4 volume) ^ 2 :=
        pow_le_pow_left₀ zero_le h4 2
    _ ≤ 2 * (eLpNorm (fun x ↦ V x (b 0)) 4 volume ^ 2 +
          eLpNorm (fun x ↦ V x (b 1)) 4 volume ^ 2) := hsq
    _ ≤ 2 * (P + P) := by gcongr <;> exact hcol _
    _ = 4 * P := by ring

/-- In dimension two, a field `V ∈ L²` of operators `E →L[ℝ] F` into an inner product space with
a weak derivative `W ∈ L²` lies in `L⁴`, by Ladyzhenskaya's inequality
`‖V‖₄² ≤ 4 ‖V‖₂ ‖W‖₂`. -/
theorem HasWeakFDerivOn.memLp_four_of_finrank_eq_two (hE : finrank ℝ E = 2)
    {V : E → E →L[ℝ] F} {W : E → E →L[ℝ] E →L[ℝ] F} (hV : HasWeakFDerivOn volume ⊤ V W)
    (hV2 : MemLp V 2) (hW2 : MemLp W 2) : MemLp V 4 := by
  have h := (hV.eLpNorm_four_sq_le_four_mul_of_finrank_eq_two hE hV2 hW2).trans_lt
    (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top hV2.eLpNorm_lt_top hW2.eLpNorm_lt_top))
  exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((ENNReal.pow_lt_top_iff.1 h).resolve_right two_ne_zero)

end OperatorField

end TauCeti
