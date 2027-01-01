/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.IndicatorMultiplication
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.MeasureTheory.Function.Lp.MaximalMultiplication.Spectrum
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralIntegral
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Components

/-!
# The spectral measure of a real multiplication operator

Let `ν` be a measure on `α`, `E` a complex Hilbert space and `h : α → ℝ` a measurable function.
Multiplication by `h` on its maximal domain `{g : h g ∈ L²(ν; E)}` is a self-adjoint operator
`M_h` on `L²(ν; E)` (`MeasureTheory.Lp.isSelfAdjoint_maximalMultiplication`). At a nonreal `z` its
resolvent is multiplication by `(z - h)⁻¹` (`MeasureTheory.Lp.resolvent_maximalMultiplication_ae`),
so for every `g`

`⟪g, R(z) g⟫ = ∫ (z - h x)⁻¹ ‖g x‖² dν(x) = ∫ (z - s)⁻¹ d(h_* (‖g‖² ν))(s)`.

This is the resolvent formula characterising the spectral measure of `M_h`
(`IsSelfAdjoint.eq_spectralPVM_iff`) for the projection-valued measure `B ↦ M_{1_{h⁻¹(B)}}`, the
pushforward along `h` of the indicator-multiplication measure
`TauCeti.ProjValMeasure.indicatorMultiplication ν E`. Hence the spectral projections of `M_h` act by
multiplication by the indicators of the preimages under `h` of the selected spectral sets, and the
diagonal spectral measure of `g` is the image under `h` of `‖g‖² ν`. No σ-finiteness of `ν` is
needed.

## Main results

* `MeasureTheory.Lp.spectralPVM_maximalMultiplication`: the spectral measure of `M_h` is the
  pushforward along `h` of `TauCeti.ProjValMeasure.indicatorMultiplication ν E`.
* `MeasureTheory.Lp.spectralPVM_maximalMultiplication_proj`: `P_{M_h}(B) = M_{1_{h⁻¹(B)}}`.
* `MeasureTheory.Lp.spectralPVM_maximalMultiplication_diag`: the diagonal spectral measure of `g`
  is the image under `h` of the measure with density `‖g‖ₑ ^ 2` with respect to `ν`.
* `TauCeti.ProjValMeasure.spectralIntegral_indicatorMultiplication`: conversely, the integral of a
  measurable `f : α → ℂ` against `TauCeti.ProjValMeasure.indicatorMultiplication ν E` is `M_f`.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, (2.21), p. 59, and (3.7), p. 88.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The resolvent formula of a real multiplication operator: at `z` in the resolvent set,
`⟪g, R(z) g⟫` is the integral of `(z - s)⁻¹` against the image under `h` of `‖g‖² ν`. -/
private theorem inner_resolvent_maximalMultiplication_self {h : α → ℝ} (hh : Measurable h)
    {z : ℂ}
    (hz : z ∈ (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)).continuousResolventSet)
    (g : Lp E 2 ν) :
    ⟪g, (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)).resolvent z g⟫_ℂ =
      ∫ s : ℝ, (z - s)⁻¹ ∂(Measure.map h (ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2)) := by
  have hR := resolvent_maximalMultiplication_ae hz g
  have hmeas : Measurable fun s : ℝ ↦ (z - s)⁻¹ := by fun_prop
  have hdens : AEMeasurable (fun x ↦ ‖g x‖ₑ ^ 2) ν :=
    (Lp.aestronglyMeasurable g).eNorm.pow_const 2
  rw [integral_map hh.aemeasurable hmeas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hdens
      (.of_forall fun _ ↦ ENNReal.pow_lt_top eNorm_lt_top),
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hR] with x hx
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [mul_comm]

/-- **The spectral measure of a real multiplication operator.** For a measurable `h : α → ℝ`, the
spectral measure of multiplication by `h` on `L²(ν; E)` is `B ↦ M_{1_{h⁻¹(B)}}`, the pushforward
along `h` of the indicator-multiplication measure. -/
@[simp]
theorem spectralPVM_maximalMultiplication {h : α → ℝ} (hh : Measurable h)
    (hA : IsSelfAdjoint (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ))) :
    (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)).spectralPVM hA =
      (TauCeti.ProjValMeasure.indicatorMultiplication ν E).map h hh :=
  ((hA.eq_spectralPVM_iff _).2 fun _ hz g ↦ by
    rw [TauCeti.ProjValMeasure.map_diag, TauCeti.ProjValMeasure.indicatorMultiplication_diag]
    exact inner_resolvent_maximalMultiplication_self hh
      (hA.mem_continuousResolventSet_of_im_ne_zero hz.ne') g).symm

/-- The spectral projections of multiplication by a measurable `h : α → ℝ` on `L²(ν; E)` are the
multiplications by the indicators of the preimages under `h`: `P(B) = M_{1_{h⁻¹(B)}}`. -/
theorem spectralPVM_maximalMultiplication_proj {h : α → ℝ} (hh : Measurable h)
    (hA : IsSelfAdjoint (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)))
    (B : Set ℝ) (hB : MeasurableSet B) :
    ((maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)).spectralPVM hA).proj B hB =
      indicatorMultiplication ℂ 2 (hh hB) := by
  rw [spectralPVM_maximalMultiplication hh hA, TauCeti.ProjValMeasure.map_proj,
    TauCeti.ProjValMeasure.indicatorMultiplication_proj]

/-- The diagonal spectral measure at `g` of multiplication by a measurable `h : α → ℝ` on
`L²(ν; E)` is the image under `h` of the measure with density `‖g‖ₑ ^ 2` with respect to `ν`. -/
theorem spectralPVM_maximalMultiplication_diag {h : α → ℝ} (hh : Measurable h)
    (hA : IsSelfAdjoint (maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ))) (g : Lp E 2 ν) :
    ((maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)).spectralPVM hA).diag g =
      Measure.map h (ν.withDensity fun x ↦ ‖g x‖ₑ ^ 2) := by
  rw [spectralPVM_maximalMultiplication hh hA, TauCeti.ProjValMeasure.map_diag,
    TauCeti.ProjValMeasure.indicatorMultiplication_diag]

end MeasureTheory.Lp

namespace TauCeti.ProjValMeasure

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The case of a real symbol of `spectralIntegral_indicatorMultiplication`, where both sides are
self-adjoint. -/
private theorem spectralIntegral_ofReal_indicatorMultiplication {h : α → ℝ} (hh : Measurable h) :
    (indicatorMultiplication ν E).spectralIntegral (fun x ↦ (h x : ℂ))
        (Complex.continuous_ofReal.measurable.comp hh) =
      Lp.maximalMultiplication 2 ν fun x ↦ (h x : ℂ) := by
  have hA : IsSelfAdjoint (Lp.maximalMultiplication (E := E) 2 ν fun x ↦ (h x : ℂ)) :=
    Lp.isSelfAdjoint_maximalMultiplication
      (Complex.continuous_ofReal.measurable.comp hh).aestronglyMeasurable
      (.of_forall fun x ↦ Complex.conj_ofReal (h x))
  have hP := hA.spectralIntegral_ofReal_spectralPVM
  rw [Lp.spectralPVM_maximalMultiplication hh hA, spectralIntegral_map] at hP
  exact hP

/-- The spectral integral of a measurable `f : α → ℂ` against the indicator-multiplication measure
on `L²(ν; E)` is the maximal operator of multiplication by `f`, with equality of domains. -/
@[simp]
theorem spectralIntegral_indicatorMultiplication {f : α → ℂ} (hf : Measurable f) :
    (indicatorMultiplication ν E).spectralIntegral f hf = Lp.maximalMultiplication 2 ν f := by
  refine LinearPMap.eq_of_le_of_domain_eq ?_ ?_
  · -- Split `f` into real and imaginary parts; the sum of the two multiplications is below `M_f`.
    rw [spectralIntegral_eq_re_add_I_smul_im,
      spectralIntegral_ofReal_indicatorMultiplication (h := fun x ↦ (f x).re)
        (Complex.measurable_re.comp hf),
      spectralIntegral_ofReal_indicatorMultiplication (h := fun x ↦ (f x).im)
        (Complex.measurable_im.comp hf),
      ← Lp.maximalMultiplication_smul Complex.I_ne_zero]
    refine (Lp.le_maximalMultiplication_add _ _).trans_eq (congrArg _ (funext fun x ↦ ?_))
    simp [mul_comm Complex.I, Complex.re_add_im]
  · -- The domains depend only on `‖f‖`, which is a real symbol.
    rw [← spectralIntegral_norm_domain _ hf,
      spectralIntegral_ofReal_indicatorMultiplication hf.norm]
    ext u
    rw [Lp.mem_domain_maximalMultiplication, Lp.mem_domain_maximalMultiplication]
    have hu := Lp.aestronglyMeasurable u
    exact memLp_congr_norm
      ((Complex.measurable_ofReal.comp hf.norm).aestronglyMeasurable.smul hu)
      (hf.aestronglyMeasurable.smul hu) (.of_forall fun x ↦ by simp [norm_smul])

end TauCeti.ProjValMeasure
