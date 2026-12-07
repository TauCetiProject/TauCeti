/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Reciprocals of unbounded spectral integrals

Each spectral integral maps its full domain into the reciprocal integral's
domain, and conversely. If the zero set has zero spectral projection, the
reciprocal integral inverts the original. The two composites are identities
on their respective right-factor domains, and the range of the original
integral is exactly the reciprocal integral's domain.

The reciprocal is the usual complex inverse, including its value zero at zero.
The hypothesis concerns the spectral projection of the zero set; pointwise
nonvanishing is not required.
-/

public noncomputable section

open MeasureTheory

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem spectralIntegral_inv_mul_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    P.spectralIntegral (f⁻¹ * f) (hf.inv.mul hf) =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).toPMap ⊤ := by
  let hZ : MeasurableSet {t | f t = 0} := hf (measurableSet_singleton 0)
  have hproduct : f⁻¹ * f =ᶠ[P.ae] ({t | f t = 0}ᶜ.indicator 1) := by
    filter_upwards [] with t
    by_cases ht : f t = 0 <;> simp [Pi.mul_apply, Pi.inv_apply, ht]
  calc
    _ = P.spectralIntegral ({t | f t = 0}ᶜ.indicator 1)
        (measurable_const.indicator hZ.compl) :=
      P.spectralIntegral_congr_ae (hf.inv.mul hf)
        (measurable_const.indicator hZ.compl) hproduct
    _ = (P.proj {t | f t = 0}ᶜ hZ.compl).toPMap ⊤ :=
      P.spectralIntegral_indicator_one hZ.compl

private theorem spectralIntegral_mul_inv_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    P.spectralIntegral (f * f⁻¹) (hf.mul hf.inv) =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).toPMap ⊤ := by
  simpa only [mul_comm] using spectralIntegral_inv_mul_eq_proj P hf

/-- The original spectral integral maps its full domain into the reciprocal domain. -/
theorem spectralIntegral_apply_mem_spectralIntegral_inv_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf x ∈ (P.spectralIntegral f⁻¹ hf.inv).domain := by
  apply (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    (f := f⁻¹) (g := f) hf.inv hf x).2
  rw [spectralIntegral_inv_mul_eq_proj P hf]
  trivial

/-- The reciprocal spectral integral maps its full domain into the original domain. -/
theorem spectralIntegral_inv_apply_mem_spectralIntegral_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (x : (P.spectralIntegral f⁻¹ hf.inv).domain) :
    P.spectralIntegral f⁻¹ hf.inv x ∈ (P.spectralIntegral f hf).domain := by
  apply (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    (f := f) (g := f⁻¹) hf hf.inv x).2
  rw [spectralIntegral_mul_inv_eq_proj P hf]
  trivial

/-- The reciprocal integral is a left inverse on the original integral's full domain. -/
theorem spectralIntegral_inv_apply_spectralIntegral_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0)
    (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f⁻¹ hf.inv
      ⟨P.spectralIntegral f hf x,
        P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x⟩ = x := by
  calc
    _ = P.spectralIntegral (f⁻¹ * f) (hf.inv.mul hf)
        ⟨x, (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
          (f := f⁻¹) (g := f) hf.inv hf x).1
          (P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x)⟩ :=
      P.spectralIntegral_apply_spectralIntegral_apply (f := f⁻¹) (g := f) hf.inv hf x _
    _ = P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl (x : H) :=
      LinearPMap.congr_fun (spectralIntegral_inv_mul_eq_proj P hf)
      _ (by trivial)
    _ = (x : H) := by rw [P.proj_compl, hzero, sub_zero]; rfl

/-- The original integral is a left inverse on the reciprocal integral's full domain. -/
theorem spectralIntegral_apply_spectralIntegral_inv_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0)
    (x : (P.spectralIntegral f⁻¹ hf.inv).domain) :
    P.spectralIntegral f hf
      ⟨P.spectralIntegral f⁻¹ hf.inv x,
        P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf x⟩ = x := by
  calc
    _ = P.spectralIntegral (f * f⁻¹) (hf.mul hf.inv)
        ⟨x, (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
          (f := f) (g := f⁻¹) hf hf.inv x).1
          (P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf x)⟩ :=
      P.spectralIntegral_apply_spectralIntegral_apply (f := f) (g := f⁻¹) hf hf.inv x _
    _ = P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl (x : H) :=
      LinearPMap.congr_fun (spectralIntegral_mul_inv_eq_proj P hf)
      _ (by trivial)
    _ = (x : H) := by rw [P.proj_compl, hzero, sub_zero]; rfl

/-- Composing the reciprocal after the original integral gives the identity on the
original full domain. The image-admission theorem supplies the composition premise. -/
theorem spectralIntegral_inv_comp_spectralIntegral (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    (P.spectralIntegral f⁻¹ hf.inv).comp (P.spectralIntegral f hf)
      (P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf) =
      (ContinuousLinearMap.id ℂ H).toPMap (P.spectralIntegral f hf).domain := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  exact P.spectralIntegral_inv_apply_spectralIntegral_apply hf hzero ⟨x, hx⟩

/-- Composing the original after the reciprocal integral gives the identity on the
reciprocal full domain. The image-admission theorem supplies the composition premise. -/
theorem spectralIntegral_comp_spectralIntegral_inv (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    (P.spectralIntegral f hf).comp (P.spectralIntegral f⁻¹ hf.inv)
      (P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf) =
      (ContinuousLinearMap.id ℂ H).toPMap (P.spectralIntegral f⁻¹ hf.inv).domain := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  exact P.spectralIntegral_apply_spectralIntegral_inv_apply hf hzero ⟨x, hx⟩

/-- The range of a spectral integral is exactly the full domain of its reciprocal. -/
theorem range_spectralIntegral_eq_inv_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    (P.spectralIntegral f hf).toFun.range = (P.spectralIntegral f⁻¹ hf.inv).domain := by
  ext y
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x
  · intro hy
    refine ⟨⟨P.spectralIntegral f⁻¹ hf.inv ⟨y, hy⟩,
      P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf ⟨y, hy⟩⟩, ?_⟩
    exact P.spectralIntegral_apply_spectralIntegral_inv_apply hf hzero ⟨y, hy⟩

/-- A positive spectral lower bound makes the reciprocal an everywhere-defined bounded
operator with norm at most the reciprocal bound. The sublevel set need only be PVM-null. -/
theorem exists_bounded_spectralIntegral_inv (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hbelow : P.proj {t | ‖f t‖ < c} (measurableSet_lt hf.norm measurable_const) = 0) :
    ∃ T : H →L[ℂ] H, P.spectralIntegral f⁻¹ hf.inv = T.toPMap ⊤ ∧ ‖T‖ ≤ c⁻¹ := by
  let B : Set X := {t | ‖f t‖ < c}
  let hB : MeasurableSet B := measurableSet_lt hf.norm measurable_const
  have hcInv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hbound : ∀ t, ‖Bᶜ.indicator f⁻¹ t‖ ≤ c⁻¹ := by
    intro t
    by_cases ht : t ∈ Bᶜ
    · rw [Set.indicator_of_mem ht]
      have hcf : c ≤ ‖f t‖ := le_of_not_gt ht
      change ‖(f t)⁻¹‖ ≤ c⁻¹
      simpa only [norm_inv, one_div] using one_div_le_one_div_of_le hc hcf
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact hcInv
  let b : BoundedBorelFunction X := BoundedBorelFunction.ofFunction
    (Bᶜ.indicator f⁻¹) (hf.inv.indicator hB.compl) ⟨c⁻¹, hcInv, hbound⟩
  have hconull : Bᶜ ∈ P.ae := (P.proj_eq_zero_iff_compl_mem_ae B hB).1 hbelow
  have heq : f⁻¹ =ᶠ[P.ae] (b : X → ℂ) := by
    filter_upwards [hconull] with t ht
    simp [b, Set.indicator_of_mem ht]
  have hmem : ∀ x : H, x ∈ (P.spectralIntegral f⁻¹ hf.inv).domain := fun x =>
    P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction
      (f := f⁻¹) (g := b) (x := x) hf.inv
      (P.ae_diag_of_ae x heq)
  have hdomain : (P.spectralIntegral f⁻¹ hf.inv).domain = ⊤ := by
    apply top_unique
    intro x _
    exact hmem x
  refine ⟨P.integral b, ?_, ?_⟩
  · refine LinearPMap.ext hdomain ?_
    intro x _ _
    exact P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      (f := f⁻¹) (g := b) (x := x) hf.inv
      (P.ae_diag_of_ae x heq)
  · apply P.norm_integral_le hcInv
    intro t
    simpa only [b, BoundedBorelFunction.ofFunction_apply] using hbound t

/-- Under a positive spectral lower bound, every ambient vector is in the reciprocal domain. -/
theorem spectralIntegral_inv_domain_eq_top (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (hbelow : P.proj {t | ‖f t‖ < c} (measurableSet_lt hf.norm measurable_const) = 0) :
    (P.spectralIntegral f⁻¹ hf.inv).domain = ⊤ := by
  obtain ⟨T, hT, _⟩ := P.exists_bounded_spectralIntegral_inv hf hc hbelow
  rw [hT]
  rfl

end TauCeti.ProjValMeasure
