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

If a positive lower-bound sublevel set has zero spectral projection, the
reciprocal is everywhere defined and bounded by the reciprocal bound.

Without the zero-projection assumption, the two composites are the nonzero-set
projection restricted to their full right-factor domains.
The reciprocal is the usual complex inverse, including its value zero at zero.
The hypothesis concerns the spectral projection of the zero set; pointwise
nonvanishing is not required.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Section 4.3,
  the spectral-calculus corollaries of Theorem 4.16.
* W. Rudin, *Functional Analysis*, second edition, Chapter 13.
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
  exact (P.spectralIntegral_congr_ae (hf.mul hf.inv) (hf.inv.mul hf)
    (Filter.Eventually.of_forall fun t => mul_comm (f t) ((f t)⁻¹))).trans
    (spectralIntegral_inv_mul_eq_proj P hf)

/-- The original spectral integral maps its full domain into the reciprocal domain. -/
theorem spectralIntegral_apply_mem_spectralIntegral_inv_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf x ∈ (P.spectralIntegral f⁻¹ hf.inv).domain := by
  apply (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    (f := f⁻¹) (g := f) hf.inv hf x).2
  rw [spectralIntegral_inv_mul_eq_proj P hf]
  simp only [LinearMap.toPMap_domain, Submodule.mem_top]

/-- The reciprocal spectral integral maps its full domain into the original domain. -/
theorem spectralIntegral_inv_apply_mem_spectralIntegral_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (x : (P.spectralIntegral f⁻¹ hf.inv).domain) :
    P.spectralIntegral f⁻¹ hf.inv x ∈ (P.spectralIntegral f hf).domain := by
  apply (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    (f := f) (g := f⁻¹) hf hf.inv x).2
  rw [spectralIntegral_mul_inv_eq_proj P hf]
  simp only [LinearMap.toPMap_domain, Submodule.mem_top]

private theorem spectralIntegral_product_apply_eq_proj (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {B : Set X} (hB : MeasurableSet B)
    (hp : P.spectralIntegral (f * g) (hf.mul hg) = (P.proj B hB).toPMap ⊤)
    (x : (P.spectralIntegral g hg).domain)
    (hx : P.spectralIntegral g hg x ∈ (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf ⟨P.spectralIntegral g hg x, hx⟩ = P.proj B hB x := by
  exact (P.spectralIntegral_apply_spectralIntegral_apply hf hg x hx).trans
    (LinearPMap.congr_fun hp _ (by
      simp only [LinearMap.toPMap_domain, Submodule.mem_top]))

/-- Without a zero-set assumption, reciprocal after original acts by the nonzero projection. -/
theorem spectralIntegral_inv_apply_spectralIntegral_apply_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f⁻¹ hf.inv
      ⟨P.spectralIntegral f hf x,
        P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x⟩ =
      P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl x :=
  spectralIntegral_product_apply_eq_proj P hf.inv hf _
    (spectralIntegral_inv_mul_eq_proj P hf) x
    (P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x)

/-- Without a zero-set assumption, original after reciprocal acts by the nonzero projection. -/
theorem spectralIntegral_apply_spectralIntegral_inv_apply_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (x : (P.spectralIntegral f⁻¹ hf.inv).domain) :
    P.spectralIntegral f hf
      ⟨P.spectralIntegral f⁻¹ hf.inv x,
        P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf x⟩ =
      P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl x := by
  exact spectralIntegral_product_apply_eq_proj P hf hf.inv _
    (spectralIntegral_mul_inv_eq_proj P hf) x
    (P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf x)

/-- The reciprocal composite is the nonzero projection on the original full domain. -/
theorem spectralIntegral_inv_comp_spectralIntegral_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f⁻¹ hf.inv).comp (P.spectralIntegral f hf)
      (P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf) =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).toPMap
        (P.spectralIntegral f hf).domain := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  exact P.spectralIntegral_inv_apply_spectralIntegral_apply_eq_proj hf ⟨x, hx⟩

/-- The reverse composite is the nonzero projection on the reciprocal full domain. -/
theorem spectralIntegral_comp_spectralIntegral_inv_eq_proj (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f hf).comp (P.spectralIntegral f⁻¹ hf.inv)
      (P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf) =
      (P.proj {t | f t = 0}ᶜ (hf (measurableSet_singleton 0)).compl).toPMap
        (P.spectralIntegral f⁻¹ hf.inv).domain := by
  refine LinearPMap.ext rfl ?_
  intro x hx _
  exact P.spectralIntegral_apply_spectralIntegral_inv_apply_eq_proj hf ⟨x, hx⟩

/-- If the zero-set projection vanishes, reciprocal after original is a left inverse. -/
theorem spectralIntegral_inv_apply_spectralIntegral_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0)
    (x : (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f⁻¹ hf.inv
      ⟨P.spectralIntegral f hf x,
        P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x⟩ = x := by
  rw [P.spectralIntegral_inv_apply_spectralIntegral_apply_eq_proj hf,
    P.proj_compl_eq_id_of_proj_eq_zero (B := {t | f t = 0})
      (hf (measurableSet_singleton 0)) hzero,
    ContinuousLinearMap.id_apply]

/-- If the zero-set projection vanishes, the reciprocal is a right inverse on its domain. -/
theorem spectralIntegral_apply_spectralIntegral_inv_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0)
    (x : (P.spectralIntegral f⁻¹ hf.inv).domain) :
    P.spectralIntegral f hf
      ⟨P.spectralIntegral f⁻¹ hf.inv x,
        P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf x⟩ = x := by
  rw [P.spectralIntegral_apply_spectralIntegral_inv_apply_eq_proj hf,
    P.proj_compl_eq_id_of_proj_eq_zero (B := {t | f t = 0})
      (hf (measurableSet_singleton 0)) hzero,
    ContinuousLinearMap.id_apply]

/-- If the zero-set projection vanishes, the reciprocal composite is the restricted identity. -/
theorem spectralIntegral_inv_comp_spectralIntegral (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    (P.spectralIntegral f⁻¹ hf.inv).comp (P.spectralIntegral f hf)
      (P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf) =
      (ContinuousLinearMap.id ℂ H).toPMap (P.spectralIntegral f hf).domain := by
  rw [P.spectralIntegral_inv_comp_spectralIntegral_eq_proj hf,
    P.proj_compl_eq_id_of_proj_eq_zero (B := {t | f t = 0})
      (hf (measurableSet_singleton 0)) hzero]

/-- If the zero-set projection vanishes, the reverse composite is the restricted identity. -/
theorem spectralIntegral_comp_spectralIntegral_inv (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    (P.spectralIntegral f hf).comp (P.spectralIntegral f⁻¹ hf.inv)
      (P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf) =
      (ContinuousLinearMap.id ℂ H).toPMap (P.spectralIntegral f⁻¹ hf.inv).domain := by
  rw [P.spectralIntegral_comp_spectralIntegral_inv_eq_proj hf,
    P.proj_compl_eq_id_of_proj_eq_zero (B := {t | f t = 0})
      (hf (measurableSet_singleton 0)) hzero]

/-- If the zero-set projection vanishes, the range is the reciprocal full domain. -/
theorem range_spectralIntegral_eq_spectralIntegral_inv_domain (P : ProjValMeasure X H)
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
      rw [Pi.inv_apply, norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hc hcf
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact hcInv
  let b : BoundedBorelFunction X := BoundedBorelFunction.ofFunction
    (Bᶜ.indicator f⁻¹) (hf.inv.indicator hB.compl) ⟨c⁻¹, hcInv, hbound⟩
  have hconull : Bᶜ ∈ P.ae := (P.proj_eq_zero_iff_compl_mem_ae B hB).1 hbelow
  have heq : f⁻¹ =ᶠ[P.ae] (b : X → ℂ) := by
    filter_upwards [hconull] with t ht
    simp [b, Set.indicator_of_mem ht]
  refine ⟨P.integral b, ?_, ?_⟩
  · exact (P.spectralIntegral_congr_ae hf.inv b.measurable heq).trans
      (P.spectralIntegral_coe_boundedBorelFunction b)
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
  exact LinearMap.toPMap_domain _ ⊤

/-- If the zero-set projection vanishes, the reciprocal integral is the entire
Mathlib partial inverse, including equality of its full natural domain. -/
theorem spectralIntegral_inv_eq_inverse (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f)
    (hzero : P.proj {t | f t = 0} (hf (measurableSet_singleton 0)) = 0) :
    P.spectralIntegral f⁻¹ hf.inv = (P.spectralIntegral f hf).inverse := by
  have hinj : Function.Injective (P.spectralIntegral f hf) := by
    intro x y hxy
    apply Subtype.ext
    calc
      (x : H) = P.spectralIntegral f⁻¹ hf.inv
          ⟨P.spectralIntegral f hf x,
            P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf x⟩ :=
        (P.spectralIntegral_inv_apply_spectralIntegral_apply hf hzero x).symm
      _ = P.spectralIntegral f⁻¹ hf.inv
          ⟨P.spectralIntegral f hf y,
            P.spectralIntegral_apply_mem_spectralIntegral_inv_domain hf y⟩ :=
        congrArg (P.spectralIntegral f⁻¹ hf.inv) (Subtype.ext hxy)
      _ = (y : H) := P.spectralIntegral_inv_apply_spectralIntegral_apply hf hzero y
  have hker : (P.spectralIntegral f hf).ker = ⊥ := LinearPMap.ker_eq_bot.2 hinj
  have hdomain : (P.spectralIntegral f⁻¹ hf.inv).domain =
      (P.spectralIntegral f hf).inverse.domain := by
    rw [LinearPMap.inverse_domain, P.range_spectralIntegral_eq_spectralIntegral_inv_domain hf hzero]
  refine LinearPMap.ext hdomain ?_
  intro y hy hyInv
  have hx := P.spectralIntegral_inv_apply_mem_spectralIntegral_domain hf ⟨y, hy⟩
  exact (LinearPMap.inverse_apply_eq hker
    (x := ⟨P.spectralIntegral f⁻¹ hf.inv ⟨y, hy⟩, hx⟩)
    (y := ⟨y, hyInv⟩)
    (P.spectralIntegral_apply_spectralIntegral_inv_apply hf hzero ⟨y, hy⟩)).symm


end TauCeti.ProjValMeasure
