/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Products of unbounded spectral integrals

The composition of two spectral integrals has domain equal to the domain of the
right factor intersected with the domain of their product symbol. Its action there equals
the spectral integral of the product symbol.

For a bounded right factor this is the entire product-symbol domain. A bounded
left factor retains the original unbounded domain. These specializations reuse
`spectralIntegral_apply_mem_spectralIntegral_domain_iff` and
`spectralIntegral_apply_spectralIntegral_apply`; bounded admission/action come
from the original almost-everywhere bounded comparison in `SpectralIntegral.lean`.
Mathlib supplies the original restriction-domain and composition-action receivers.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill (1991), Theorem 13.24.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Theorem 4.16.
-/

public noncomputable section

open MeasureTheory TauCeti

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For `x ∈ Dom(g(P))`, `g(P) x ∈ Dom(f(P))` if and only if `x ∈ Dom((f * g)(P))`.
Thus the domain of the composition is `Dom(g(P)) ∩ Dom((f * g)(P))`. -/
theorem spectralIntegral_apply_mem_spectralIntegral_domain_iff (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (x : (P.spectralIntegral g hg).domain) :
    P.spectralIntegral g hg x ∈ (P.spectralIntegral f hf).domain ↔
      (x : H) ∈ (P.spectralIntegral (f * g) (hf.mul hg)).domain := by
  rw [P.mem_spectralIntegral_domain_iff hf, P.diag_spectralIntegral hg x,
    P.mem_spectralIntegral_domain_iff (hf.mul hg)]
  rw [lintegral_withDensity_eq_lintegral_mul (P.diag (x : H))
    (f := fun t => ‖g t‖ₑ ^ 2) (g := fun t => ‖f t‖ₑ ^ 2)
    (hg.eNorm.pow_const 2) (hf.eNorm.pow_const 2)]
  simp only [Pi.mul_apply, eNorm_mul, mul_pow, mul_comm]

/-- For `x ∈ Dom(g(P))` with `g(P) x ∈ Dom(f(P))`, the composition acts as
`f(P) (g(P) x) = (f * g)(P) x`. Both symbols may be unbounded. -/
theorem spectralIntegral_apply_spectralIntegral_apply (P : ProjValMeasure X H)
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (x : (P.spectralIntegral g hg).domain)
    (hx : P.spectralIntegral g hg x ∈ (P.spectralIntegral f hf).domain) :
    P.spectralIntegral f hf ⟨P.spectralIntegral g hg x, hx⟩ =
      P.spectralIntegral (f * g) (hf.mul hg)
        ⟨x, (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hf hg x).mp hx⟩ := by
  apply ext_inner_left ℂ
  intro y
  rw [P.inner_spectralIntegral_apply hf,
    P.polarizedComplexMeasure_spectralIntegral_right hg y x,
    VectorMeasure.integral_withDensity_mul
      (P.integrable_polarizedComplexMeasure_of_mem_spectralIntegral_domain hg x.property y)]
  simpa only [Pi.mul_apply] using
    (P.inner_spectralIntegral_apply (hf.mul hg)
      ⟨x, (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hf hg x).mp hx⟩ y).symm

private theorem bounded_domain (P : ProjValMeasure X H) (b : BoundedBorelFunction X)
    (x : H) : x ∈ (P.spectralIntegral b b.measurable).domain :=
  P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction
    b.measurable (Filter.Eventually.of_forall fun _ => rfl)

private theorem bounded_apply (P : ProjValMeasure X H) (b : BoundedBorelFunction X)
    (x : H) (hx : x ∈ (P.spectralIntegral b b.measurable).domain) :
    P.spectralIntegral b b.measurable ⟨x, hx⟩ = P.integral b x :=
  P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
    b.measurable (Filter.Eventually.of_forall fun _ => rfl)

/-- The full natural domain of an unbounded integral after a bounded integral. -/
@[simp↓] theorem integral_apply_mem_spectralIntegral_domain_iff (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) (x : H) :
    P.integral b x ∈ (P.spectralIntegral f hf).domain ↔
      x ∈ (P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable)).domain := by
  have hx := bounded_domain P b x
  have hv := bounded_apply P b x hx
  simpa only [hv] using
    P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hf b.measurable ⟨x, hx⟩

/-- The right bounded product acts on the entire domain of its product symbol. -/
theorem spectralIntegral_apply_integral_apply (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) (x : H)
    (hx : x ∈ (P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable)).domain) :
    P.spectralIntegral f hf
        ⟨P.integral b x, (P.integral_apply_mem_spectralIntegral_domain_iff hf b x).mpr hx⟩ =
      P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable) ⟨x, hx⟩ := by
  have hb := bounded_domain P b x
  have hv := bounded_apply P b x hb
  have hmem : P.spectralIntegral b b.measurable ⟨x, hb⟩ ∈
      (P.spectralIntegral f hf).domain := by
    rw [hv]
    exact (P.integral_apply_mem_spectralIntegral_domain_iff hf b x).mpr hx
  simpa only [hv] using
    P.spectralIntegral_apply_spectralIntegral_apply hf b.measurable ⟨x, hb⟩ hmem

/-- A bounded integral after an unbounded integral is the product integral restricted
 to the original unbounded domain, with equality of entire partial maps. -/
theorem integral_compPMap_spectralIntegral (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) :
    (P.integral b).toLinearMap.compPMap (P.spectralIntegral f hf) =
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domRestrict
        (P.spectralIntegral f hf).domain := by
  have hmem (x : (P.spectralIntegral f hf).domain) := bounded_domain P b
    (P.spectralIntegral f hf x)
  have hle : (P.spectralIntegral f hf).domain ≤
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domain := by
    intro x hx
    exact (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
      b.measurable hf ⟨x, hx⟩).mp (hmem ⟨x, hx⟩)
  -- By definition, composition with an everywhere-defined linear map keeps the right domain.
  have hcompDomain :
      ((P.integral b).toLinearMap.compPMap (P.spectralIntegral f hf)).domain =
        (P.spectralIntegral f hf).domain := rfl
  apply LinearPMap.ext (by
    rw [hcompDomain, LinearPMap.domRestrict_domain]
    exact (inf_eq_left.mpr hle).symm)
  intro x hx hy
  have hx' : x ∈ (P.spectralIntegral f hf).domain := by rwa [hcompDomain] at hx
  have hy' : x ∈ (P.spectralIntegral f hf).domain ⊓
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domain := by
    rwa [LinearPMap.domRestrict_domain] at hy
  have hcomp :
      (P.integral b).toLinearMap.compPMap (P.spectralIntegral f hf) ⟨x, hx⟩ =
        P.integral b (P.spectralIntegral f hf ⟨x, hx'⟩) :=
    LinearMap.compPMap_apply (P.integral b).toLinearMap (P.spectralIntegral f hf) ⟨x, hx⟩
  have hrestrict :
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domRestrict
          (P.spectralIntegral f hf).domain ⟨x, hy⟩ =
        P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf) ⟨x, hy'.2⟩ :=
    LinearPMap.domRestrict_apply rfl
  have hv := bounded_apply P b (P.spectralIntegral f hf ⟨x, hx'⟩) (hmem ⟨x, hx'⟩)
  have hproduct : P.integral b (P.spectralIntegral f hf ⟨x, hx'⟩) =
      P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf) ⟨x, hy'.2⟩ := by
    simpa only [hv] using
      P.spectralIntegral_apply_spectralIntegral_apply b.measurable hf
        ⟨x, hx'⟩ (hmem ⟨x, hx'⟩)
  exact hcomp.trans (hproduct.trans hrestrict.symm)

end TauCeti.ProjValMeasure
