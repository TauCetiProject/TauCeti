/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.LinearAlgebra.LinearPMap.Basic


/-!
# Products of unbounded spectral integrals

The adjoint product of a complex spectral integral is the integral of `star f * f`
on the full fourth-moment domain of `‖f‖`, equivalently the second-moment domain of
`‖star f * f‖`, against the vector's diagonal measure. Bounded-product identities give graph points.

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
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, GTM 265,
  Springer (2012), §§4.3.2–4.3.3, pp. 75–83 (unbounded spectral integrals and
  their properties).
-/

public noncomputable section

open MeasureTheory TauCeti Filter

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

/-- The fourth-moment domain of `‖f‖`, equivalently the second-moment domain of
`‖star f * f‖` against the diagonal measure, is contained in the second-moment domain of `f`. -/
theorem spectralIntegral_star_mul_self_domain_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral (star f * f) ((continuous_star.measurable.comp hf).mul hf)).domain ≤
      (P.spectralIntegral f hf).domain := by
  apply P.spectralIntegral_domain_le_of_ae_norm_sq_le
    ((continuous_star.measurable.comp hf).mul hf) hf (a := 1) (b := 1)
  filter_upwards [] with t
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f t‖ ^ 2 - 1 / 2)]

/-- The adjoint product of a complex spectral integral equals the spectral integral
of `star f * f` on its full natural domain. -/
@[simp]
theorem adjointComp_spectralIntegral (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f hf).adjointComp =
      P.spectralIntegral (star f * f) ((continuous_star.measurable.comp hf).mul hf) := by
  let S := P.spectralIntegral f hf
  let R := P.spectralIntegral (star f) (continuous_star.measurable.comp hf)
  have hs : S.adjoint = R := P.adjoint_spectralIntegral hf
  have hd := P.spectralIntegral_star_mul_self_domain_le hf
  refine LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx hy ↦ ?_
  · rw [LinearPMap.mem_adjointComp_domain, hs]
    constructor
    · rintro ⟨hx, hy⟩
      exact (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
        (continuous_star.measurable.comp hf) hf ⟨x, hx⟩).1 hy
    · intro hx
      exact ⟨hd hx,
        (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
          (continuous_star.measurable.comp hf) hf ⟨x, hd hx⟩).2 hx⟩
  · obtain ⟨hx₁, hx₂⟩ := LinearPMap.mem_adjointComp_domain.1 hx
    have hm : S ⟨x, hx₁⟩ ∈ R.domain := by
      rw [← hs]
      exact hx₂
    rw [LinearPMap.adjointComp_apply]
    exact (LinearPMap.congr_fun hs hx₂ hm).trans
      (P.spectralIntegral_apply_spectralIntegral_apply
        (continuous_star.measurable.comp hf) hf ⟨x, hx₁⟩ hm)

/-- The full adjoint product of a real spectral multiplier is the multiplier of its square. -/
theorem adjointComp_spectralIntegral_ofReal (P : ProjValMeasure X H)
    {f : X → ℝ} (hf : Measurable f) :
    (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).adjointComp =
      P.spectralIntegral (fun t ↦ ((f t ^ 2 : ℝ) : ℂ))
        (Complex.continuous_ofReal.measurable.comp (hf.pow_const 2)) := by
  rw [P.adjointComp_spectralIntegral]
  apply P.spectralIntegral_congr_ae _ _
  filter_upwards [] with t
  simp only [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    pow_two, Complex.ofReal_mul]

/-- Bounded symbols `r` and `g` with `f * r = g` almost everywhere for `P.diag x` give
graph points of the full spectral integral: `(r(P) x, g(P) x) ∈ graph(f(P))`. -/
theorem mk_integral_mem_graph_spectralIntegral_of_ae_mul_eq (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (r g : BoundedBorelFunction X)
    (x : H) (hfg : f * ⇑r =ᵐ[P.diag x] ⇑g) :
    (P.integral r x, P.integral g x) ∈ (P.spectralIntegral f hf).graph := by
  have hr : x ∈ (P.spectralIntegral r r.measurable).domain :=
    P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction (g := r) r.measurable
      (Eventually.of_forall fun _ ↦ rfl)
  have hx : x ∈ (P.spectralIntegral (f * ⇑r) (hf.mul r.measurable)).domain :=
    P.mem_spectralIntegral_domain_of_ae_eq_boundedBorelFunction
      (hf.mul r.measurable) hfg
  have hm := (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
    hf r.measurable ⟨x, hr⟩).2 hx
  have hv := (P.spectralIntegral_apply_spectralIntegral_apply
    hf r.measurable ⟨x, hr⟩ hm).trans
      (P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
        (hf.mul r.measurable) hfg)
  have hR : P.spectralIntegral r r.measurable ⟨x, hr⟩ = P.integral r x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction (g := r) r.measurable
      (Eventually.of_forall fun _ ↦ rfl)
  have hm' : P.integral r x ∈ (P.spectralIntegral f hf).domain := hR ▸ hm
  apply (LinearPMap.exists_apply_eq_iff_mem_graph _).1
  refine ⟨hm', ?_⟩
  simpa only [hR] using hv

end TauCeti.ProjValMeasure
