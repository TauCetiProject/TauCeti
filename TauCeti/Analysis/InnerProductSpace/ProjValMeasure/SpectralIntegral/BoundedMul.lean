/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral.Mul

/-!
# Bounded factors in unbounded spectral products

Putting a bounded integral on the right gives the entire domain of the product
symbol. Putting it on the left retains the domain of the unbounded factor;
the resulting partial map is the restriction of the product integral.
The general spectral product theorem is reused on its natural domain.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full natural domain of an unbounded integral after a bounded integral. -/
theorem integral_mem_spectralIntegral_domain_iff (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) (x : H) :
    P.integral b x ∈ (P.spectralIntegral f hf).domain ↔
      x ∈ (P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable)).domain := by
  have hx : x ∈ (P.spectralIntegral b b.measurable).domain := by
    rw [P.spectralIntegral_coe_boundedBorelFunction b]
    trivial
  have hv : P.spectralIntegral b b.measurable ⟨x, hx⟩ = P.integral b x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      b.measurable (Filter.Eventually.of_forall fun _ => rfl)
  simpa only [hv] using
    P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hf b.measurable ⟨x, hx⟩

/-- The right bounded product acts on the entire domain of its product symbol. -/
theorem spectralIntegral_integral_apply_of_mem_mul_domain (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) (x : H)
    (hx : x ∈ (P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable)).domain) :
    P.spectralIntegral f hf
        ⟨P.integral b x, (P.integral_mem_spectralIntegral_domain_iff hf b x).mpr hx⟩ =
      P.spectralIntegral (f * (b : X → ℂ)) (hf.mul b.measurable) ⟨x, hx⟩ := by
  have hb : x ∈ (P.spectralIntegral b b.measurable).domain := by
    rw [P.spectralIntegral_coe_boundedBorelFunction b]
    trivial
  have hv : P.spectralIntegral b b.measurable ⟨x, hb⟩ = P.integral b x :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      b.measurable (Filter.Eventually.of_forall fun _ => rfl)
  have hmem : P.spectralIntegral b b.measurable ⟨x, hb⟩ ∈
      (P.spectralIntegral f hf).domain := by
    rw [hv]
    exact (P.integral_mem_spectralIntegral_domain_iff hf b x).mpr hx
  simpa only [hv] using
    P.spectralIntegral_apply_spectralIntegral_apply hf b.measurable ⟨x, hb⟩ hmem

/-- A bounded integral after an unbounded integral is the product integral restricted
to the original unbounded domain, with equality of entire partial maps. -/
theorem integral_compPMap_spectralIntegral (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (b : BoundedBorelFunction X) :
    (P.integral b).toLinearMap.compPMap (P.spectralIntegral f hf) =
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domRestrict
        (P.spectralIntegral f hf).domain := by
  have hmem (x : (P.spectralIntegral f hf).domain) :
      P.spectralIntegral f hf x ∈ (P.spectralIntegral b b.measurable).domain := by
    rw [P.spectralIntegral_coe_boundedBorelFunction b]
    trivial
  have hle : (P.spectralIntegral f hf).domain ≤
      (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domain := by
    intro x hx
    exact (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff
      b.measurable hf ⟨x, hx⟩).mp (hmem ⟨x, hx⟩)
  apply LinearPMap.ext (show (P.spectralIntegral f hf).domain =
      (P.spectralIntegral f hf).domain ⊓
        (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domain from
      (inf_eq_left.mpr hle).symm)
  intro x hx hy
  change x ∈ (P.spectralIntegral f hf).domain at hx
  change x ∈ (P.spectralIntegral f hf).domain ⊓
    (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domain at hy
  change P.integral b (P.spectralIntegral f hf ⟨x, hx⟩) = _
  have hv : P.spectralIntegral b b.measurable
      ⟨P.spectralIntegral f hf ⟨x, hx⟩, hmem ⟨x, hx⟩⟩ =
        P.integral b (P.spectralIntegral f hf ⟨x, hx⟩) :=
    P.spectralIntegral_apply_of_ae_eq_boundedBorelFunction
      b.measurable (Filter.Eventually.of_forall fun _ => rfl)
  have hp : P.integral b (P.spectralIntegral f hf ⟨x, hx⟩) =
      P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf) ⟨x, hy.2⟩ := by
    simpa only [hv] using
      P.spectralIntegral_apply_spectralIntegral_apply b.measurable hf ⟨x, hx⟩ (hmem ⟨x, hx⟩)
  have hr : (P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf)).domRestrict
      (P.spectralIntegral f hf).domain ⟨x, hy⟩ =
        P.spectralIntegral ((b : X → ℂ) * f) (b.measurable.mul hf) ⟨x, hy.2⟩ :=
    LinearPMap.domRestrict_apply rfl
  exact hp.trans hr.symm

end TauCeti.ProjValMeasure
