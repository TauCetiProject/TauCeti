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
import Mathlib.Tactic.Linarith

/-!
# Products of unbounded spectral integrals

The composition of two spectral integrals has domain equal to the domain of the
right factor intersected with the domain of their product symbol. Its action there equals
the spectral integral of the product symbol.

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

private theorem spectralIntegral_mul_self_domain_le (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral (f * f) (hf.mul hf)).domain ≤ (P.spectralIntegral f hf).domain := by
  intro x hx
  apply (P.mem_spectralIntegral_domain_iff_integrable_norm_sq hf x).2
  have hi := (P.mem_spectralIntegral_domain_iff_integrable_norm_sq (hf.mul hf) x).1 hx
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    (hf.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.mul_apply, norm_mul]
  nlinarith [sq_nonneg (‖f t‖ ^ 2 - 1 / 2)]

/-- The natural square of a real spectral multiplier is its squared-symbol multiplier
on the full fourth-moment domain. Finite diagonal measure mass makes the additional
second-moment condition automatic. -/
theorem adjointComp_spectralIntegral_ofReal (P : ProjValMeasure X H)
    {f : X → ℝ} (hf : Measurable f) :
    (P.spectralIntegral (fun t ↦ (f t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)).adjointComp =
    P.spectralIntegral ((fun t ↦ (f t : ℂ)) * (fun t ↦ (f t : ℂ)))
      ((Complex.continuous_ofReal.measurable.comp hf).mul
        (Complex.continuous_ofReal.measurable.comp hf)) := by
  let g : X → ℂ := fun t ↦ (f t : ℂ)
  have hg : Measurable g := Complex.continuous_ofReal.measurable.comp hf
  let S := P.spectralIntegral g hg
  have hs : S.adjoint = S := LinearPMap.isSelfAdjoint_def.1
    (P.isSelfAdjoint_spectralIntegral_ofReal hf)
  have hd := spectralIntegral_mul_self_domain_le P hg
  refine LinearPMap.ext (Submodule.ext fun x ↦ ?_) fun x hx hy ↦ ?_
  · rw [LinearPMap.mem_adjointComp_domain, hs]
    constructor
    · rintro ⟨hx, hy⟩
      exact (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hg hg ⟨x, hx⟩).1 hy
    · intro hx
      exact ⟨hd hx,
        (P.spectralIntegral_apply_mem_spectralIntegral_domain_iff hg hg ⟨x, hd hx⟩).2 hx⟩
  · have hm : S ⟨x, S.adjointComp_domain_le hx⟩ ∈ S.domain := by
      exact hs.le.1 (LinearPMap.mem_adjointComp_domain.1 hx).choose_spec
    change S.adjointComp ⟨x, hx⟩ = P.spectralIntegral (g * g) (hg.mul hg) ⟨x, hy⟩
    rw [LinearPMap.adjointComp_apply]
    exact (LinearPMap.apply_comp_inclusion hs.le
      ⟨S ⟨x, S.adjointComp_domain_le hx⟩,
        (LinearPMap.mem_adjointComp_domain.1 hx).choose_spec⟩).trans
      (P.spectralIntegral_apply_spectralIntegral_apply hg hg
        ⟨x, S.adjointComp_domain_le hx⟩ hm)

end TauCeti.ProjValMeasure
