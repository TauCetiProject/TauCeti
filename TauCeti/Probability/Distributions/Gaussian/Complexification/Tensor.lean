/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Operator

/-!
# Elementary tensors under Gaussian complexification

A real operator on a Bochner subspace that acts on elementary tensors by a scalar operator
retains this property after Gaussian complexification. The scalar domain may be a real
subspace: in particular, it may be the whole space or the mean-zero subspace. Only inclusion
of its real elementary tensors in the vector-valued domain is required.

The coordinate identities below expand a complex elementary tensor into four real tensors.
They also show that complexifying the scalar and vector-valued domains respects tensor
inclusion, before any bounded operator is chosen.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.1 (complexification and elementary tensors).
-/

public noncomputable section

open MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X S R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace S] [MeasurableSpace R] {μ : Measure S} {ν : Measure R}

namespace TauCeti.GaussianComplexification

/-- The real coordinate of a complex elementary tensor is the difference of two real tensors. -/
@[simp] theorem reCLM_compLp_toSpanSingleton (z : GaussianComplexification p X) (φ : Lp ℂ p μ) :
    reCLM.compLp ((toSpanSingleton ℂ z).compLp φ) =
      (toSpanSingleton ℝ (reCLM z)).compLp (Complex.reCLM.compLp φ) -
        (toSpanSingleton ℝ (imCLM z)).compLp (Complex.imCLM.compLp φ) := by
  apply Lp.ext
  filter_upwards [reCLM.coeFn_compLp ((toSpanSingleton ℂ z).compLp φ),
    (toSpanSingleton ℂ z).coeFn_compLp φ,
    Lp.coeFn_sub ((toSpanSingleton ℝ (reCLM z)).compLp (Complex.reCLM.compLp φ))
      ((toSpanSingleton ℝ (imCLM z)).compLp (Complex.imCLM.compLp φ)),
    (toSpanSingleton ℝ (reCLM z)).coeFn_compLp (Complex.reCLM.compLp φ),
    (toSpanSingleton ℝ (imCLM z)).coeFn_compLp (Complex.imCLM.compLp φ),
    Complex.reCLM.coeFn_compLp φ, Complex.imCLM.coeFn_compLp φ]
    with s h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, reCLM_complex_smul]

/-- The imaginary coordinate of a complex elementary tensor is the sum of two real tensors. -/
@[simp] theorem imCLM_compLp_toSpanSingleton (z : GaussianComplexification p X) (φ : Lp ℂ p μ) :
    imCLM.compLp ((toSpanSingleton ℂ z).compLp φ) =
      (toSpanSingleton ℝ (reCLM z)).compLp (Complex.imCLM.compLp φ) +
        (toSpanSingleton ℝ (imCLM z)).compLp (Complex.reCLM.compLp φ) := by
  apply Lp.ext
  filter_upwards [imCLM.coeFn_compLp ((toSpanSingleton ℂ z).compLp φ),
    (toSpanSingleton ℂ z).coeFn_compLp φ,
    Lp.coeFn_add ((toSpanSingleton ℝ (reCLM z)).compLp (Complex.imCLM.compLp φ))
      ((toSpanSingleton ℝ (imCLM z)).compLp (Complex.reCLM.compLp φ)),
    (toSpanSingleton ℝ (reCLM z)).coeFn_compLp (Complex.imCLM.compLp φ),
    (toSpanSingleton ℝ (imCLM z)).coeFn_compLp (Complex.reCLM.compLp φ),
    Complex.reCLM.coeFn_compLp φ, Complex.imCLM.coeFn_compLp φ]
    with s h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.add_apply, toSpanSingleton_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, imCLM_complex_smul]

end TauCeti.GaussianComplexification

namespace Submodule

/-- Inclusion of real elementary tensors passes to Gaussian complexifications of the domains.
This applies equally to whole-space domains and to mean-zero domains. -/
theorem toSpanSingleton_compLp_mem_gaussianLp (M : Submodule ℝ (Lp X p μ))
    (N : Submodule ℝ (Lp ℝ p μ))
    (hMN : ∀ (a : N) (x : X), (toSpanSingleton ℝ x).compLp a.val ∈ M)
    (φ : Lp ℂ p μ) (hr : Complex.reCLM.compLp φ ∈ N)
    (hi : Complex.imCLM.compLp φ ∈ N) (z : GaussianComplexification p X) :
    (toSpanSingleton ℂ z).compLp φ ∈ M.gaussianLp := by
  rw [mem_gaussianLp, Lp.gaussianComplexificationEquiv_re,
    Lp.gaussianComplexificationEquiv_im,
    GaussianComplexification.reCLM_compLp_toSpanSingleton,
    GaussianComplexification.imCLM_compLp_toSpanSingleton]
  exact ⟨M.sub_mem (hMN ⟨_, hr⟩ _) (hMN ⟨_, hi⟩ _),
    M.add_mem (hMN ⟨_, hi⟩ _) (hMN ⟨_, hr⟩ _)⟩

end Submodule

namespace ContinuousLinearMap

/-- A real elementary-tensor identity passes to Gaussian complexification, also for subspace
domains. The real and imaginary parts of `ψ` specify the coordinatewise extension of `A` at `φ`.
Taking `N` and `M` to be whole spaces or mean-zero subspaces gives the corresponding complex
tensor identity without imposing any further closedness or completeness assumptions. -/
theorem gaussianComplexify_toSpanSingleton_compLp [SFinite μ] [SFinite ν]
    {M : Submodule ℝ (Lp X p μ)} {N : Submodule ℝ (Lp ℝ p μ)}
    (T : M →L[ℝ] Lp X p ν) (A : N → Lp ℝ p ν)
    (hMN : ∀ (a : N) (x : X), (toSpanSingleton ℝ x).compLp a.val ∈ M)
    (hT : ∀ (a : N) (x : X),
      T ⟨(toSpanSingleton ℝ x).compLp a.val, hMN a x⟩ =
        (toSpanSingleton ℝ x).compLp (A a))
    (φ : Lp ℂ p μ) (ψ : Lp ℂ p ν)
    (hr : Complex.reCLM.compLp φ ∈ N) (hi : Complex.imCLM.compLp φ ∈ N)
    (hψr : Complex.reCLM.compLp ψ = A ⟨_, hr⟩)
    (hψi : Complex.imCLM.compLp ψ = A ⟨_, hi⟩) (z : GaussianComplexification p X) :
    T.gaussianComplexify
      ⟨(toSpanSingleton ℂ z).compLp φ,
        M.toSpanSingleton_compLp_mem_gaussianLp N hMN φ hr hi z⟩ =
      (toSpanSingleton ℂ z).compLp ψ := by
  apply Lp.gaussianComplexificationEquiv.injective
  apply Complexification.ext
  · simp only [Lp.gaussianComplexificationEquiv_re, reCLM_compLp_gaussianComplexify,
      GaussianComplexification.reCLM_compLp_toSpanSingleton, hψr, hψi]
    have heq : (M.gaussianLpEquiv
        ⟨(toSpanSingleton ℂ z).compLp φ,
          M.toSpanSingleton_compLp_mem_gaussianLp N hMN φ hr hi z⟩).re =
        ⟨(toSpanSingleton ℝ (GaussianComplexification.reCLM z)).compLp _, hMN ⟨_, hr⟩ _⟩ -
          ⟨(toSpanSingleton ℝ (GaussianComplexification.imCLM z)).compLp _, hMN ⟨_, hi⟩ _⟩ := by
      apply Subtype.ext
      simp [GaussianComplexification.reCLM_compLp_toSpanSingleton]
    rw [heq, map_sub, hT, hT]
  · simp only [Lp.gaussianComplexificationEquiv_im, imCLM_compLp_gaussianComplexify,
      GaussianComplexification.imCLM_compLp_toSpanSingleton, hψr, hψi]
    have heq : (M.gaussianLpEquiv
        ⟨(toSpanSingleton ℂ z).compLp φ,
          M.toSpanSingleton_compLp_mem_gaussianLp N hMN φ hr hi z⟩).im =
        ⟨(toSpanSingleton ℝ (GaussianComplexification.reCLM z)).compLp _, hMN ⟨_, hi⟩ _⟩ +
          ⟨(toSpanSingleton ℝ (GaussianComplexification.imCLM z)).compLp _, hMN ⟨_, hr⟩ _⟩ := by
      apply Subtype.ext
      simp [GaussianComplexification.imCLM_compLp_toSpanSingleton]
    rw [heq, map_add, hT, hT]

end ContinuousLinearMap
