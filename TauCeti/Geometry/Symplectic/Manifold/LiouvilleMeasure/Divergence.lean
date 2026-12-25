/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete

/-!
# Hamiltonian vector fields are divergence-free for the Liouville measure

Let `σ` be a symplectic form on a Hausdorff Lindelöf boundaryless manifold `M` modelled on a space
of dimension `2 * n`, with Liouville measure `μ = |σⁿ / n!|`
(`TauCeti.SmoothTwoForm.liouvilleMeasure`). Liouville's theorem says that the time-`t` maps of a
complete Hamiltonian flow preserve `μ`
(`TauCeti.SmoothTwoForm.IsSymplectic.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure`).
This file proves its infinitesimal form: for every smooth `f` and every compactly supported `C¹`
function `g` with values in a normed space,

`∫ dg(X_f) dμ = 0`

(`TauCeti.SmoothTwoForm.IsSymplectic.integral_mvfderiv_hamiltonianVectorField_eq_zero`), where
`X_f` is the Hamiltonian vector field of `f`, normalized by `ι_{X_f} σ = df`. Equivalently, the
Poisson bracket of any smooth function with a compactly supported one has integral zero
(`TauCeti.SmoothTwoForm.IsSymplectic.integral_poissonBracket_eq_zero`). So `X_f` has divergence
zero for `μ`, and the derivative `g ↦ dg(X_f)` is skew-symmetric on compactly supported functions,
`∫ dg(X_f) h dμ = -∫ g dh(X_f) dμ`; this is the integration by parts behind the formal symmetry of
prequantum operators.

No completeness of `X_f` is assumed. Multiplying `f` by a smooth cutoff equal to `1` near the
support of `g` changes neither `dg(X_f)` nor its integral, and gives a compactly supported
Hamiltonian, whose flow `φ_t` is complete. Liouville's theorem then makes `t ↦ ∫ g ∘ φ_t dμ`
constant. For `|t| ≤ 1` the functions `g ∘ φ_t` vanish outside the compact set swept out by the
support of `g`, and `t ↦ g (φ_t x)` has derivative `dg(X_f)` at `x` for `t = 0`, so
differentiation under the integral sign (`TauCeti.hasDerivAt_integral_of_compact_support`) shows
that this constant function has derivative `∫ dg(X_f) dμ` at `t = 0`, which therefore vanishes.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.integral_mvfderiv_hamiltonianVectorField_eq_zero`:
  `∫ dg(X_f) dμ = 0` for compactly supported `C¹` functions `g`.
* `TauCeti.SmoothTwoForm.IsSymplectic.integral_poissonBracket_eq_zero`: `∫ {f, g} dμ = 0` for
  compactly supported `C¹` functions `g`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.integrable_mvfderiv_hamiltonianVectorField`: the
  integrand `dg(X_f)` is integrable.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 16 (Liouville's theorem).
* N. M. J. Woodhouse, *Geometric Quantization*, 2nd ed., Oxford, 1992, Section 8.3 (the
  prequantum operators are symmetric because Hamiltonian vector fields preserve the Liouville
  measure).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : M → F}
  [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] {n : ℕ} [Fact (Module.finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}
  {f : M → ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of a compactly supported `C¹` function along the Hamiltonian vector field of a
`C¹` function is integrable for the Liouville measure. -/
theorem _root_.TauCeti.SmoothTwoForm.IsNondegenerate.integrable_mvfderiv_hamiltonianVectorField
    (hσ : σ.IsNondegenerate) (hf : ContMDiff I 𝓘(ℝ) 1 f) (hg : ContMDiff I 𝓘(ℝ, F) 1 g)
    (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ mvfderiv I g x (σ.hamiltonianVectorField f x)) (σ.liouvilleMeasure n) :=
  (hg.mvfderiv (hσ.contMDiff_hamiltonianVectorField (n := 0) (by simp) (by simpa using hf))
    (by simp)).continuous.integrable_of_hasCompactSupport
    (hgc.mono' ((subset_tsupport _).trans (tsupport_mvfderiv_apply_subset g _)))

/-- **The infinitesimal Liouville theorem for complete Hamiltonian flows.** If the Hamiltonian
vector field of a smooth function `f` is complete, then `∫ dg(X_f) dμ = 0` for every compactly
supported `C¹` function `g`. The flow `φ_t` preserves `μ`, so `t ↦ ∫ g ∘ φ_t dμ` is constant;
differentiating under the integral sign at `t = 0` gives `∫ dg(X_f) dμ`, since for `|t| ≤ 1` the
functions `g ∘ φ_t` vanish outside the compact set swept out by the support of `g`. -/
private theorem integral_mvfderiv_hamiltonianVectorField_eq_zero_of_isCompleteVectorField
    (hσ : σ.IsSymplectic) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsCompleteVectorField (σ.hamiltonianVectorField f)) (hg : ContMDiff I 𝓘(ℝ, F) 1 g)
    (hgc : HasCompactSupport g) :
    ∫ x, mvfderiv I g x (σ.hamiltonianVectorField f x) ∂σ.liouvilleMeasure n = 0 := by
  set μ := σ.liouvilleMeasure n
  set X := σ.hamiltonianVectorField f
  have hv : ContMDiff I I.tangent (⊤ : ℕ∞) (T% X) :=
    hσ.isNondegenerate.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf)
  set φ := globalFlow X (hv.of_le (by simp)) hc
  have hdg : Continuous fun x ↦ mvfderiv I g x (X x) :=
    (hg.mvfderiv (hv.of_le bot_le) (by simp)).continuous
  -- The flow preserves `μ`, so `t ↦ ∫ g ∘ φ_t dμ` is constant.
  have hconst : (fun t ↦ ∫ x, g (φ t x) ∂μ) = fun _ ↦ ∫ x, g x ∂μ := by
    funext t
    have h := hσ.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure (n := n) hf hc t
    rw [coe_globalFlowDiffeomorph] at h
    exact h.integral_comp (φ.toHomeomorph t).measurableEmbedding g
  -- Differentiate under the integral sign at `t = 0`: for `|t| ≤ 1`, `g ∘ φ_t` vanishes outside
  -- the compact set swept out by the support of `g`.
  have hderiv := hasDerivAt_integral_of_compact_support (μ := μ) (t₀ := 0) (U := Icc (-1) 1)
    (K := (fun p : ℝ × M ↦ φ p.1 p.2) '' (Icc (-1) 1 ×ˢ tsupport g)) (D := fun t x ↦ g (φ t x))
    (D₁ := fun t x ↦ mvfderiv I g (φ t x) (X (φ t x)))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    ((isCompact_Icc.prod hgc).image (φ.continuous continuous_fst continuous_snd))
    (fun t _ ↦ hg.continuous.comp (φ.continuous_toFun t))
    (hdg.comp (φ.continuous continuous_fst continuous_snd)).continuousOn
    (fun t _ x ↦ Manifold.hasDerivAt_comp_curve (hg.mdifferentiableAt one_ne_zero)
      (isMIntegralCurve_globalFlow (hv.of_le (by simp)) hc x t))
    (fun t ht x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(-t, φ t x),
      ⟨⟨neg_le_neg ht.2, by linarith [ht.1]⟩, h⟩, by
        dsimp only
        rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]⟩)
  -- The derivative of the constant function is zero, and `φ_0` is the identity.
  rw [hconst] at hderiv
  have h := hderiv.unique (hasDerivAt_const 0 _)
  rwa [φ.map_zero] at h

/-- **Hamiltonian vector fields are divergence-free for the Liouville measure.** For a symplectic
form `σ` on a manifold without boundary, a smooth function `f` and a compactly supported `C¹`
function `g` with values in a normed space, the derivative of `g` along the Hamiltonian vector
field `X_f` has integral zero for the Liouville measure: `∫ dg(X_f) dμ = 0`. No completeness of
`X_f` is needed. -/
theorem integral_mvfderiv_hamiltonianVectorField_eq_zero (hσ : σ.IsSymplectic)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F) 1 g) (hgc : HasCompactSupport g) :
    ∫ x, mvfderiv I g x (σ.hamiltonianVectorField f x) ∂σ.liouvilleMeasure n = 0 := by
  -- Cut `f` off by a smooth function `χ` equal to `1` near the support of `g`: the Hamiltonian
  -- `χ f` is compactly supported, so its Hamiltonian vector field is complete.
  obtain ⟨χ, hχ, hχ1, hχc, -, -⟩ :=
    hgc.isCompact.exists_contMDiff_one_nhds_tsupport_subset I isOpen_univ (subset_univ _)
  have hχf : ContMDiff I 𝓘(ℝ) ∞ (χ * f) := hχ.mul hf
  have hc := hσ.isNondegenerate.isCompleteVectorField_hamiltonianVectorField_of_hasCompactSupport
    (hχf.of_le (by simp)) hχc.mul_right
  rw [← integral_mvfderiv_hamiltonianVectorField_eq_zero_of_isCompleteVectorField (n := n) hσ hχf hc
    hg hgc]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport g
  · -- Near the support of `g` the Hamiltonians `f` and `χ f` agree.
    have hfx : χ * f =ᶠ[𝓝 x] f :=
      (hχ1.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy ↦ by simp [hy]
    simp only [hfx.hamiltonianVectorField_eq]
  · simp [(notMem_tsupport_iff_eventuallyEq.1 hx).mvfderiv_eq]

/-- **Poisson brackets with compactly supported functions have integral zero.** For a symplectic
form `σ` on a manifold without boundary, a smooth function `f` and a compactly supported `C¹`
function `g`, the Poisson bracket `{f, g} = df(X_g)` has integral zero for the Liouville
measure. -/
theorem integral_poissonBracket_eq_zero (hσ : σ.IsSymplectic) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 1 g) (hgc : HasCompactSupport g) :
    ∫ x, σ.poissonBracket f g x ∂σ.liouvilleMeasure n = 0 := by
  have h := hσ.integral_mvfderiv_hamiltonianVectorField_eq_zero (n := n) hf hg hgc
  simp_rw [← poissonBracket_eq_mvfderiv] at h
  simp_rw [← neg_poissonBracket σ f g, integral_neg, h, neg_zero]

end TauCeti.SmoothTwoForm.IsSymplectic
