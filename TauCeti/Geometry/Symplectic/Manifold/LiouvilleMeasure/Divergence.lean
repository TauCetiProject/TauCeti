/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.Regularity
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
constant. Its difference quotients at `t = 0` converge pointwise to `dg(X_f)`, and they are
dominated by a constant on the compact set swept out by the support of `g` for `|t| ≤ 1`, so
dominated convergence gives `∫ dg(X_f) dμ = 0`.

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

/-- The derivative of a `C¹` function along a continuous vector field is continuous and vanishes
outside the support of the function. -/
private theorem continuous_mvfderiv_apply_and_hasCompactSupport (hg : ContMDiff I 𝓘(ℝ, F) 1 g)
    (hgc : HasCompactSupport g) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 0 (T% X)) :
    Continuous (fun x ↦ mvfderiv I g x (X x)) ∧
      HasCompactSupport (fun x ↦ mvfderiv I g x (X x)) := by
  refine ⟨(hg.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hX.continuous,
    hgc.mono' fun x hx ↦ by_contra fun h ↦ hx ?_⟩
  simp [(notMem_tsupport_iff_eventuallyEq.1 h).mvfderiv_eq]

/-- Along a flow `φ` on which `t ↦ g (φ_t x)` has derivative `g' (φ_t x)` with `‖g'‖ ≤ C`, for
`|t| ≤ 1` the increment `g (φ_t x) - g x` is bounded by `C |t|`, and vanishes outside the set swept
out by the support of `g` for times in `[-1, 1]`. -/
private theorem norm_sub_le_indicator_mul_abs {φ : Flow ℝ M} {g' : M → F}
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ g (φ s x)) (g' (φ t x)) t) {C : ℝ}
    (hC : ∀ x, ‖g' x‖ ≤ C) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (x : M) :
    ‖g (φ t x) - g x‖ ≤
      ((fun p : ℝ × M ↦ φ p.1 p.2) '' (Icc (-1) 1 ×ˢ tsupport g)).indicator (fun _ ↦ C) x *
        |t| := by
  by_cases hx : x ∈ (fun p : ℝ × M ↦ φ p.1 p.2) '' (Icc (-1) 1 ×ˢ tsupport g)
  · -- The mean value inequality along the orbit of `x`.
    rw [indicator_of_mem hx]
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ g (φ s x)) (fun s _ ↦ (hderiv x s).hasDerivWithinAt) (fun s _ ↦ hC _)
      (mem_univ 0) (mem_univ t)
    simpa [Flow.map_zero_apply, Real.norm_eq_abs] using h
  · -- Off the swept set, both `x` and `φ_t x` lie outside the support of `g`.
    rw [indicator_of_notMem hx, zero_mul, norm_le_zero_iff, sub_eq_zero,
      image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(0, x), ⟨⟨by norm_num, by norm_num⟩, h⟩,
        Flow.map_zero_apply φ x⟩,
      image_eq_zero_of_notMem_tsupport fun h ↦ hx ⟨(-t, φ t x),
        ⟨⟨neg_le_neg ht.2, by linarith [ht.1]⟩, h⟩, by
          dsimp only
          rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]⟩]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] {n : ℕ} [Fact (Module.finrank ℝ E = 2 * n)] {σ : SmoothTwoForm I M}
  {f : M → ℝ}

omit [I.Boundaryless] [T2Space M] in
/-- The derivative of a compactly supported `C¹` function along the Hamiltonian vector field of a
smooth function is integrable for the Liouville measure. -/
theorem _root_.TauCeti.SmoothTwoForm.IsNondegenerate.integrable_mvfderiv_hamiltonianVectorField
    (hσ : σ.IsNondegenerate) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, F) 1 g)
    (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ mvfderiv I g x (σ.hamiltonianVectorField f x)) (σ.liouvilleMeasure n) := by
  have hv : ContMDiff I I.tangent (⊤ : ℕ∞) (T% (σ.hamiltonianVectorField f)) :=
    hσ.contMDiff_hamiltonianVectorField le_rfl (by simpa using hf)
  obtain ⟨hc, hs⟩ := continuous_mvfderiv_apply_and_hasCompactSupport hg hgc (hv.of_le bot_le)
  exact hc.integrable_of_hasCompactSupport hs

/-- **The infinitesimal Liouville theorem for complete Hamiltonian flows.** If the Hamiltonian
vector field of a smooth function `f` is complete, then `∫ dg(X_f) dμ = 0` for every compactly
supported `C¹` function `g`. The flow `φ_t` preserves `μ`, so the difference quotients
`(g ∘ φ_t - g) / t` have integral zero; they converge pointwise to `dg(X_f)` as `t → 0`, and are
dominated on the compact set swept out by the support of `g` for `|t| ≤ 1`. -/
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
  obtain ⟨hhc, hhs⟩ := continuous_mvfderiv_apply_and_hasCompactSupport hg hgc (hv.of_le bot_le)
  obtain ⟨C, hC⟩ := hhc.bounded_above_of_compact_support hhs
  -- `t ↦ g (φ_t x)` has derivative `dg(X)` at `φ_t x`.
  have hderiv (x : M) (t : ℝ) :
      HasDerivAt (fun s ↦ g (φ s x)) (mvfderiv I g (φ t x) (X (φ t x))) t :=
    Manifold.hasDerivAt_comp_curve (hg.mdifferentiableAt one_ne_zero)
      (isMIntegralCurve_globalFlow (hv.of_le (by simp)) hc x t)
  -- The flow preserves `μ`, so `g ∘ φ_t` is integrable with the same integral as `g`.
  have hmp (t : ℝ) : MeasurePreserving (φ t) μ μ := by
    have h := hσ.measurePreserving_globalFlowDiffeomorph_liouvilleMeasure (n := n) hf hc t
    rwa [coe_globalFlowDiffeomorph] at h
  have hemb (t : ℝ) : MeasurableEmbedding (φ t) := (φ.toHomeomorph t).measurableEmbedding
  have hgi : Integrable g μ := hg.continuous.integrable_of_hasCompactSupport hgc
  have hgφ (t : ℝ) : Integrable (fun x ↦ g (φ t x)) μ :=
    ((hmp t).integrable_comp_emb (hemb t)).2 hgi
  -- Hence the difference quotients have integral zero.
  have hzero (t : ℝ) : ∫ x, t⁻¹ • (g (φ t x) - g x) ∂μ = 0 := by
    rw [integral_smul, integral_sub (hgφ t) hgi, (hmp t).integral_comp (hemb t), sub_self,
      smul_zero]
  -- Domination by a constant on the compact set swept out by the support of `g`.
  set L := (fun p : ℝ × M ↦ φ p.1 p.2) '' (Icc (-1) 1 ×ˢ tsupport g)
  have hL : IsCompact L :=
    (isCompact_Icc.prod hgc).image (φ.continuous continuous_fst continuous_snd)
  have hLi : Integrable (L.indicator fun _ ↦ C) μ :=
    (integrableOn_const hL.measure_lt_top.ne).integrable_indicator hL.isClosed.measurableSet
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[≠] (0 : ℝ)) (μ := μ)
    (F := fun t x ↦ t⁻¹ • (g (φ t x) - g x)) (f := fun x ↦ mvfderiv I g x (X x)) _
    (Eventually.of_forall fun t ↦ (((hgφ t).sub hgi).smul t⁻¹).aestronglyMeasurable)
    ?_ hLi (ae_of_all _ fun x ↦ ?_)
  · exact tendsto_nhds_unique (by simpa only [hzero] using hlim) tendsto_const_nhds
  · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht ht0
    refine ae_of_all _ fun x ↦ ?_
    have h := norm_sub_le_indicator_mul_abs hderiv hC ht x
    rw [norm_smul, norm_inv, Real.norm_eq_abs]
    calc |t|⁻¹ * ‖g (φ t x) - g x‖ ≤ |t|⁻¹ * (L.indicator (fun _ ↦ C) x * |t|) := by gcongr
      _ = L.indicator (fun _ ↦ C) x := by field_simp [abs_ne_zero.2 ht0]
  · have h := (hderiv x 0).tendsto_slope_zero
    simp only [zero_add] at h
    rwa [φ.map_zero_apply] at h

/-- **Hamiltonian vector fields are divergence-free for the Liouville measure.** For a symplectic
form `σ`, a smooth function `f` and a compactly supported `C¹` function `g` with values in a normed
space, the derivative of `g` along the Hamiltonian vector field `X_f` has integral zero for the
Liouville measure: `∫ dg(X_f) dμ = 0`. No completeness of `X_f` is needed. -/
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
form `σ`, a smooth function `f` and a compactly supported `C¹` function `g`, the Poisson bracket
`{f, g} = df(X_g)` has integral zero for the Liouville measure. -/
theorem integral_poissonBracket_eq_zero (hσ : σ.IsSymplectic) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 1 g) (hgc : HasCompactSupport g) :
    ∫ x, σ.poissonBracket f g x ∂σ.liouvilleMeasure n = 0 := by
  have h := hσ.integral_mvfderiv_hamiltonianVectorField_eq_zero (n := n) hf hg hgc
  simp_rw [← poissonBracket_eq_mvfderiv] at h
  simp_rw [← neg_poissonBracket σ f g, integral_neg, h, neg_zero]

end TauCeti.SmoothTwoForm.IsSymplectic
