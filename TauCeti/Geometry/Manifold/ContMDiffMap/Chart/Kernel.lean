/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complex
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.CountableSeminorms
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.ContMDiffMap.FundamentalLemma
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.OpenMapping.FSpace
import TauCeti.Topology.Algebra.Support

/-!
# The topology of smooth integral kernels

Let `N` and `M` be manifolds and `μ` a measure on `M`. A smooth kernel `K` on `N × M` pairs with a
compactly supported smooth function `u` on `M` to the function `x ↦ ∫ K(x, y) u(y) dμ(y)` on `N`.
This file relates these pairings to the `C^∞` topology of the kernels, the weak Whitney topology of
`C^∞(N × M)`, for a measure `μ` that is finite on compact sets and positive on nonempty open sets.

## Main results

* `ContMDiffMap.integrable_kernel_mul`: the integrand `y ↦ K(x, y) u(y)` of a pairing is integrable
  as soon as `K` or `u` has compact support.
* `ContMDiffMap.eq_of_forall_integral_mul_eq`: a smooth kernel is determined by its pairings.
* `ContMDiffMap.continuous_integral_mul`: the pairing `K ↦ ∫ K(x, y) u(y) dμ(y)` is continuous.
* `ContMDiffMap.continuous_of_forall_continuous_integral_mul`: **automatic continuity.** A linear
  map from a Fréchet space to the smooth kernels is continuous for the `C^∞` topology as soon as
  all pairings of its values are continuous. No bound on the derivatives of the kernels has to be
  given: this is the closed graph theorem.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ContMDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ M] in
/-- **The pairings of a kernel are integrals of integrable functions.** For a smooth kernel `K` on
`N × M` and a continuous function `u` on `M`, one of which has compact support, the function
`y ↦ K(x, y) u(y)` is integrable for every `x`. -/
theorem integrable_kernel_mul [OpensMeasurableSpace M]
    {K : C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯} {u : M → ℂ} (hu : Continuous u)
    (h : HasCompactSupport K ∨ HasCompactSupport u) (x : N) :
    Integrable (fun y ↦ K (x, y) * u y) μ :=
  ((K.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).mul
    hu).integrable_of_hasCompactSupport
      (h.elim (fun hK ↦ (hK.comp_prodMk_right x).mul_right) (·.mul_left))

/-- **A smooth kernel is determined by its pairings.** Two smooth kernels `K₁` and `K₂` on `N × M`
with `∫ K₁(x, y) u(y) dμ(y) = ∫ K₂(x, y) u(y) dμ(y)` for every compactly supported smooth function
`u` on `M` and every `x` are equal. -/
theorem eq_of_forall_integral_mul_eq [T2Space M] [SigmaCompactSpace M] [BorelSpace M]
    [μ.IsOpenPosMeasure] {K₁ K₂ : C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯}
    (h : ∀ u : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      ∀ x, ∫ y, K₁ (x, y) * u y ∂μ = ∫ y, K₂ (x, y) * u y ∂μ) : K₁ = K₂ := by
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H' M
  ext ⟨x, y⟩
  have hc (K : C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯) : Continuous fun y ↦ K (x, y) :=
    K.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  refine congrFun (TauCeti.eq_of_forall_integral_contMDiffMap_mul_eq (I := J) (μ := μ) (hc K₁)
    (hc K₂) fun u hu ↦ ?_) y
  simpa only [mul_comm (u _)] using h u hu x

variable [IsManifold I ∞ N] [FiniteDimensional ℝ E]

/-- **The pairings of a kernel depend continuously on it.** For a continuous function `u` on `M`
with compact support, `K ↦ ∫ K(x, y) u(y) dμ(y)` is continuous for the weak Whitney topology on the
smooth kernels. -/
theorem continuous_integral_mul [OpensMeasurableSpace M] {u : M → ℂ} (hu : Continuous u)
    (huc : HasCompactSupport u) (x : N) :
    Continuous fun K : C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯ ↦ ∫ y, K (x, y) * u y ∂μ := by
  refine TauCeti.continuous_integral_of_compact_support μ huc.isCompact ?_ fun K y h ↦
    subset_tsupport _ (right_ne_zero_of_mul h)
  exact (continuous_eval_manifoldWeakWhitney.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).mul (hu.comp continuous_snd)

/-- **Automatic continuity of kernels.** Let `L` be a linear map from a Fréchet space `A`, or more
generally a complete metrizable topological vector space, to the smooth kernels on `N × M`. If
`a ↦ ∫ (L a)(x, y) u(y) dμ(y)` is continuous for every compactly supported smooth function `u` on
`M` and every point `x` of `N`, then `L` is continuous for the weak Whitney topology: all
derivatives of the kernel `L a` depend continuously on `a`, uniformly on compact sets. -/
theorem continuous_of_forall_continuous_integral_mul [T2Space M] [SigmaCompactSpace M]
    [SigmaCompactSpace N] [BorelSpace M] [μ.IsOpenPosMeasure] {A : Type*} [AddCommGroup A]
    [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
    [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]
    (L : A →ₗ[ℂ] C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hL : ∀ u : C^∞⟮J, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport u →
      ∀ x, Continuous fun a ↦ ∫ y, L a (x, y) * u y ∂μ) : Continuous L := by
  -- The smooth kernels form a Fréchet space.
  let _ : UniformSpace C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯ :=
    IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯ := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace C^∞⟮I.prod J, N × M; 𝓘(ℝ, ℂ), ℂ⟯ := completeSpace_manifoldWeakWhitney
  have := metrizableSpace_manifoldWeakWhitney_of_sigmaCompact (I := I.prod J) (M := N × M)
    (F := ℂ) (n := ∞)
  -- The limit of the kernels has the pairings of the kernel of the limit.
  refine L.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits fun a a₀ K ha hK ↦ ?_
  refine eq_of_forall_integral_mul_eq (μ := μ) fun u hu x ↦ ?_
  exact tendsto_nhds_unique
    (((continuous_integral_mul u.contMDiff.continuous hu x).tendsto K).comp hK)
    (((hL u hu x).tendsto a₀).comp ha)

end ContMDiffMap
