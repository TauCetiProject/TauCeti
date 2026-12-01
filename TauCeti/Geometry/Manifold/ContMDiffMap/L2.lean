/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Smooth functions are dense in `L²` of a compact manifold

Let `M` be a compact Hausdorff manifold modelled on a finite-dimensional real space and `μ` a
finite Borel measure on `M`. A smooth function on `M` with values in `𝕜 = ℝ` or `ℂ` is continuous,
hence square-integrable, so it has a class in `L²(M, μ)`; for `𝕜 = ℂ` this is the complex-linear
map `ContMDiffMap.toL2`, and the `L²` inner product of two such classes is the integral of the
pointwise inner product (`ContMDiffMap.inner_toL2`). On any manifold, this pointwise inner
product is integrable when one of the two functions has compact support
(`ContMDiffMap.integrable_inner`). The map `ContMDiffMap.toL2` is injective when `μ` is positive
on nonempty open sets (`ContMDiffMap.toL2_injective`). This file proves that these classes are
dense (`ContMDiffMap.denseRange_toLp`, and `ContMDiffMap.denseRange_toL2` for `ℂ`): they form a
`𝕜`-subspace containing the real-valued smooth functions, and on a σ-compact Hausdorff manifold
such a subspace is dense for every locally finite measure
(`Submodule.dense_of_contMDiff_hasCompactSupport`): a function in `L²(M, μ)` orthogonal to it has
zero integral against every real-valued compactly supported smooth function, and therefore
vanishes almost everywhere by the fundamental lemma of the calculus of variations on manifolds
(`ae_eq_zero_of_integral_contMDiff_smul_eq_zero`).

No regularity of `μ` is assumed: the argument only uses that `μ` is finite, so that continuous
functions are square-integrable.
-/

public section

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

/-- **Compactly supported smooth functions are dense in `L²`.** On a σ-compact Hausdorff
manifold modelled on a finite-dimensional real space, a `𝕜`-subspace of `L²(M, μ)` containing the
class of every real-valued compactly supported smooth function is dense, for every locally finite
measure `μ`: a function orthogonal to it vanishes almost everywhere by the
fundamental lemma of the calculus of variations on manifolds. -/
theorem Submodule.dense_of_contMDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsLocallyFiniteMeasure μ] {𝕜 : Type*} [RCLike 𝕜]
    (S : Submodule 𝕜 (Lp 𝕜 2 μ))
    (hS : ∀ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g → HasCompactSupport g →
      ∃ s ∈ S, (s : M → 𝕜) =ᵐ[μ] fun x ↦ (g x : 𝕜)) :
    Dense (S : Set (Lp 𝕜 2 μ)) := by
  have hK : Sᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ Lp.eq_zero_iff_ae_eq_zero.2 ?_
    refine ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((Lp.memLp f).locallyIntegrable one_le_two) fun g hg hgc ↦ ?_
    obtain ⟨s, hs, hsg⟩ := hS g hg hgc
    rw [← Submodule.inner_right_of_mem_orthogonal hs hf, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hsg] with x hx
    simp [hx, RCLike.inner_apply, RCLike.real_smul_eq_coe_mul, mul_comm]
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    (Submodule.topologicalClosure_eq_top_iff.2 hK)

namespace ContMDiffMap

/-- The pointwise pairing `x ↦ ⟪f x, g x⟫_ℂ` of two complex-valued `C^n` functions on a manifold,
one of which has compact support, is integrable for every measure that is finite on compact
sets. -/
theorem integrable_inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {n : ℕ∞ω}
    {f g : C^n⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯} (hfg : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℂ) μ := by
  refine (f.contMDiff.continuous.inner g.contMDiff.continuous).integrable_of_hasCompactSupport ?_
  simp only [RCLike.inner_apply]
  rcases hfg with hf | hg
  · exact (hf.comp_left (map_zero (starRingEnd ℂ))).mul_left
  · exact hg.mul_right

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

variable (μ : Measure M) [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The class in `L²(M, μ)` of a complex-valued smooth function on a compact manifold, as a
complex-linear map. -/
def toL2 : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap ∘ₗ
    { toFun u := (u : C(M, ℂ))
      map_add' _ _ := rfl
      map_smul' c u := ContinuousMap.ext fun x ↦ complex_smul_apply c u x }

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
@[simp]
theorem toL2_apply (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    toL2 μ u = ContinuousMap.toLp 2 μ ℂ (u : C(M, ℂ)) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The `L²` inner product of the classes of two complex-valued smooth functions is the integral
of their pointwise inner product. -/
theorem inner_toL2 (u v : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ⟪toL2 μ u, toL2 μ v⟫_ℂ = ∫ x, ⟪u x, v x⟫_ℂ ∂μ := by
  rw [toL2_apply, toL2_apply, ContinuousMap.inner_toLp]
  simp [RCLike.inner_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A complex-valued smooth function on a compact manifold is determined by its class in
`L²(M, μ)` when `μ` is positive on nonempty open sets. -/
theorem toL2_injective [μ.IsOpenPosMeasure] : Function.Injective (toL2 (I := I) μ) :=
  fun u v h ↦ ext fun x ↦ by
    have h' : (u : C(M, ℂ)) = v :=
      ContinuousMap.toLp_injective μ (by simpa only [toL2_apply] using h)
    rw [← ContinuousMap.coe_apply u, ← ContinuousMap.coe_apply v, h']

/-- **Smooth functions are dense in `L²`.** On a compact Hausdorff manifold modelled on a
finite-dimensional real space, the classes in `L²(M, μ)` of the `𝕜`-valued smooth functions are
dense, for every finite Borel measure `μ` and `𝕜 = ℝ` or `ℂ`. -/
theorem denseRange_toLp (𝕜 : Type*) [RCLike 𝕜] :
    DenseRange fun u : C^∞⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯ ↦ ContinuousMap.toLp 2 μ 𝕜 (u : C(M, 𝕜)) := by
  -- The classes of smooth functions form a `𝕜`-subspace of `L²`.
  let S : Submodule 𝕜 (Lp 𝕜 2 μ) :=
    { carrier := Set.range fun u : C^∞⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯ ↦ ContinuousMap.toLp 2 μ 𝕜 (u : C(M, 𝕜))
      add_mem' := by
        rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
        refine ⟨u + v, ?_⟩
        rw [← map_add]
        exact congrArg (ContinuousMap.toLp 2 μ 𝕜) <| ContinuousMap.ext fun x ↦ by simp
      zero_mem' := ⟨0, map_zero (ContinuousMap.toLp 2 μ 𝕜)⟩
      smul_mem' := by
        rintro c _ ⟨u, rfl⟩
        let w : C^∞⟮I, M; 𝓘(ℝ, 𝕜), 𝕜⟯ :=
          ⟨fun x ↦ c * u x, (ContinuousLinearMap.mul ℝ 𝕜 c).contMDiff.comp u.contMDiff⟩
        have hw (x : M) : w x = c * u x := rfl
        refine ⟨w, ?_⟩
        rw [← map_smul]
        exact congrArg (ContinuousMap.toLp 2 μ 𝕜) <| ContinuousMap.ext fun x ↦ by simp [hw] }
  refine S.dense_of_contMDiff_hasCompactSupport I fun g hg _ ↦ ⟨_, ⟨⟨fun x ↦ (g x : 𝕜),
    (RCLike.ofRealCLM (K := 𝕜)).contMDiff.comp hg⟩, rfl⟩, ContinuousMap.coeFn_toLp μ _⟩

/-- **Smooth functions are dense in `L²`.** On a compact Hausdorff manifold modelled on a
finite-dimensional real space, the classes in `L²(M, μ)` of the complex-valued smooth functions
are dense, for every finite Borel measure `μ`. -/
theorem denseRange_toL2 : DenseRange (toL2 (I := I) μ) :=
  denseRange_toLp μ ℂ

end ContMDiffMap
