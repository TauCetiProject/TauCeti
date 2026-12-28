/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.EmbeddedSubmanifold.TangentCondition
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Isotropic
public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Exhaustion
import TauCeti.Geometry.Manifold.Morse.GradientLike
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Symplectic.Weinstein.Subcritical

/-!
# The stable manifolds of a Weinstein manifold are isotropic

The skeleton of a Weinstein manifold of dimension `2n` is the union of the stable sets of the zeros
of its Liouville field `Z` (`TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`). For a continuous
Riemannian metric, this file shows that the stable set of a zero `p` is the image of a smooth
embedding of `ℝᵏ` which is isotropic for the symplectic form, where `k` is the Morse index of `φ` at
`p` (`TauCeti.IsWeinstein.exists_isIsotropicEmbedding`), so that `k ≤ n`.

The gradient-like inequality makes the zeros of `Z` hyperbolic, with stable subspace of dimension
the Morse index, so the stable set is injectively immersed by the stable manifold theorem
(`TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos`). For a general
vector field it need not be embedded, since a trajectory leaving `p` can return to it. Here `φ`
strictly increases along the trajectories, to the value `φ p` on the stable set of `p`, which
excludes this (`Flow.isEmbedding_of_semiconj_of_antitone`). The flow of `Z` contracts the stable
manifold to `p` with bounded derivative and multiplies the symplectic form by `e^t`, so the form
vanishes on the stable manifold
(`TauCeti.IsLiouvilleVectorField.apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf`).

The stable set need not be closed: its closure can meet the stable sets of zeros at lower levels of
`φ` (`TauCeti.IsWeinstein.closure_setOf_tendsto_subset`).

## Main results

* `TauCeti.IsWeinstein.exists_isIsotropicEmbedding`: the stable set of a zero of the Liouville field
  is an embedded isotropic `ℝᵏ`, with `k` the Morse index.
* `TauCeti.IsWeinstein.isEmbeddedSubmanifoldWith_setOf_tendsto`: the stable set of any point is an
  embedded submanifold with isotropic tangent spaces.
* `TauCeti.IsWeinstein.exists_isotropic_immersion`: the stable set of a zero is an injectively
  immersed isotropic `ℝᵏ`, and `k` is at most half the dimension.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11 (the stable manifolds of the zeros of a Liouville field are isotropic).
* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), arXiv:2411.19887, §2.3 (Weinstein manifolds).
* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), arXiv:1809.03427, §1.3 (the skeleton and its strata).
-/

public section

open Bundle Filter Function Module Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {φ : M → ℝ}
  {p : M}

/-- **The stable manifolds of a Weinstein manifold are embedded and isotropic.** Let `p` be a zero
of the Liouville field `Z` of a Weinstein manifold, for a continuous Riemannian metric, and let `k`
be the Morse index of `φ` at `p`. The set of points whose trajectory under the flow of `Z` converges
to `p` as `t → ∞` is the image of a smooth embedding of `ℝᵏ` which is isotropic for the symplectic
form `σ`. -/
theorem IsWeinstein.exists_isIsotropicEmbedding (h : IsWeinstein σ α Z φ) (hσ : σ.IsNondegenerate)
    (hp : Z p = 0) :
    ∃ f : EuclideanSpace ℝ (Fin (manifoldMorseIndex I φ p)) → M,
      hσ.IsIsotropicEmbedding (𝓡 (manifoldMorseIndex I φ p)) f ∧
        range f = {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} := by
  have : Nonempty M := ⟨p⟩
  have := h.isProperMap.finiteDimensional_of_manifold I
  obtain ⟨W, hW⟩ := h.exists_isLiouvilleCompletion
  obtain ⟨δ, hδ, hle⟩ := h.gradientLike
  have hcrit := h.isMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (h.eq_zero_iff.1 hp)
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨f, hf, hinj, hf0, hrange, ⟨θ, hθ, hθ0⟩, hbound⟩ :=
    exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos (n := ⊤) le_top
      (h.isMorse.contMDiff.of_le (by simp) p) h.contMDiff h.isCompleteVectorField hp fun v hv ↦
        hcrit.criticalHessian_vectorFieldChartDerivative_pos
          (h.contMDiff.mdifferentiable (by simp) p) hδ
          (.of_forall fun x ↦ (by gcongr; exact le_add_of_nonneg_left (sq_nonneg _) :
            δ * ‖mvfderiv I φ x‖ ^ 2 ≤ δ * (‖Z x‖ ^ 2 + ‖mvfderiv I φ x‖ ^ 2)).trans (hle x)) hv
  have hstable (v) : Tendsto (fun t ↦ flowOf Z t (f v)) atTop (𝓝 p) :=
    hrange.subset (mem_range_self v)
  refine ⟨f, ⟨hf, ?_, hσ.isIsotropicMap_iff.2 fun x v w ↦ ?_⟩, hrange⟩
  · -- The function `-φ` decreases along the stable set, to its strict minimum at `p`.
    obtain ⟨ψ, hψ, -⟩ := h.exists_flow
    refine Flow.isEmbedding_of_semiconj_of_antitone (φ := ψ) (θ := θ) (g := -φ) (a := 0)
      hf.contMDiff.continuous hinj (hψ ▸ hθ) (fun v ↦ Flow.mem_stableSet.2 (hθ0 v))
      h.isProperMap.continuous.neg (fun y ↦ ?_) fun y hy ↦ neg_lt_neg ?_
    · exact (hψ ▸ h.monotone_apply_flowOf (f y)).neg
    · rw [hf0]
      exact h.apply_lt_of_tendsto_flowOf_atTop (hstable y) (hf0 ▸ hinj.ne hy)
  · obtain ⟨C, hC⟩ := hbound x
    rw [SmoothBundleForm.eval₂_apply]
    exact (hW.isLiouvilleVectorField h.interior_eq).apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf
      (h.contMDiff.of_le (by simp)) (SmoothForm.mdifferentiable σ)
      (.of_forall fun t ↦ h.isCompleteVectorField.mem_flowDomain t _)
      (hstable x) (hC.mono fun _ ht ↦ ht.2) v w

/-- **The stable set of a point of a Weinstein manifold is an embedded submanifold with isotropic
tangent spaces**, for a continuous Riemannian metric. Its dimension is the Morse index of `φ` at the
point; the stable set of a point which is not a zero of the Liouville field is empty. -/
theorem IsWeinstein.isEmbeddedSubmanifoldWith_setOf_tendsto (h : IsWeinstein σ α Z φ)
    (hσ : σ.IsNondegenerate) (p : M) :
    IsEmbeddedSubmanifoldWith I (manifoldMorseIndex I φ p)
      (fun x L ↦ (hσ.symplecticFormAt x).IsIsotropic L)
      {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} := by
  obtain h0 | ⟨x, hx⟩ :=
    {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)}.eq_empty_or_nonempty
  · exact h0 ▸ isEmbeddedSubmanifoldWith_empty I _ _
  obtain ⟨f, hf, hrange⟩ :=
    h.exists_isIsotropicEmbedding hσ (h.eq_zero_of_tendsto_flowOf_atTop hx)
  exact hrange ▸ hf.isSmoothEmbedding.isEmbeddedSubmanifoldWith_range finrank_euclideanSpace_fin
    (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_forall.1 hf.isIsotropicMap)

/-- **The stable manifolds of a Weinstein manifold are isotropic.** Let `p` be a zero of the
Liouville field `Z` of a Weinstein manifold of dimension `2n`, for a continuous Riemannian metric.
The Morse index `k` of `φ` at `p` is at most `n`, and the set of points whose trajectory under the
flow of `Z` converges to `p` as `t → ∞` is the image of an injective smooth immersion of `ℝᵏ`, which
is isotropic for the symplectic form `σ`. The immersion is moreover an embedding, by
`TauCeti.IsWeinstein.exists_isIsotropicEmbedding`. -/
theorem IsWeinstein.exists_isotropic_immersion (h : IsWeinstein σ α Z φ) (hσ : σ.IsNondegenerate)
    {n : ℕ} (hn : finrank ℝ E = 2 * n) (hp : Z p = 0) :
    manifoldMorseIndex I φ p ≤ n ∧
      ∃ f : EuclideanSpace ℝ (Fin (manifoldMorseIndex I φ p)) → M,
        Manifold.IsImmersion (𝓡 (manifoldMorseIndex I φ p)) I ∞ f ∧ Injective f ∧
          range f = {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} ∧
          hσ.IsIsotropicMap (𝓡 (manifoldMorseIndex I φ p)) f := by
  refine ⟨by have := h.two_mul_manifoldMorseIndex_le_finrank hp; omega, ?_⟩
  obtain ⟨f, hf, hrange⟩ := h.exists_isIsotropicEmbedding hσ hp
  exact ⟨f, hf.isImmersion, hf.isEmbedding.injective, hrange, hf.isIsotropicMap⟩

end TauCeti
