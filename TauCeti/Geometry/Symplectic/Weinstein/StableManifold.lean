/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Weinstein.Basic
import TauCeti.Geometry.Manifold.Morse.GradientLike
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Symplectic.Weinstein.Subcritical

/-!
# The stable manifolds of a Weinstein manifold are isotropic

The skeleton of a Weinstein manifold of dimension `2n` is the union of the stable sets of the zeros
of its Liouville field `Z` (`TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`). For a continuous
Riemannian metric, this file shows that the stable set of a zero `p` is the image of an injective
smooth immersion of `ℝᵏ` which is isotropic for the symplectic form, where `k` is the Morse index of
`φ` at `p`, and `k ≤ n` (`TauCeti.IsWeinstein.exists_isotropic_immersion`).

The gradient-like inequality makes the zeros of `Z` hyperbolic, with stable subspace of dimension
the Morse index, so the immersion is the one of the stable manifold theorem
(`TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos`). The flow of `Z`
contracts the stable manifold to `p` with bounded derivative and multiplies the symplectic form by
`e^t`, so the form vanishes on the stable manifold
(`TauCeti.IsLiouvilleVectorField.apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf`).

The stable set need not be closed: its closure can meet the stable sets of zeros at lower levels of
`φ` (`TauCeti.IsWeinstein.closure_setOf_tendsto_subset`).

## Main results

* `TauCeti.IsWeinstein.exists_isotropic_immersion`: the stable set of a zero of the Liouville field
  is an injectively immersed isotropic `ℝᵏ`, with `k` the Morse index, at most half the dimension.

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

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {Z : (x : M) → TangentSpace I x} {φ : M → ℝ}
  {p : M}

/-- **The stable manifolds of a Weinstein manifold are isotropic.** Let `p` be a zero of the
Liouville field `Z` of a Weinstein manifold of dimension `2n`, for a continuous Riemannian metric.
The Morse index `k` of `φ` at `p` is at most `n`, and the set of points whose trajectory under the
flow of `Z` converges to `p` as `t → ∞` is the image of an injective smooth immersion of `ℝᵏ`, which
is isotropic for the symplectic form `σ`. -/
theorem IsWeinstein.exists_isotropic_immersion (h : IsWeinstein σ α Z φ) (hσ : σ.IsNondegenerate)
    {n : ℕ} (hn : finrank ℝ E = 2 * n) (hp : Z p = 0) :
    manifoldMorseIndex I φ p ≤ n ∧
      ∃ f : EuclideanSpace ℝ (Fin (manifoldMorseIndex I φ p)) → M,
        Manifold.IsImmersion (𝓡 (manifoldMorseIndex I φ p)) I ∞ f ∧ Injective f ∧
          range f = {x : M | Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)} ∧
          hσ.IsIsotropicMap (𝓡 (manifoldMorseIndex I φ p)) f := by
  refine ⟨by have := h.two_mul_manifoldMorseIndex_le_finrank hp; omega, ?_⟩
  obtain ⟨W, hW⟩ := h.exists_isLiouvilleCompletion
  obtain ⟨δ, hδ, hle⟩ := h.gradientLike
  have hcrit := h.isMorse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    (h.eq_zero_iff.1 hp)
  have : IsManifold I ((⊤ : ℕ∞) + 1) M := .of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  obtain ⟨f, hf, hinj, -, hrange, hbound⟩ :=
    exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos (n := ⊤) le_top
      (h.isMorse.contMDiff.of_le (by simp) p) h.contMDiff h.isCompleteVectorField hp fun v hv ↦
        hcrit.criticalHessian_vectorFieldChartDerivative_pos
          (h.contMDiff.mdifferentiable (by simp) p) hδ
          (.of_forall fun x ↦ (by gcongr; exact le_add_of_nonneg_left (sq_nonneg _) :
            δ * ‖mvfderiv I φ x‖ ^ 2 ≤ δ * (‖Z x‖ ^ 2 + ‖mvfderiv I φ x‖ ^ 2)).trans (hle x)) hv
  refine ⟨f, hf, hinj, hrange, hσ.isIsotropicMap_iff.2 fun x v w ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound x
  rw [SmoothBundleForm.eval₂_apply]
  exact (hW.isLiouvilleVectorField h.interior_eq).apply_mfderiv_mfderiv_eq_zero_of_tendsto_flowOf
    (h.contMDiff.of_le (by simp)) (SmoothForm.mdifferentiable σ)
    (.of_forall fun t ↦ h.isCompleteVectorField.mem_flowDomain t _)
    (hrange.subset (mem_range_self x)) (hC.mono fun _ ht ↦ ht.2) v w

end TauCeti
