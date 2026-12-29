/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NegGradientFlow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Geometry.Manifold.Morse.GradientLike
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChartDerivative
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ExponentialDichotomy
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Global

/-!
# Global stable and unstable manifolds of a negative gradient flow

Let `f` be a `C^(n+1)` function on a compact boundaryless manifold, `1 ≤ n ≤ ∞`, and `g` a `C^n`
Riemannian metric. The stable set of a nondegenerate critical point `p` for the negative gradient
flow of `f` is the image of one injective `C^n` immersion of a Euclidean space, of dimension the
Morse index of `-f` at `p`. The unstable set is the image of an injective `C^n` immersion of a
Euclidean space of dimension the Morse index of `f`. No special form of the metric near `p` is
assumed. The two sets are transverse at `p` itself.

The derivative `D` of the gradient at `p` represents the Hessian, so
`Hess f (D v, v) = ⟪D v, D v⟫ > 0` for `v ≠ 0`. This is the hypothesis of the stable manifold
theorem for gradient-like fields
(`TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos`), applied to the
field `-grad f` and the function `-f`. Replacing `f` by `-f` reverses the flow and exchanges stable
and unstable sets.

## Main results

* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isImmersion_range_eq_stableSet` and
  `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isImmersion_range_eq_unstableSet`: the
  global stable and unstable manifolds as immersed Euclidean spaces.
* `span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_negGradientFlow_self`
  (in the namespace `TauCeti.IsManifoldNondegenerateCriticalPoint`): they are transverse at the
  critical point.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, §2.1.
* J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*, Springer, 1982, Chapter 2, §6.
-/

public section

open Bundle Filter Function Set Topology TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I 2 M] {f : M → ℝ} {p : M}

section Immersion

variable {n : ℕ∞} [IsManifold I (n + 1) M]
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
  (hf : ContMDiff I 𝓘(ℝ) (n + 1) f)

/-- **The global stable manifold of a critical point.** Let `f` be a `C^(n+1)` function on a compact
boundaryless manifold and `g` a `C^n` Riemannian metric, `1 ≤ n ≤ ∞`. The stable set of a
nondegenerate critical point `p` for the negative gradient flow of `f` is the image of an injective
`C^n` immersion of a Euclidean space of dimension the Morse index of `-f` at `p`, sending `0` to
`p`. -/
theorem exists_isImmersion_range_eq_stableSet (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    ∃ ι : EuclideanSpace ℝ (Fin (manifoldMorseIndex I (-f) p)) → M,
      Manifold.IsImmersion (𝓡 (manifoldMorseIndex I (-f) p)) I n ι ∧ Injective ι ∧ ι 0 = p ∧
        range ι = (g.negGradientFlow (by exact_mod_cast hn) (hf.of_le
          (by rw [← one_add_one_eq_two]; gcongr; exact_mod_cast hn))).stableSet p := by
  have hf₂ : ContMDiff I 𝓘(ℝ) 2 f :=
    hf.of_le (by rw [← one_add_one_eq_two]; gcongr; exact_mod_cast hn)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hn1 : (1 : ℕ∞ω) ≤ n := by exact_mod_cast hn
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := n)
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn1
  obtain ⟨hf₂p, hcrit, hinv⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hp
  have hgrad : MDifferentiableAt I I.tangent (fun y ↦ (mgradient I f y : TangentBundle I M)) p :=
    mdifferentiableAt_mgradient hf₂p
  have hV := contMDiff_neg_mgradient (n := n) hf
  have hc := isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient_one hn1 hf₂)
  -- The Hessian `Hess f (D v, v)` is `⟪D v, D v⟫`, for the derivative `D` of the gradient at `p`.
  have hpos (v u : TangentSpace I p) (hv : v ≠ 0)
      (hu : vectorFieldChartDerivative I (mgradient I f) p v = u) :
      0 < criticalHessian I f p u v := by
    rw [criticalHessian_apply_swap hf₂p,
      ← inner_vectorFieldChartDerivative_mgradient hgrad hf₂p hcrit, hu]
    refine real_inner_self_pos.2 fun h ↦ hv (hinv.injective ?_)
    rw [(vectorFieldChartDerivative_mgradient_apply_eq_zero_iff hgrad hf₂p hcrit v).1 (hu.trans h),
      map_zero]
  obtain ⟨ι, hι, hinj, h0, hr, -⟩ :=
    exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos (f := -f)
      (V := -mgradient I f) (p := p) hn hf₂p.neg hV hc
      (neg_eq_zero.2 (mgradient_eq_zero_iff.2 hcrit)) fun v hv ↦ by
        rw [vectorFieldChartDerivative_neg, criticalHessian_neg]
        refine (hpos v _ hv rfl).trans_eq ?_
        -- `rw [map_neg]` and `simp` cannot rewrite here: the argument `D v` has type `E`, while
        -- the Hessian expects `TangentSpace I p`, so `map_neg` is applied to the Hessian directly.
        exact ((neg_neg _).symm.trans (congrArg (fun L : E →L[ℝ] ℝ ↦ -L v)
          (map_neg (criticalHessian I f p) _).symm))
  refine ⟨ι, hι, hinj, h0, hr.trans (Set.ext fun y ↦ ?_)⟩
  rw [flowOf_eq_globalFlow (g.contMDiff_neg_mgradient_one hn1 hf₂) hc, Flow.mem_stableSet,
    g.negGradientFlow_eq_globalFlow hn1 hf₂ _ hc, mem_ofPred_eq]

/-- **The global unstable manifold of a critical point.** Let `f` be a `C^(n+1)` function on a
compact boundaryless manifold and `g` a `C^n` Riemannian metric, `1 ≤ n ≤ ∞`. The unstable set of a
nondegenerate critical point `p` for the negative gradient flow of `f` is the image of an injective
`C^n` immersion of a Euclidean space of dimension the Morse index of `f` at `p`, sending `0` to
`p`. -/
theorem exists_isImmersion_range_eq_unstableSet (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    ∃ ι : EuclideanSpace ℝ (Fin (manifoldMorseIndex I f p)) → M,
      Manifold.IsImmersion (𝓡 (manifoldMorseIndex I f p)) I n ι ∧ Injective ι ∧ ι 0 = p ∧
        range ι = (g.negGradientFlow (by exact_mod_cast hn) (hf.of_le
          (by rw [← one_add_one_eq_two]; gcongr; exact_mod_cast hn))).unstableSet p := by
  have h := exists_isImmersion_range_eq_stableSet (f := -f) g hn hf.neg hp.neg
  rwa [g.negGradientFlow_neg, Flow.stableSet_reverse, neg_neg] at h

end Immersion

/-- **Stable and unstable manifolds meet transversally at their critical point.** For a `C^n`
Riemannian metric, `n ≥ 1`, and a `C²` function `f` on a compact boundaryless manifold, the tangent
spaces at a nondegenerate critical point `p` of its unstable and stable sets for the negative
gradient flow span the tangent space of the manifold. -/
theorem span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_negGradientFlow_self
    {n : ℕ∞ω} (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hn : 1 ≤ n)
    (hf : ContMDiff I 𝓘(ℝ) 2 f) (hp : IsManifoldNondegenerateCriticalPoint I f p) :
    Submodule.span ℝ (mtangentConeAt I ((g.negGradientFlow hn hf).unstableSet p) p) ⊔
      Submodule.span ℝ (mtangentConeAt I ((g.negGradientFlow hn hf).stableSet p) p) = ⊤ := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold I 1 M := .of_le (n := 2) one_le_two
  have : IsManifold I ((1 : ℕ) : ℕ∞ω) M := by simpa
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le hn
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  obtain ⟨P, hP, hAP, -, -, K, α, -, hα, hs, hu⟩ :=
    hp.exists_stableProjection_exponential_bounds_neg_mgradient (mdifferentiableAt_mgradient (hf p))
  have hV := g.contMDiff_neg_mgradient_one hn hf
  have hc := isCompleteVectorField_of_compactSpace hV
  have hzero : (-mgradient I f) p = 0 := neg_eq_zero.2 <| mgradient_eq_zero_iff.2
    (isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hp).2.1
  rw [g.negGradientFlow_eq_globalFlow hn hf hV hc]
  exact ContinuousLinearMap.span_mtangentConeAt_unstableSet_sup_span_mtangentConeAt_stableSet_eq_top
    _ P hs hu hα hP hAP (n := 1) le_rfl (by simpa only [Nat.cast_one] using hV) hc hzero
    (LinearMap.coe_toContinuousLinearMap _)

end TauCeti.IsManifoldNondegenerateCriticalPoint
