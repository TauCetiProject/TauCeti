/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Analysis.Calculus.FDeriv.DifferenceQuotient
import TauCeti.Analysis.ODE.ExponentialDichotomy.StableSubspace
import TauCeti.Geometry.Manifold.Flow.StableManifold
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Stable manifolds of gradient-like vector fields

Let `V` be a vector field on a manifold `M` with a zero `p`, let `A` be its derivative at `p`, and
let `f` be a function which is `C²` at `p`, with Hessian `B` at `p`. If `B (A v, v) > 0` for every
`v ≠ 0`, then `B` is a Lyapunov form of `A`: the zero `p` is hyperbolic, and the stable subspace of
`A` has as dimension the negative index of `B`, which is the Morse index of `f` at `p`
(`ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace`). By the stable manifold
theorem, the points whose trajectory converges to `p` as `t → ∞` form the image of an injective
immersion of a Euclidean space of dimension the Morse index
(`TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos`).

The condition holds at a nondegenerate critical point `p` of `f` when `V` is gradient-like near `p`,
in the sense that `df(V) ≥ κ |df|²` near `p` for some `κ > 0` and a continuous Riemannian metric
(`TauCeti.IsManifoldNondegenerateCriticalPoint.criticalHessian_vectorFieldChartDerivative_pos`). In
the chart at `p`, at the point `p + t v`, both sides of the inequality are quadratic in `t` to
leading order, and comparing the coefficients gives `B (v, A v) ≥ κ' |B (v, ·)|²`, which is positive
because `B` is nondegenerate.

The convention is that `f` increases along `V`, so trajectories converge to `p` from below and the
stable manifold has the dimension of the negative space of the Hessian.

## Main results

* `TauCeti.IsManifoldNondegenerateCriticalPoint.eq_zero_of_eventually_nonneg`: a vector field with
  `df(V) ≥ 0` near a nondegenerate critical point of `f` vanishes there.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.criticalHessian_vectorFieldChartDerivative_pos`:
  the Hessian of `f` is a Lyapunov form of the derivative of a gradient-like field at its zero.
* `TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos`: the stable set
  of a zero of such a field is an injectively immersed Euclidean space of dimension the Morse index.

## References

* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, §2.1
  (stable and unstable manifolds of the critical points of a Morse function).
* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 9 (gradient-like vector fields).
-/

public section

open Bundle Filter Function Module Set VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {f : M → ℝ} {V : (x : M) → TangentSpace I x} {p : M}

/-- **The stable manifold of a gradient-like zero.** Let `V` be a complete `Cⁿ` vector field,
`1 ≤ n ≤ ∞`, with a zero at `p`, and let `A` be its derivative there. Let `f` be a function, `C²` at
`p`, whose Hessian at `p` satisfies `Hess f (A v, v) > 0` for `v ≠ 0`. Then the set of points whose
trajectory converges to `p` as `t → ∞` is the image of an injective `Cⁿ` immersion `g` of a
Euclidean space of dimension the Morse index of `f` at `p`, with `g 0 = p`. Moreover, for each `v`
the derivative at `v` of the time `t` flow on the stable manifold, read in the chart at `p`, stays
bounded as `t → ∞`. -/
theorem exists_isImmersion_range_eq_setOf_tendsto_flowOf_of_criticalHessian_pos
    [T2Space M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I (n + 1) M] (hf : ContMDiffAt I 𝓘(ℝ) 2 f p)
    (hV : ContMDiff I I.tangent n (fun y ↦ (V y : TangentBundle I M)))
    (hc : IsCompleteVectorField V) (hp : V p = 0)
    (hpos : ∀ v : E, v ≠ 0 → 0 < criticalHessian I f p (vectorFieldChartDerivative I V p v) v) :
    ∃ g : EuclideanSpace ℝ (Fin (manifoldMorseIndex I f p)) → M,
      Manifold.IsImmersion (𝓡 (manifoldMorseIndex I f p)) I n g ∧ Injective g ∧ g 0 = p ∧
      range g = {x | Tendsto (fun t ↦ flowOf V t x) atTop (𝓝 p)} ∧
      ∀ v, ∃ C, ∀ᶠ t in atTop, flowOf V t (g v) ∈ (extChartAt I p).source ∧
        ‖fderiv ℝ (fun w ↦ extChartAt I p (flowOf V t (g w))) v‖ ≤ C := by
  let A : E →L[ℝ] E := LinearMap.toContinuousLinearMap (vectorFieldChartDerivative I V p)
  -- Read the critical Hessian as a bilinear form on the model space `E`.
  let B : E →L[ℝ] E →L[ℝ] ℝ := criticalHessian I f p
  have hB : ∀ v w : E, B v w = B w v := criticalHessian_apply_swap hf
  have hAB : ∀ v : E, v ≠ 0 → 0 < B (A v) v := hpos
  have hdim : manifoldMorseIndex I f p = finrank ℝ A.stableSubspace :=
    manifoldMorseIndex_eq_sigNeg_criticalHessian.trans
      (ContinuousLinearMap.sigNeg_toQuadraticMap_eq_finrank_stableSubspace hB hAB)
  obtain ⟨g, hg, hinj, hg0, hrange, hbound⟩ :=
    exists_isImmersion_range_eq_setOf_tendsto_flowOf hn hV hc hp (A := A) (by simp [A])
      fun _ _ _ ↦
        ContinuousLinearMap.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos hB hAB
  let e : EuclideanSpace ℝ (Fin (manifoldMorseIndex I f p)) ≃L[ℝ] A.stableSubspace :=
    .ofFinrankEq (by simp [hdim])
  refine ⟨g ∘ e, isImmersion_comp_continuousLinearEquiv e hg, hinj.comp e.injective, by simp [hg0],
    by rw [e.surjective.range_comp, hrange], fun v ↦ ?_⟩
  obtain ⟨C, hC⟩ := hbound (e v)
  refine ⟨C * ‖(e : EuclideanSpace ℝ (Fin (manifoldMorseIndex I f p)) →L[ℝ] A.stableSubspace)‖,
    hC.mono fun t ht ↦ ⟨ht.1, ?_⟩⟩
  have h := e.comp_right_fderiv (f := fun w ↦ extChartAt I p (flowOf V t (g w))) (x := v)
  exact (congrArg norm h).le.trans
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact ht.2))

omit [FiniteDimensional ℝ E] in
/-- If `df(V) ≥ 0` near a nondegenerate critical point `p` of `f`, then a vector field `V` which is
differentiable at `p` vanishes there: `df(V)` has a minimum at `p`, so `Hess f (·, V p) = 0`. -/
theorem IsManifoldNondegenerateCriticalPoint.eq_zero_of_eventually_nonneg [IsManifold I 2 M]
    (hf : IsManifoldNondegenerateCriticalPoint I f p)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) p)
    (h : ∀ᶠ x in 𝓝 p, 0 ≤ mvfderiv I f x (V x)) : V p = 0 := by
  obtain ⟨hf2, hcrit, hinv⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hf
  have hmin : IsLocalMin (fun x ↦ mvfderiv I f x (V x)) p :=
    h.mono fun x hx ↦ by simpa [hcrit] using hx
  refine hinv.injective (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [criticalHessian_apply_swap hf2, criticalHessian_apply_eq_mvfderiv hf2 hcrit hV,
    TauCeti.mem_criticalPoints.1
      (hmin.mem_criticalPoints (BoundarylessManifold.isInteriorPoint' p)), map_zero]

section

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- For a continuous metric, an inequality `κ |df|² ≤ df(V)` near `p` holds in the chart at `p`,
with another constant and the norm of the model space. -/
private theorem exists_eventually_mul_norm_sq_fderiv_le (hf : ContMDiffAt I 𝓘(ℝ) 1 f p)
    {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ x in 𝓝 p, κ * ‖mvfderiv I f x‖ ^ 2 ≤ mvfderiv I f x (V x)) :
    ∃ κ' > 0, ∀ᶠ y in 𝓝 (extChartAt I p p),
      κ' * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) y‖ ^ 2 ≤
        fderiv ℝ (f ∘ (extChartAt I p).symm) y
          (mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V y) := by
  obtain ⟨C, hC, hbound⟩ :=
    Manifold.eventually_norm_fderiv_comp_extChartAt_symm_le_mul_norm_mgradient (I := I) p
  have hfd : ∀ᶠ x in 𝓝 p, MDifferentiableAt I 𝓘(ℝ) f x :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun x hx ↦
      hx.mdifferentiableAt one_ne_zero
  refine ⟨κ / C ^ 2, by positivity, ?_⟩
  suffices hx : ∀ᶠ x in 𝓝 p,
      κ / C ^ 2 * ‖fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p x)‖ ^ 2 ≤
        fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p x)
          (mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p x)) by
    have hsymm := (continuousAt_extChartAt_symm (I := I) p).tendsto
    rw [extChartAt_to_inv] at hsymm
    filter_upwards [hsymm.eventually hx, extChartAt_target_mem_nhds (I := I) p] with y hy hyt
    rwa [(extChartAt I p).right_inv hyt] at hy
  filter_upwards [hbound, h, hfd, extChartAt_source_mem_nhds (I := I) p] with x hxC hx hxd hxs
  have hd := (mdifferentiableAt_iff_source_of_mem_source
    (by rwa [extChartAt_source] at hxs)).1 hxd
  rw [I.range_eq_univ, mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt] at hd
  have hV : fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p x)
      (mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p x)) = mvfderiv I f x (V x) := by
    rw [mpullback_extChartAt_symm_apply_eq_mfderiv V hxs (by simp [I.range_eq_univ])]
    exact (DFunLike.congr_fun (mfderiv_eq_fderiv_comp_mfderiv_extChartAt hxs hd) (V x)).symm
  rw [hV]
  refine le_trans ?_ hx
  specialize hxC f
  rw [Manifold.norm_mgradient_eq_norm_mvfderiv] at hxC
  calc _ ≤ κ / C ^ 2 * (C * ‖mvfderiv I f x‖) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- **The Hessian is a Lyapunov form of the derivative of a gradient-like field.** Let `p` be a
nondegenerate critical point of `f` and `V` a vector field, differentiable at `p`, with
`κ |df|² ≤ df(V)` near `p` for some `κ > 0`, where `|df|` is the dual norm of a continuous
Riemannian metric. Then `V p = 0`, and if `A` is the derivative of `V` at `p`, then
`Hess f (A v, v) > 0` for `v ≠ 0`. -/
theorem IsManifoldNondegenerateCriticalPoint.criticalHessian_vectorFieldChartDerivative_pos
    [IsManifold I 2 M] (hf : IsManifoldNondegenerateCriticalPoint I f p)
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) p)
    {κ : ℝ} (hκ : 0 < κ) (h : ∀ᶠ x in 𝓝 p, κ * ‖mvfderiv I f x‖ ^ 2 ≤ mvfderiv I f x (V x))
    {v : E} (hv : v ≠ 0) :
    0 < criticalHessian I f p (vectorFieldChartDerivative I V p v) v := by
  obtain ⟨hf2, hcrit, hinv⟩ := isManifoldNondegenerateCriticalPoint_iff_criticalHessian.1 hf
  have hp : V p = 0 :=
    hf.eq_zero_of_eventually_nonneg hV (h.mono fun x hx ↦ (by positivity : (0 : ℝ) ≤ _).trans hx)
  obtain ⟨κ', hκ', h'⟩ := exists_eventually_mul_norm_sq_fderiv_le (hf2.of_le one_le_two) hκ h
  have hU := (hasFDerivAt_mpullback_extChartAt_symm_of_eq_zero hV hp
    (mem_extChartAt_source p)).differentiableAt.hasFDerivAt
  have hU0 : mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p p) = 0 := by
    -- The value is a tangent vector of the model space `E`, whose zero is that of `E`.
    exact (mpullback_extChartAt_symm_apply_eq_mfderiv V (mem_extChartAt_source p)
      (by simp only [I.range_eq_univ, univ_mem])).trans (by rw [hp, map_zero])
  have hG : HasFDerivAt (fderiv ℝ (f ∘ (extChartAt I p).symm)) (criticalHessian I f p)
      (extChartAt I p p) := by
    rw [criticalHessian_def]
    exact ((hf2.contDiffAt_comp_extChartAt_symm.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  have hle := hG.mul_norm_sq_apply_le_apply_apply hU
    (fderiv_comp_extChartAt_symm_eq_zero_of_mem_criticalPoints
      (TauCeti.mem_criticalPoints.2 hcrit)) hU0 h' v
  have hne : criticalHessian I f p v ≠ 0 := fun h0 ↦
    hv (hinv.injective (h0.trans (map_zero _).symm))
  refine ((mul_pos hκ' (pow_pos (norm_pos_iff.2 hne) 2)).trans_le hle).trans_eq ?_
  rw [vectorFieldChartDerivative_def]
  exact criticalHessian_apply_swap hf2 _ _

end

end TauCeti
