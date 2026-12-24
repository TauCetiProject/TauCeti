/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Manifold.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.Morse.Hessian
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import TauCeti.Geometry.Symplectic.QuadraticForm

/-!
# The Morse index at a zero of a Liouville field

Let `Z` be a Liouville field of a two-form `σ`, `L_Z σ = σ`, on a manifold `M` without boundary, and
`f` a function with `df(Z) ≥ 0` near a zero `p` of `Z` which is a critical point of `f`. If `σ` is
nondegenerate at `p`, the Morse index of `f` at `p` is at most half the dimension of `M`
(`TauCeti.IsLiouvilleVectorField.two_mul_manifoldMorseIndex_le_finrank`). In particular the critical
points of the function of a Weinstein manifold have index at most half the dimension.

Let `L` be the derivative at `p` of the time `-1` map `ψ` of the flow of `Z`. The flow rescales `σ`,
so `σ (L v) (L w) = e⁻¹ σ v w`. Since `f` increases along the flow, `f ∘ ψ ≤ f` near `p`, with
equality at `p`, so the Hessian of `f` at `p` does not increase under `L`. The bound is then
`QuadraticForm.two_mul_sigNeg_le_finrank_of_apply_apply_eq_mul`. The zero `p` need not be
hyperbolic, the critical point need not be nondegenerate, and `Z` need not be complete.

## Main results

* `TauCeti.IsLiouvilleVectorField.two_mul_manifoldMorseIndex_le_finrank`: the index bound.

## References

* K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*, AMS Colloquium Publications 59,
  2012, Chapter 11 (zeros of Liouville fields).
-/

public section

open Filter Module Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {σ : SmoothTwoForm I M} {Z : (x : M) → TangentSpace I x}
  {f : M → ℝ} {p : M}

/-- **The Morse index at a zero of a Liouville field is at most half the dimension.** Let `Z` be a
`C²` Liouville field of the two-form `σ`, `L_Z σ = σ`, and `p` a zero of `Z` at which `σ` is
nondegenerate. If `p` is a critical point of a function `f` which is `C²` at `p`, and `df(Z) ≥ 0`
near `p`, then twice the Morse index of `f` at `p` is at most the dimension. Neither a metric nor
completeness of `Z` nor nondegeneracy of the critical point is assumed. In infinite dimension both
sides are zero. -/
theorem IsLiouvilleVectorField.two_mul_manifoldMorseIndex_le_finrank
    (hZσ : IsLiouvilleVectorField σ.val Z) (hσ : (σ.bilinFormAt p).Nondegenerate)
    (hZ : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, Z y⟩ : TangentBundle I M))) (hp : Z p = 0)
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f p) (hcrit : p ∈ criticalPoints I f)
    (hfZ : ∀ᶠ x in 𝓝 p, 0 ≤ mvfderiv I f x (Z x)) :
    2 * manifoldMorseIndex I f p ≤ finrank ℝ E := by
  by_cases hE : Module.Finite ℝ E
  swap
  · have h := manifoldMorseIndex_le_finrank (I := I) (f := f) (x := p)
    rw [Module.finrank_of_not_finite hE] at h ⊢
    omega
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have hZ1 := hZ.of_le one_le_two
  have hfix := (hZ1 p).flowOf_eq_self_of_eq_zero hp (-1)
  have hdom := mem_flowDomain_of_eq_zero hp (-1)
  have hψ : ContMDiffAt I I 2 (flowOf Z (-1)) p :=
    contMDiffAt_flowOf_comp (n := 2) one_le_two hZ contMDiffAt_const contMDiffAt_id hdom
  -- `L` is the derivative at `p` of the time `-1` map `ψ` of the flow of `Z`.
  let L : End ℝ (TangentSpace I p) := fixedPointDerivative I (flowOf Z (-1)) ⟨p, hfix⟩
  have hL (v : TangentSpace I p) : L v = mfderiv I I (flowOf Z (-1)) p v :=
    fixedPointDerivative_apply ⟨p, hfix⟩ v
  rw [manifoldMorseIndex_eq_sigNeg_criticalHessian]
  refine QuadraticForm.two_mul_sigNeg_le_finrank_of_apply_apply_eq_mul (E := TangentSpace I p) _ hσ
    (L := L) (c := Real.exp (-1)) (by simp [Real.abs_exp]) (fun v w ↦ ?_) fun v ↦ ?_
  · -- The flow rescales `σ`.
    have h := DFunLike.congr_fun (hZσ.mpullback_flowOf_apply_eq_exp_smul hZ1
      (SmoothForm.mdifferentiable σ) hdom) ![v, w]
    rw [mpullback_apply_pair, hfix] at h
    rw [SmoothForm.bilinFormAt_apply, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply,
      SmoothBundleForm.eval₂_apply, hL, hL]
    -- `h` reads the images of `v` and `w` as tangent vectors at `ψ p`, which is `p`.
    exact h
  · -- `f - f ∘ ψ` has a local minimum at `p`, where its Hessian is `Hess f - Hess f ∘ (L, L)`.
    have hfψ : ContMDiffAt I 𝓘(ℝ) 2 (f ∘ flowOf Z (-1)) p := (hfix.symm ▸ hf).comp p hψ
    have hfd : ∀ᶠ x in 𝓝 p, MDifferentiableAt I 𝓘(ℝ) f x :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).mono fun x hx ↦
        hx.mdifferentiableAt two_ne_zero
    have hmin : IsLocalMin (f + -(f ∘ flowOf Z (-1))) p := by
      filter_upwards [eventually_monotoneOn_apply_flowOf_of_eq_zero hZ1 hp (hfd.and hfZ) (-1) 0]
        with x hx
      have h : f (flowOf Z (-1) x) ≤ f (flowOf Z 0 x) :=
        hx.2 (by simp) (by simp) (by simp : (-1 : ℝ) ≤ 0)
      rw [flowOf_zero] at h
      simpa only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, hfix, add_neg_cancel,
        ← sub_eq_add_neg, sub_nonneg] using h
    have h : 0 ≤ criticalHessian I (f + -(f ∘ flowOf Z (-1))) p v v :=
      ((hf.add hfψ.neg).of_le one_le_two).criticalHessian_self_nonneg_of_isLocalMin
        (BoundarylessManifold.isInteriorPoint' p) hmin v
    rw [criticalHessian_add (g := -(f ∘ flowOf Z (-1))) hf.contDiffAt_comp_extChartAt_symm
        hfψ.neg.contDiffAt_comp_extChartAt_symm, criticalHessian_neg, add_apply, add_apply,
      neg_apply, neg_apply, criticalHessian_comp_apply hfix hf hψ hcrit, ← sub_eq_add_neg,
      sub_nonneg] at h
    rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply, hL]
    -- As above, `h` reads the image of `v` as a tangent vector at `ψ p`.
    exact h

end TauCeti
