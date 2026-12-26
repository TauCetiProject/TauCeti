/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Kato
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SkewEndomorphism
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

/-!
# Kato's inequality for two-forms

For a smooth two-form `φ` on a Riemannian manifold of any dimension and `ε > 0`,

`-⟨∇*∇φ, φ⟩ / √(|φ|² + ε) ≤ Δ √(|φ|² + ε)`,

also at the zeros of `φ`, where `∇*∇` is the rough Laplacian of the Levi-Civita connection and
`Δ = div grad`. The bundle of two-forms carries the operator norm, so this is not an instance of the
inequality for sections of a Riemannian bundle. It is read off the inequality for the skew
endomorphism `K` with `φ(u, w) = ⟪K u, w⟫` in the Hilbert–Schmidt norm, `|K|² = 2 |φ|²`
(`CovariantDerivative.IsMetricCompatible.neg_hilbertSchmidtInner_roughLaplacian_div_sqrt_le`).

## Main results

* `TauCeti.SmoothForm.neg_alternatingFormInner_roughLaplacian_div_sqrt_le`: Kato's inequality.

## References

* P. Petersen, *Riemannian Geometry*, 3rd ed., Chapter 9.
-/

public section

open Bundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇ᵀ" => CovariantDerivative.leviCivitaConnection I M
local notation "∇Λ²" => CovariantDerivative.continuousAlternatingMap (Fin 2)
  (CovariantDerivative.leviCivitaConnection I M) (CovariantDerivative.trivial ℝ)

/-- **Regularized Kato inequality for two-forms.** For a smooth two-form `φ` on a Riemannian
manifold and `ε > 0`, `-⟨∇*∇φ, φ⟩ / √(|φ|² + ε) ≤ Δ √(|φ|² + ε)` at every point, including the
zeros of `φ`. Here `∇*∇` is the rough Laplacian of the Levi-Civita connection on two-forms and
`Δ = div grad`. -/
theorem neg_alternatingFormInner_roughLaplacian_div_sqrt_le (φ : SmoothForm I M ℝ 2) {ε : ℝ}
    (hε : 0 < ε) (x : M) :
    -alternatingFormInner (TangentSpace I x) 2 ((∇Λ²).roughLaplacian ∇ᵀ φ.val x) (φ.val x) /
        √(alternatingFormInner (TangentSpace I x) 2 (φ.val x) (φ.val x) + ε) ≤
      Manifold.laplaceBeltrami I
        (fun y ↦ √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε)) x := by
  have hmet := CovariantDerivative.isMetricCompatible_leviCivitaConnection I (M := M)
  let K := SmoothTwoForm.innerOperator (I := I) φ
  have hK (y : M) (u w : TangentSpace I y) : φ.val y ![u, w] = ⟪K y u, w⟫ := by
    rw [SmoothTwoForm.inner_innerOperator_apply, SmoothBundleForm.eval₂_apply]
  have hφ := φ.isSmoothForm.contMDiff
  -- In terms of the skew endomorphism `K`, both `|K|²` and `⟪∇*∇K, K⟫` are twice those of `φ`.
  have hN (y : M) := ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    (hK y) (hK y)
  have hL := ContinuousAlternatingMap.hilbertSchmidtInner_eq_two_mul_alternatingFormInner
    (φ := (∇Λ²).roughLaplacian ∇ᵀ φ.val x)
    (fun u w ↦ hmet.roughLaplacian_continuousAlternatingMap_apply_eq_inner ∇ᵀ hK hφ
      K.contMDiff x u w) (hK x)
  have hkato := hmet.neg_hilbertSchmidtInner_roughLaplacian_div_sqrt_le K.contMDiff
    (mul_pos two_pos hε) x
  have hr : ContMDiff I 𝓘(ℝ) 2 fun y ↦
      √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε) :=
    (φ.isSmoothForm.contMDiff_sqrt_alternatingFormInner_add hε).of_le (by simp)
  have hfun : (fun y ↦ √((K y).hilbertSchmidtInner (K y) + 2 * ε)) =
      √2 • fun y ↦ √(alternatingFormInner (TangentSpace I y) 2 (φ.val y) (φ.val y) + ε) := by
    funext y
    rw [hN, ← mul_add, Real.sqrt_mul zero_le_two, Pi.smul_apply, smul_eq_mul]
  rw [hfun, Manifold.laplaceBeltrami_smul I _ hr, hL, hN, ← mul_add,
    Real.sqrt_mul zero_le_two] at hkato
  refine le_of_mul_le_mul_left (hkato.trans' (le_of_eq ?_)) (Real.sqrt_pos.2 two_pos)
  field_simp
  rw [Real.sq_sqrt zero_le_two, mul_comm]

end TauCeti.SmoothForm
