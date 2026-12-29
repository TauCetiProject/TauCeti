/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric

/-!
# Derivatives of a bilinear pairing along a variation

Let `F : ℝ → ℝ → M` be a two-parameter family of points, whose first argument is the variation
parameter `s` and whose second argument is the curve parameter `t`. Let `b` be a pointwise bilinear
pairing of tangent vectors satisfying the ambient product rule
`v (b(Y, Z)) = b(∇_v Y, Z) + b(Y, ∇_v Z)` for a connection `∇`. This file proves two pointwise
derivative formulas, valid where the family is `C²`:

* `∂/∂s b(∂_t F, ∂_t F) = 2 b(D_t ∂_s F, ∂_t F)`, for a symmetric `b` and a torsion-free `∇`;
* `d/dt b(V, γ') = b(D_t V, γ') + b(V, D_t γ')` for the variation field `V` of `γ = F 0`.

As for the product rule `CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin`, on which they
rest, the pairing need not be nondegenerate, and its regularity enters only through the ambient
product rule. The formulas for a Riemannian metric and for a nondegenerate metric of any signature
are special cases.

## Main results

* `CovariantDerivative.hasDerivAt_apply_curveVelocity_self`: the transverse derivative of
  `b(∂_t F, ∂_t F)`.
* `CovariantDerivative.hasDerivAt_apply_variationField_curveVelocity`: the product rule for the
  variation field against the velocity.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 3, §3, Lemma 3.5 and Ch. 9, §2,
  Proposition 2.4, whose proofs are the two derivative formulas.
* `TauCeti.Geometry.Manifold.Riemannian.VariationField`: the formulas for a Riemannian metric.
* `AlongCurve/NondegenerateMetric/Variation.lean`: the formulas for a
  nondegenerate metric.
-/

public section

open Bundle
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {b : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
  {F : ℝ → ℝ → M} {s t : ℝ}

/-- **The transverse derivative of the pairing of the velocity with itself.** Let `b` be a pointwise
bilinear pairing which at `F s t` is symmetric and satisfies the ambient product rule for a
torsion-free connection. Where the two-parameter family `F` is `C²`, the derivative in the first
parameter of `b(∂_t F, ∂_t F)` is `2 b(D_t ∂_s F, ∂_t F)`. -/
theorem hasDerivAt_apply_curveVelocity_self
    (hdiff : ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (F s t) →
      MDiffAt (T% Z) (F s t) → MDiffAt (fun y ↦ b y (Y y) (Z y)) (F s t))
    (hcompat : ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (F s t) →
      MDiffAt (T% Z) (F s t) → ∀ v : TangentSpace I (F s t),
        mvfderiv I (fun y ↦ b y (Y y) (Z y)) (F s t) v =
          b (F s t) (cov Y (F s t) v) (Z (F s t)) + b (F s t) (Y (F s t)) (cov Z (F s t) v))
    (hsymm : ∀ v w : TangentSpace I (F s t), b (F s t) v w = b (F s t) w v)
    (htorsion : cov.IsTorsionFree)
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (s, t)) :
    HasDerivAt (fun q ↦ b (F q t) (curveVelocity I (F q) t) (curveVelocity I (F q) t))
      (2 * b (F s t) (alongCurve cov (F s) (fun r ↦ curveVelocity I (fun q ↦ F q r) s) t)
        (curveVelocity I (F s) t)) s := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hcoord := hF.differentiableAt_sectionCoord_curveVelocity_snd (f := F)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F s t))
  have hcurve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun q ↦ F q t) s :=
    (hF.comp s (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) t)).contMDiffAt)
      |>.mdifferentiableAt two_ne_zero
  have hprod := (hasDerivWithinAt_apply_alongCurveWithin (γ := fun q ↦ F q t) (s := Set.univ)
    (t := s) hdiff hcompat hcurve.mdifferentiableWithinAt
    hcoord.differentiableWithinAt hcoord.differentiableWithinAt).hasDerivAt Filter.univ_mem
  rwa [alongCurveWithin_univ, ← alongCurve_curveVelocity_comm cov htorsion (f := F) (u := s)
    (v := t) (hF.of_le (by simp)), hsymm (curveVelocity I (F s) t), ← two_mul] at hprod

/-- **The product rule for the variation field against the velocity.** Let `b` be a pointwise
bilinear pairing which satisfies the ambient product rule for a connection at `F 0 t`. Where the
family `F` is `C²` at `(0, t)`, the derivative at `t` of `b(V, γ')` along the central curve
`γ = F 0` is `b(D_t V, γ') + b(V, D_t γ')`, for the variation field `V`. -/
theorem hasDerivAt_apply_variationField_curveVelocity
    (hdiff : ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (F 0 t) →
      MDiffAt (T% Z) (F 0 t) → MDiffAt (fun y ↦ b y (Y y) (Z y)) (F 0 t))
    (hcompat : ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) (F 0 t) →
      MDiffAt (T% Z) (F 0 t) → ∀ v : TangentSpace I (F 0 t),
        mvfderiv I (fun y ↦ b y (Y y) (Z y)) (F 0 t) v =
          b (F 0 t) (cov Y (F 0 t) v) (Z (F 0 t)) + b (F 0 t) (Y (F 0 t)) (cov Z (F 0 t) v))
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    HasDerivAt (fun r ↦ b (F 0 r) (variationField I F r) (curveVelocity I (F 0) r))
      (b (F 0 t) (alongCurve cov (F 0) (variationField I F) t) (curveVelocity I (F 0) t) +
        b (F 0 t) (variationField I F t) (acceleration cov (F 0) t)) t := by
  have hcoord := hF.differentiableAt_sectionCoord_curveVelocity_fst (f := F)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))
  have hγt : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (F 0) t :=
    hF.comp t (contMDiff_iff_contDiff.mpr (contDiff_prodMk_right (n := 2) (0 : ℝ))).contMDiffAt
  obtain ⟨u, hu, hγu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp hγt
  have hγcoord := differentiableAt_sectionCoord_curveVelocity (I := I) (E := E) (γ := F 0)
    (hγu.mono interior_subset) isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  rw [variationField_def, acceleration_def, ← alongCurveWithin_univ, ← alongCurveWithin_univ]
  exact (hasDerivWithinAt_apply_alongCurveWithin hdiff hcompat
    (hγt.mdifferentiableAt two_ne_zero).mdifferentiableWithinAt hcoord.differentiableWithinAt
    hγcoord.differentiableWithinAt).hasDerivAt Filter.univ_mem

end CovariantDerivative

end
