/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Killing.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature from brackets of Killing fields

Let `X` and `Y` be Killing fields of a Riemannian manifold whose covariant derivatives vanish at a
point `p`. Then `∇[X, Y]` at `p` is the curvature operator `R(X, Y)`, and for every vector field `Z`
which is differentiable at `p`,

`R(X, Y) Z = -[[X, Y], Z]` at `p`.

On a symmetric space the infinitesimal transvections at `p` are Killing fields of this kind, with
every value at `p`, so the formula computes the curvature from a Lie algebra of Killing fields.

The proof uses Kostant's formula `∇²X(u, v) = R(u, X) v`
(`TauCeti.Manifold.IsKillingField.secondCovariantDerivative_eq_curvatureTensor`) and the first
Bianchi identity. The derivative of `Z` does not enter, because `[X, Y]` vanishes at `p`.

## Main results

* `TauCeti.Manifold.IsKillingField.covariantDerivative_mlieBracket_eq_curvatureTensor`:
  `∇_w [X, Y] = R(X, Y) w` at `p`.
* `TauCeti.Manifold.IsKillingField.curvatureTensor_eq_neg_mlieBracket_mlieBracket`:
  `R(X, Y) Z = -[[X, Y], Z]` at `p`.
-/

public section

open Bundle CovariantDerivative VectorField
open scoped ContDiff Manifold

namespace TauCeti.Manifold.IsKillingField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x)]
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]
  {X Y : Π x : M, TangentSpace I x} {p : M}

/-- **The covariant derivative of a bracket of Killing fields**: if `X` and `Y` are Killing fields
with `∇X = 0` and `∇Y = 0` at `p`, then `∇_w [X, Y] = R(X, Y) w` at `p`, for every metric-compatible
torsion-free connection. -/
theorem covariantDerivative_mlieBracket_eq_curvatureTensor (hX : IsKillingField I X)
    (hY : IsKillingField I Y)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hX0 : cov X p = 0) (hY0 : cov Y p = 0) (w : TangentSpace I p) :
    cov (mlieBracket I X Y) p w = cov.curvatureTensor p (X p) (Y p) w := by
  have hXY := cov.secondCovariantDerivative_apply cov hY.contMDiff p hX.contMDiff w
  have hYX := cov.secondCovariantDerivative_apply cov hX.contMDiff p hY.contMDiff w
  rw [hX0, zero_apply, map_zero, sub_zero,
    hY.secondCovariantDerivative_eq_curvatureTensor hcov ht] at hXY
  rw [hY0, zero_apply, map_zero, sub_zero,
    hX.secondCovariantDerivative_eq_curvatureTensor hcov ht] at hYX
  rw [covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free (n := ∞) (by simp)
    ((isTorsionFree_iff_torsion_eq_zero cov).2 ht) hX.contMDiff hY.contMDiff, ← hXY, ← hYX]
  have hB := cov.curvatureTensor_cyclic_eq_zero ht p w (Y p) (X p)
  have h₁ := congrArg (fun T ↦ T w) (cov.curvatureTensor_antisymm p (X p) (Y p))
  have h₂ := congrArg (fun T ↦ T (Y p)) (cov.curvatureTensor_antisymm p w (X p))
  simp only [LinearMap.neg_apply] at h₁ h₂
  rw [h₁, h₂, sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← hB]
  abel

/-- **Curvature from brackets of Killing fields**: if `X` and `Y` are Killing fields with `∇X = 0`
and `∇Y = 0` at `p`, then `R(X, Y) Z = -[[X, Y], Z]` at `p` for every vector field `Z` which is
differentiable at `p`, and for every metric-compatible torsion-free connection. -/
theorem curvatureTensor_eq_neg_mlieBracket_mlieBracket (hX : IsKillingField I X)
    (hY : IsKillingField I Y)
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hX0 : cov X p = 0) (hY0 : cov Y p = 0) {Z : Π x : M, TangentSpace I x}
    (hZ : MDiffAt (T% Z) p) :
    cov.curvatureTensor p (X p) (Y p) (Z p) = -mlieBracket I (mlieBracket I X Y) Z p := by
  have hXY : MDiffAt (T% (mlieBracket I X Y)) p :=
    (contMDiff_mlieBracket hX.contMDiff hY.contMDiff).mdifferentiable (by simp) p
  have htf := (isTorsionFree_iff_torsion_eq_zero cov).2 ht
  have hXY0 : mlieBracket I X Y p = 0 := by
    rw [← (isTorsionFree_iff cov).1 htf (hX.contMDiff.mdifferentiable (by simp) p)
      (hY.contMDiff.mdifferentiable (by simp) p), hX0, hY0, zero_apply, zero_apply, sub_zero]
  rw [← (isTorsionFree_iff cov).1 htf hXY hZ, hXY0, map_zero,
    hX.covariantDerivative_mlieBracket_eq_curvatureTensor hY hcov ht hX0 hY0, zero_sub, neg_neg]

end TauCeti.Manifold.IsKillingField
