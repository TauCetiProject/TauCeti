/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent

/-!
# Compatibility with a nondegenerate metric along a map

Let `g` be a nondegenerate metric on `M`, of any signature and of class `C^k` with `k ≠ 0`, and let
`f : N → M` be a map. For a covariant derivative `∇` on `TM` compatible with `g` this file proves
the product rule `v (g(V, W)) = g(∇_v V, W) + g(V, ∇_v W)` for tangent fields `V`, `W` along `f`
and `v ∈ T_x N`.

If `∇` is a Levi-Civita connection of `g`, `f` is `C²` at `x`, and `X` is a vector field on `N`,
differentiable at `x`, whose image `df X` is orthogonal to the tangent image of `f` near `x`, then
`∇_X (df X)` is orthogonal to the tangent image at `x`. Indeed for a vector field `W` on `N`, metric
compatibility and the torsion identity `∇_X (df W) - ∇_W (df X) = df [X, W]` give

`g(∇_X (df X), df W) = X g(df X, df W) - g(df X, df [X, W]) - ½ W g(df X, df X) = 0`.

For a positive definite metric the hypothesis forces `df X = 0`. In general it says that `df X` lies
in the radical of the form induced by `g` on the tangent image, as for the null normal of a null
hypersurface.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.mvfderiv_apply_alongMap`: the product rule along a map.
* `IsLeviCivitaConnection.apply_alongMap_mfderiv_eq_zero`:
  the covariant derivative along itself of a field tangent and orthogonal to `f` is orthogonal
  to `f`.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, Proposition 3.1, p. 5: the
  computation above, for the null normal of a null hypersurface.
-/

public section

open Bundle CovariantDerivative Filter VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {f : N → M} {x : N}

/-- **The product rule along a map** for a covariant derivative compatible with a nondegenerate
metric: `v (g(V, W)) = g(∇_v V, W) + g(V, ∇_v W)` for tangent fields `V`, `W` along a map `f`
differentiable at `x`, with coordinate readings differentiable at `x`, and `v` tangent at `x`. -/
theorem IsMetricCompatible.mvfderiv_apply_alongMap (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : MDifferentiableAt J I f x) {V W : ∀ y, TangentSpace I (f y)}
    (hV : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f V (f x)) x)
    (hW : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f W (f x)) x)
    (v : TangentSpace J x) :
    mvfderiv J (fun y ↦ g (f y) (V y) (W y)) x v =
      g (f x) (cov.alongMap J f V x v) (W x) + g (f x) (V x) (cov.alongMap J f W x v) :=
  CovariantDerivative.mvfderiv_apply_alongMap (b := fun z ↦ g z)
    (fun _ _ hY hZ ↦ g.mdifferentiableAt_apply hk hY hZ)
    (fun _ _ hY hZ v ↦ h.mvfderiv_eq hY hZ v) hf hV hW v

/-- Let `f` be a map which is `C²` at `x`, and let `X` be a vector field on its source,
differentiable at `x`, such that near `x` the field `df X` along `f` is orthogonal to the tangent
image of `f`. Then, for a Levi-Civita
connection, `∇_X (df X)` is orthogonal to the tangent image of `f` at `x`. -/
theorem IsLeviCivitaConnection.apply_alongMap_mfderiv_eq_zero [CompleteSpace F] [IsManifold J 2 N]
    (h : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hf : ContMDiffAt J I 2 f x)
    {X : Π y : N, TangentSpace J y} (hX : MDiffAt (T% X) x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace J y,
      g (f y) (mfderiv J I f y (X y)) (mfderiv J I f y w) = 0) (w : TangentSpace J x) :
    g (f x) (cov.alongMap J f (fun y ↦ mfderiv J I f y (X y)) x (X x)) (mfderiv J I f x w) = 0 := by
  let W : Π y : N, TangentSpace J y := FiberBundle.extend F w
  have hWx : W x = w := FiberBundle.extend_apply_self F w
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend J F w
  have hf1 : MDifferentiableAt J I f x := hf.mdifferentiableAt two_ne_zero
  have hXc := hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hX
  have hWc := hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hW
  -- A pairing that vanishes near `x` has zero derivative at `x`.
  have hzero (Y : Π y : N, TangentSpace J y) (v : TangentSpace J x) :
      mvfderiv J (fun y ↦ g (f y) (mfderiv J I f y (X y)) (mfderiv J I f y (Y y))) x v = 0 := by
    have : (fun y ↦ g (f y) (mfderiv J I f y (X y)) (mfderiv J I f y (Y y))) =ᶠ[𝓝 x]
        fun _ ↦ (0 : ℝ) := horth.mono fun y hy ↦ hy (Y y)
    rw [this.mvfderiv_eq, mvfderiv_const, zero_apply]
  have h1 := h.isMetricCompatible.mvfderiv_apply_alongMap hk hf1 hXc hWc (X x)
  have h2 := h.isMetricCompatible.mvfderiv_apply_alongMap hk hf1 hXc hXc (W x)
  have h3 := cov.alongMap_mfderiv_sub_alongMap_mfderiv h.isTorsionFree hf hX hW
  have h4 := horth.self_of_nhds (mlieBracket J X W x)
  rw [hzero] at h1 h2
  rw [← h3, map_sub] at h4
  rw [g.apply_comm (f x) (cov.alongMap J f _ x (W x))] at h2
  rw [← hWx]
  linarith

end TauCeti.Manifold.ContMDiffNondegenerateMetric
