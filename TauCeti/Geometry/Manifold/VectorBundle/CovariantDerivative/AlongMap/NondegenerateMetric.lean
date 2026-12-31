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

Let `∇` be a Levi-Civita connection of `g`, let `f` be `C²` at `x`, and let `L` be a tangent field
along `f`, differentiable at `x`, which is orthogonal to the tangent image of `f` near `x`. Then the
bilinear form `(v, w) ↦ g(∇_v L, df w)` on `T_x N` is symmetric. Indeed for vector fields `V`, `W`
on `N`, metric compatibility and the torsion identity `∇_V (df W) - ∇_W (df V) = df [V, W]` give

`g(∇_V L, df W) - g(∇_W L, df V) = g(L, ∇_W (df V) - ∇_V (df W)) = - g(L, df [V, W]) = 0`.

This is the symmetry of the second fundamental form in the direction of `L`. If moreover `L = df X`
for a vector field `X` on `N`, then `∇_X (df X)` is orthogonal to the tangent image at `x`, since
`g(∇_X (df X), df w) = g(∇_w (df X), df X) = ½ w g(df X, df X) = 0`.

For a positive definite metric the last hypothesis forces `df X = 0`. In general it says that `df X`
lies in the radical of the form induced by `g` on the tangent image, as for the null normal of a
null hypersurface.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsMetricCompatible.mvfderiv_apply_alongMap`: the product rule along a map.
* `IsMetricCompatible.apply_alongMap_eq_neg`: `g(∇_v V, W) = -g(V, ∇_v W)` if `g(V, W)` is locally
  constant.
* `IsMetricCompatible.apply_alongMap_self_eq_zero`: `g(∇_v L, L) = 0` if `g(L, L)` is locally
  constant.
* `IsMetricCompatible.apply_alongMap_mfderiv_eq_neg`: `g(∇_v L, df Y) = -g(L, ∇_v (df Y))` if
  `g(L, df Y)` vanishes locally.
* `IsLeviCivitaConnection.apply_alongMap_mfderiv_comm`: for a field `L` orthogonal to `f`, the form
  `g(∇_v L, df w)` is symmetric.
* `IsLeviCivitaConnection.apply_alongMap_mfderiv_eq_zero`:
  the covariant derivative along itself of a field tangent and orthogonal to `f` is orthogonal
  to `f`.

## References

* G. J. Galloway, *Null geometry and the Einstein equations*, 2004, Proposition 3.1, p. 5: the
  covariant derivative of the null normal of a null hypersurface along itself.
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

/-- If `g(V, W)` is constant near `x` for tangent fields `V`, `W` along `f`, then
`g(∇_v V, W) = -g(V, ∇_v W)` at `x`. -/
theorem IsMetricCompatible.apply_alongMap_eq_neg (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : MDifferentiableAt J I f x) {V W : ∀ y, TangentSpace I (f y)}
    (hV : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f V (f x)) x)
    (hW : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f W (f x)) x) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, g (f y) (V y) (W y) = c) (v : TangentSpace J x) :
    g (f x) (cov.alongMap J f V x v) (W x) = -g (f x) (V x) (cov.alongMap J f W x v) := by
  have h1 := h.mvfderiv_apply_alongMap hk hf hV hW v
  have h2 : (fun y ↦ g (f y) (V y) (W y)) =ᶠ[𝓝 x] fun _ ↦ c := hc
  rw [h2.mvfderiv_eq, mvfderiv_const, zero_apply] at h1
  exact eq_neg_of_add_eq_zero_left h1.symm

/-- If `g(L, L)` is constant near `x` for a tangent field `L` along `f`, then `∇_v L` is orthogonal
to `L` at `x`. -/
theorem IsMetricCompatible.apply_alongMap_self_eq_zero (h : g.IsMetricCompatible cov) (hk : k ≠ 0)
    (hf : MDifferentiableAt J I f x) {L : ∀ y, TangentSpace I (f y)}
    (hL : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f L (f x)) x) {c : ℝ}
    (hc : ∀ᶠ y in 𝓝 x, g (f y) (L y) (L y) = c) (v : TangentSpace J x) :
    g (f x) (cov.alongMap J f L x v) (L x) = 0 := by
  have h1 := h.apply_alongMap_eq_neg hk hf hL hL hc v
  rw [g.apply_comm (f x) (L x)] at h1
  exact self_eq_neg.1 h1

/-- Let `f` be a map which is `C²` at `x`, let `L` be a tangent field along `f` and `Y` a vector
field on the source, both differentiable at `x`, such that `g(L, df Y) = 0` near `x`. Then, for a
covariant derivative compatible with a metric `g` of class at least `C¹`,
`g(∇_v L, df Y) = -g(L, ∇_v (df Y))` at `x`. -/
theorem IsMetricCompatible.apply_alongMap_mfderiv_eq_neg [IsManifold J 1 N]
    (h : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt J I 2 f x)
    {L : ∀ y, TangentSpace I (f y)}
    (hL : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f L (f x)) x)
    {Y : Π y : N, TangentSpace J y} (hY : MDiffAt (T% Y) x)
    (horth : ∀ᶠ y in 𝓝 x, g (f y) (L y) (mfderiv J I f y (Y y)) = 0) (v : TangentSpace J x) :
    g (f x) (cov.alongMap J f L x v) (mfderiv J I f x (Y x)) =
      -g (f x) (L x) (cov.alongMap J f (fun y ↦ mfderiv J I f y (Y y)) x v) :=
  h.apply_alongMap_eq_neg hk (hf.mdifferentiableAt two_ne_zero) hL
    (hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hY) horth v

/-- **Symmetry of the second fundamental form in a normal direction.** Let `f` be a map which is
`C²` at `x`, and let `L` be a tangent field along `f`, differentiable at `x`, which is orthogonal to
the tangent image of `f` near `x`. Then, for a Levi-Civita connection,
`g(∇_v L, df w) = g(∇_w L, df v)`. The field `L` may be null. -/
theorem IsLeviCivitaConnection.apply_alongMap_mfderiv_comm [CompleteSpace F] [IsManifold J 2 N]
    (h : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hf : ContMDiffAt J I 2 f x)
    {L : ∀ y, TangentSpace I (f y)}
    (hL : MDifferentiableAt J 𝓘(ℝ, E) (sectionCoord ℝ (F := E) f L (f x)) x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace J y, g (f y) (L y) (mfderiv J I f y w) = 0)
    (v w : TangentSpace J x) :
    g (f x) (cov.alongMap J f L x v) (mfderiv J I f x w) =
      g (f x) (cov.alongMap J f L x w) (mfderiv J I f x v) := by
  have hV := FiberBundle.mdifferentiableAt_extend J F v
  have hW := FiberBundle.mdifferentiableAt_extend J F w
  have ht := cov.alongMap_mfderiv_sub_alongMap_mfderiv h.isTorsionFree hf hV hW
  have h1 := h.isMetricCompatible.apply_alongMap_mfderiv_eq_neg hk hf hL hW
    (horth.mono fun y hy ↦ hy _) v
  have h2 := h.isMetricCompatible.apply_alongMap_mfderiv_eq_neg hk hf hL hV
    (horth.mono fun y hy ↦ hy _) w
  have h3 := horth.self_of_nhds (mlieBracket J (FiberBundle.extend F v) (FiberBundle.extend F w) x)
  rw [← ht, map_sub] at h3
  simp only [FiberBundle.extend_apply_self] at h1 h2 h3
  linarith

/-- Let `f` be a map which is `C²` at `x`, and let `X` be a vector field on its source,
differentiable at `x`, such that near `x` the field `df X` along `f` is orthogonal to the tangent
image of `f`. Then, for a Levi-Civita connection, `∇_X (df X)` is orthogonal to the tangent image
of `f` at `x`. -/
theorem IsLeviCivitaConnection.apply_alongMap_mfderiv_eq_zero [CompleteSpace F] [IsManifold J 2 N]
    (h : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (hf : ContMDiffAt J I 2 f x)
    {X : Π y : N, TangentSpace J y} (hX : MDiffAt (T% X) x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace J y,
      g (f y) (mfderiv J I f y (X y)) (mfderiv J I f y w) = 0) (w : TangentSpace J x) :
    g (f x) (cov.alongMap J f (fun y ↦ mfderiv J I f y (X y)) x (X x)) (mfderiv J I f x w) = 0 := by
  have hXc := hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hX
  rw [h.apply_alongMap_mfderiv_comm hk hf hXc horth]
  exact h.isMetricCompatible.apply_alongMap_self_eq_zero hk (hf.mdifferentiableAt two_ne_zero) hXc
    (horth.mono fun y hy ↦ hy (X y)) w

end TauCeti.Manifold.ContMDiffNondegenerateMetric
