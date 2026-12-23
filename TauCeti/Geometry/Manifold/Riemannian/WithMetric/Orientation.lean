/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Orientations of the copy of a manifold carrying a metric

An orientation `o` of `M` gives an orientation `o.withMetric g` of the copy `WithMetric g` of `M`
carrying the Riemannian metric `g`. It is the one for which the tautological diffeomorphism
`WithMetric g → M` preserves orientations, so that oriented Riemannian invariants of the metrics
of one oriented manifold can be compared.

## Main definitions

* `TauCeti.Manifold.Orientation.withMetric`: the orientation of `WithMetric g` induced by an
  orientation of `M`.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_ofWithMetric`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_toWithMetric`: the tautological maps
  between `M` and `WithMetric g` preserve orientations.
* `TauCeti.Manifold.Orientation.eq_withMetric_iff`: `o.withMetric g` is the only orientation of
  `WithMetric g` for which the tautological map to `M` preserves orientations.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_diffeomorphWithMetric`: so does the
  identity diffeomorphism between the copies carrying two metrics.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι] {k k' : ℕ∞ω}
  (o : Manifold.Orientation I M ι)
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I k' E (fun x : M ↦ TangentSpace I x))

/-- The orientation of the copy of `M` carrying the metric `g` induced by an orientation of `M`:
the pullback along the tautological diffeomorphism `WithMetric g → M`. -/
noncomputable def withMetric : Manifold.Orientation I (WithMetric g) ι :=
  o.pullback WithMetric.contMDiff_ofWithMetric (fun x ↦
    WithMetric.coe_diffeomorph (g := g) 1 ▸
      (WithMetric.diffeomorph g 1).isInvertible_mfderiv one_ne_zero (x := x)) o.card_eq

/-- The tautological map from the copy of `M` carrying `g` to `M` preserves orientations. -/
theorem isOrientationPreservingAt_ofWithMetric (x : WithMetric g) :
    IsOrientationPreservingAt (o.withMetric g) o WithMetric.ofWithMetric x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- The induced orientation is the only orientation of the copy of `M` carrying `g` for which the
tautological map to `M` preserves orientations. -/
theorem eq_withMetric_iff {o' : Manifold.Orientation I (WithMetric g) ι} :
    o' = o.withMetric g ↔ ∀ x, IsOrientationPreservingAt o' o WithMetric.ofWithMetric x :=
  eq_pullback_iff _ _ _ _

/-- The opposite orientation of `M` induces the opposite orientation of the copy. -/
@[simp]
theorem withMetric_neg : (-o).withMetric g = -o.withMetric g :=
  pullback_neg _ _ _ _

/-- The tautological map from `M` to the copy of `M` carrying `g` preserves orientations. -/
theorem isOrientationPreservingAt_toWithMetric (x : M) :
    IsOrientationPreservingAt o (o.withMetric g) (WithMetric.toWithMetric g) x := by
  have h := IsOrientationPreservingAt.diffeomorph_symm (e := WithMetric.diffeomorph g 1) (y := x)
    (o := o.withMetric g) (o' := o)
    (by simpa only [WithMetric.coe_diffeomorph] using
      o.isOrientationPreservingAt_ofWithMetric g _) one_ne_zero
  simpa only [WithMetric.coe_diffeomorph_symm] using h

/-- The identity diffeomorphism from the copy of `M` carrying `g` to the copy carrying `g'`
preserves orientations. -/
theorem isOrientationPreservingAt_diffeomorphWithMetric (m : ℕ∞ω) (x : WithMetric g) :
    IsOrientationPreservingAt (o.withMetric g) (o.withMetric g')
      (WithMetric.diffeomorphWithMetric g g' m) x := by
  rw [show ⇑(WithMetric.diffeomorphWithMetric g g' m) =
    WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric from
      funext (WithMetric.diffeomorphWithMetric_apply g' m)]
  exact (o.isOrientationPreservingAt_toWithMetric g' _).comp
    (o.isOrientationPreservingAt_ofWithMetric g x)

end TauCeti.Manifold.Orientation
