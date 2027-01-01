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

* `TauCeti.Manifold.Orientation.orientationAt_withMetric`: the tangent orientations of
  `o.withMetric g` are those of `o`.
* `TauCeti.Manifold.Orientation.map_orientationAt_withMetric`: the differential of the tautological
  map carries the tangent orientations of `o.withMetric g` to those of `o`.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_ofWithMetric`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_toWithMetric`: the tautological maps
  between `M` and `WithMetric g` preserve orientations.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_diffeomorph`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_diffeomorph_symm`: the same for the
  bundled diffeomorphism `WithMetric.diffeomorph g m` and its inverse. They are not `simp` lemmas,
  because `simp` rewrites the underlying functions to `ofWithMetric` and `toWithMetric g`.
* `TauCeti.Manifold.Orientation.eq_withMetric_iff`: `o.withMetric g` is the only orientation of
  `WithMetric g` for which the tautological map to `M` preserves orientations.
* `TauCeti.Manifold.Orientation.nonempty_orientation_withMetric_iff`: `WithMetric g` carries an
  orientation exactly when `M` does.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_diffeomorphWithMetric`: the identity
  diffeomorphism between the copies carrying two metrics preserves orientations.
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

/-- The differential of the tautological map `WithMetric g → M` carries the tangent orientations of
`o.withMetric g` to those of `o`. -/
theorem map_orientationAt_withMetric (x : WithMetric g)
    (D : TangentSpace I x ≃L[ℝ] TangentSpace I x.ofWithMetric)
    (hD : (D : TangentSpace I x →L[ℝ] TangentSpace I x.ofWithMetric) =
      mfderiv I I WithMetric.ofWithMetric x) :
    _root_.Orientation.map ι D.toLinearEquiv ((o.withMetric g).orientationAt x) =
      o.orientationAt x.ofWithMetric :=
  map_orientationAt_pullback _ _ _ _ x D hD

/-- The orientation of the tangent space of the copy of `M` carrying `g` at `x` is that of the
tangent space of `M` at the underlying point. Both tangent spaces are the model space. -/
@[simp]
theorem orientationAt_withMetric (x : WithMetric g) :
    (o.withMetric g).orientationAt x = o.orientationAt x.ofWithMetric := by
  -- The tangent spaces at `x` and at `x.ofWithMetric` are both the model space `E`, so the identity
  -- of `E` is an equivalence between them, and `Orientation.map_refl` applies to it.
  have hrefl : _root_.Orientation.map ι (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv =
      Equiv.refl _ := _root_.Orientation.map_refl ι
  exact (Equiv.congr_fun hrefl ((o.withMetric g).orientationAt x)).symm.trans
    (o.map_orientationAt_withMetric g x (ContinuousLinearEquiv.refl ℝ E)
      (WithMetric.mfderiv_ofWithMetric x).symm)

/-- The tautological map from the copy of `M` carrying `g` to `M` preserves orientations. -/
@[simp]
theorem isOrientationPreservingAt_ofWithMetric (x : WithMetric g) :
    IsOrientationPreservingAt (o.withMetric g) o WithMetric.ofWithMetric x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- The tautological diffeomorphism from the copy of `M` carrying `g` to `M` preserves
orientations. -/
theorem isOrientationPreservingAt_diffeomorph (m : ℕ∞ω) (x : WithMetric g) :
    IsOrientationPreservingAt (o.withMetric g) o (WithMetric.diffeomorph g m) x := by
  rw [WithMetric.coe_diffeomorph]
  exact o.isOrientationPreservingAt_ofWithMetric g x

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
@[simp]
theorem isOrientationPreservingAt_toWithMetric (x : M) :
    IsOrientationPreservingAt o (o.withMetric g) (WithMetric.toWithMetric g) x := by
  rw [← WithMetric.coe_diffeomorph_symm 1]
  exact (o.isOrientationPreservingAt_diffeomorph g 1 _).diffeomorph_symm one_ne_zero

/-- The inverse of the tautological diffeomorphism, from `M` to the copy of `M` carrying `g`,
preserves orientations. -/
theorem isOrientationPreservingAt_diffeomorph_symm (m : ℕ∞ω) (x : M) :
    IsOrientationPreservingAt o (o.withMetric g) (WithMetric.diffeomorph g m).symm x := by
  rw [WithMetric.coe_diffeomorph_symm]
  exact o.isOrientationPreservingAt_toWithMetric g x

omit o in
/-- The copy of `M` carrying `g` has an orientation exactly when `M` does. -/
@[simp]
theorem nonempty_orientation_withMetric_iff :
    Nonempty (Manifold.Orientation I (WithMetric g) ι) ↔
      Nonempty (Manifold.Orientation I M ι) := by
  refine ⟨fun ⟨o⟩ ↦ ?_, fun ⟨o⟩ ↦ ⟨o.withMetric g⟩⟩
  have hd := (WithMetric.diffeomorph g 1).symm.isLocalDiffeomorph
  exact ⟨o.pullback hd.contMDiff (hd.isInvertible_mfderiv one_ne_zero) o.card_eq⟩

/-- The identity diffeomorphism from the copy of `M` carrying `g` to the copy carrying `g'`
preserves orientations. -/
@[simp]
theorem isOrientationPreservingAt_diffeomorphWithMetric (m : ℕ∞ω) (x : WithMetric g) :
    IsOrientationPreservingAt (o.withMetric g) (o.withMetric g')
      (WithMetric.diffeomorphWithMetric g g' m) x := by
  rw [show ⇑(WithMetric.diffeomorphWithMetric g g' m) =
    WithMetric.toWithMetric g' ∘ WithMetric.ofWithMetric from
      funext (WithMetric.diffeomorphWithMetric_apply g' m)]
  exact (o.isOrientationPreservingAt_toWithMetric g' _).comp
    (o.isOrientationPreservingAt_ofWithMetric g x)

end TauCeti.Manifold.Orientation
