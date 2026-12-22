/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import TauCeti.Geometry.Manifold.Riemannian.Orientation.Preserving

/-!
# Regularity of the right-angle rotation on an oriented Riemannian surface

An orientation `o` of a Riemannian surface orients every tangent plane (`orientationAt`), and
Mathlib's `Orientation.rightAngleRotation` rotates each tangent plane by `+π/2`. Applied to a
tangent vector field `s`, this rotation gives a field `J s` as regular as `s` and the metric
(`TauCeti.Manifold.Orientation.contMDiffAt_rightAngleRotation`,
`TauCeti.Manifold.Orientation.contMDiff_rightAngleRotation`).

The metric identifies `J s` with the Riesz dual of the covector `w ↦ vol(s, w)`, where `vol` is the
Riemannian volume form (`Orientation.inner_rightAngleRotation_left`). The regularity of `J s` thus
follows from that of the volume form (`TauCeti.isSmoothForm_riemannianVolumeForm`) and of the Riesz
dual (`Riemannian.Tensor.contMDiffAt_rieszDual`); no local frame appears in the statement.

Pointwise, a pair of unit vectors `(v₀, v₁)` satisfies `v₁ = J v₀` exactly when its oriented area is
one (`TauCeti.Manifold.Orientation.eq_rightAngleRotation_iff_riemannianVolumeForm_eq_one`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapters 2 and 9.
-/

public section

open Bundle Set TauCeti
open scoped Manifold ContDiff

noncomputable section

namespace Complex

/-- Under the canonical identification of the tangent space of `ℂ` with `ℂ`, the right-angle
rotation for the standard model orientation is multiplication by `Complex.I`.

Adapted from Giada Franz's unit-disk orientation check in `ForTauCeti`,
[8502f52e](https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/8502f52e18020541617643a93db6b41c83b93064). -/
theorem fromTangentSpace_rotation_complex (x : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    letI := (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
      (by simp)).fact_finrank_tangentSpace x
    NormedSpace.fromTangentSpace x (((Manifold.Orientation.model (I := 𝓘(ℝ, ℂ))
        Complex.orientation (by simp)).orientationAt x).rightAngleRotation v) =
      Complex.I * NormedSpace.fromTangentSpace x v := by
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
    (by simp)).fact_finrank_tangentSpace x
  have hf : _root_.Orientation.map (Fin 2) (fromTangentSpaceₗᵢ x).toLinearEquiv
      ((Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation (by simp)).orientationAt x) =
        Complex.orientation := by
    rw [fromTangentSpaceₗᵢ_toLinearEquiv]
    -- `NormedSpace.fromTangentSpace x` is the identity of the type synonym `TangentSpace`.
    exact Manifold.Orientation.map_orientationAt_model Complex.orientation (by simp) x
  simpa only [fromTangentSpaceₗᵢ_apply] using
    Orientation.rightAngleRotation_map_complex _ (fromTangentSpaceₗᵢ x) hf v

end Complex

namespace TauCeti.Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Rotation of equal model vectors at equal base points gives equal model vectors in the
oriented tangent planes. -/
theorem rightAngleRotation_tangentSpace_congr
    (o : Manifold.Orientation I M (Fin 2)) {p q : M} (hp : p = q)
    {v : TangentSpace I p} {w : TangentSpace I q} (hv : (v : E) = w) :
    (letI := o.fact_finrank_tangentSpace p;
      ((o.orientationAt p).rightAngleRotation v : E)) =
    (letI := o.fact_finrank_tangentSpace q;
      (o.orientationAt q).rightAngleRotation w) := by
  subst hp hv
  rfl

/-- A pair of unit tangent vectors `(v₀, v₁)` satisfies `v₁ = J v₀` exactly when it has
oriented area one, `vol(v₀, v₁) = 1`. -/
theorem eq_rightAngleRotation_iff_riemannianVolumeForm_eq_one
    (o : Manifold.Orientation I M (Fin 2)) {x : M} {v₀ v₁ : TangentSpace I x}
    (h₀ : ‖v₀‖ = 1) (h₁ : ‖v₁‖ = 1) :
    v₁ = (letI := o.fact_finrank_tangentSpace x; (o.orientationAt x).rightAngleRotation v₀) ↔
      riemannianVolumeForm o x ![v₀, v₁] = 1 := by
  let := o.fact_finrank_tangentSpace x
  rw [o.riemannianVolumeForm_eq_areaForm, ← (o.orientationAt x).inner_rightAngleRotation_left,
    inner_eq_one_iff_of_norm_eq_one (by simpa using h₀) h₁, eq_comm]

variable {n : ℕ∞ω} [IsManifold I (n + 1) M]
  [IsContMDiffRiemannianBundle I n E (TangentSpace I : M → Type _)]

/-- **The right-angle rotation preserves regularity at a point.** On a Riemannian surface with a
`C^n` metric, oriented by `o`, rotating a tangent vector field `s` by `+π/2` in each tangent plane
gives a field which is `C^n` at every point where `s` is. -/
theorem contMDiffAt_rightAngleRotation (o : Manifold.Orientation I M (Fin 2))
    {s : Π x : M, TangentSpace I x} {x : M} (hs : CMDiffAt n (T% s) x) :
    CMDiffAt n (T% (fun y ↦ letI := o.fact_finrank_tangentSpace y
      (o.orientationAt y).rightAngleRotation (s y))) x := by
  let Φ : Π y : M, TangentSpace I y →L[ℝ] ℝ := fun y ↦
    letI := o.fact_finrank_tangentSpace y
    (o.orientationAt y).areaForm' (s y)
  have hΦ (y : M) (w : TangentSpace I y) : Φ y w =
      (letI := o.fact_finrank_tangentSpace y; (o.orientationAt y).areaForm (s y) w) := by
    let := o.fact_finrank_tangentSpace y
    simp only [Φ, _root_.Orientation.areaForm'_apply, LinearMap.coe_toContinuousLinearMap']
  have hJ (y : M) : (letI := o.fact_finrank_tangentSpace y
      (o.orientationAt y).rightAngleRotation (s y)) =
        Riemannian.Tensor.rieszDual (I := I) y (Φ y) := by
    apply Riemannian.Tensor.eq_rieszDual_iff_inner_eq.mpr
    intro w
    let := o.fact_finrank_tangentSpace y
    rw [hΦ]
    exact (o.orientationAt y).inner_rightAngleRotation_left (s y) w
  have hd : ContMDiffAt I I.tangent n
      (fun y ↦ TotalSpace.mk' E y (Riemannian.Tensor.rieszDual (I := I) y (Φ y))) x := by
    apply Riemannian.Tensor.contMDiffAt_rieszDual x (mem_chart_source H x)
    intro j
    have hj := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := n) x j
    rw [TangentBundle.trivializationAt_baseSet] at hj
    have hjx := hj.contMDiffAt ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    have hvol := (isSmoothForm_riemannianVolumeForm (n := n) o).contMDiff x
    have heval := hvol.continuousAlternatingMap_bundle_apply
      (v := fun i y ↦ ![s y, Riemannian.Tensor.chartLocalFrame (I := I) x j y] i)
      (fun i ↦ by
        fin_cases i
        · exact hs
        · exact hjx)
    have hscalar := (contMDiffAt_totalSpace_iff.mp heval).2
    convert hscalar using 1
    funext y
    exact (hΦ y _).trans (o.riemannianVolumeForm_eq_areaForm _ _).symm
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    congrArg (TotalSpace.mk' E y) (hJ y))

/-- **The right-angle rotation preserves regularity.** On a Riemannian surface with a `C^n`
metric, oriented by `o`, rotating a `C^n` tangent vector field by `+π/2` in each tangent plane
gives a `C^n` field. -/
theorem contMDiff_rightAngleRotation (o : Manifold.Orientation I M (Fin 2))
    {s : Π x : M, TangentSpace I x} (hs : CMDiff n (T% s)) :
    CMDiff n (T% (fun x ↦ letI := o.fact_finrank_tangentSpace x
      (o.orientationAt x).rightAngleRotation (s x))) :=
  fun x ↦ o.contMDiffAt_rightAngleRotation (hs x)

end TauCeti.Manifold.Orientation
