/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Analysis.InnerProductSpace.OrientedJacobian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Orientation-preserving maps of oriented Riemannian manifolds

A map between oriented Riemannian manifolds of the same dimension preserves orientations at `x`
exactly when the oriented Jacobian of its differential at `x` is positive
(`TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_orientedJacobian_pos`), and the
oriented Jacobian is then the unsigned volume factor of the differential
(`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.orientedJacobian_eq_normDet`).

Let `M` be an oriented Riemannian manifold and `F` an oriented real inner product space of the
same dimension, with its constant orientation. If `f : M → F` preserves orientations at `x`,
its derivative `mvfderiv I f x` sends a family of tangent vectors at `x` on which the Riemannian
volume form is positive to a family on which the volume form of `F` is positive, and conversely
(`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.volumeForm_mvfderiv_comp_pos_iff`).

On an oriented Riemannian surface the volume form of a pair of tangent vectors is the area form of
the oriented tangent plane (`TauCeti.Manifold.Orientation.riemannianVolumeForm_eq_areaForm`).

For an oriented Riemannian surface and a map `φ` into `ℂ` with its constant standard orientation
`Complex.orientation`, the volume form of `ℂ` is the area form `(w, z) ↦ Im (conj w * z)`.
If `φ` preserves orientations at `x`, a pair of tangent vectors has positive area form exactly
when its image `(w, z)` under `mvfderiv I φ x` satisfies `0 < Im (conj w * z)`
(`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.im_conj_mvfderiv_mul_pos_iff`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ComplexConjugate

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A map between oriented Riemannian manifolds of dimension `n` preserves orientations at `x`
exactly when the oriented Jacobian of its differential at `x` is positive. -/
theorem isOrientationPreservingAt_iff_orientedJacobian_pos {F G N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {n : ℕ}
    {o : Manifold.Orientation I M (Fin n)} {o' : Manifold.Orientation J N (Fin n)}
    {f : M → N} {x : M} :
    IsOrientationPreservingAt o o' f x ↔
      letI := o.fact_finrank_tangentSpace x
      letI := o'.fact_finrank_tangentSpace (f x)
      0 < (o.orientationAt x).orientedJacobian (o'.orientationAt (f x))
        (mfderiv I J f x).toLinearMap := by
  let := o.fact_finrank_tangentSpace x
  let := o'.fact_finrank_tangentSpace (f x)
  rw [isOrientationPreservingAt_iff, _root_.Orientation.orientedJacobian_pos_iff]
  refine ⟨fun ⟨e, he, ho⟩ ↦ ⟨e.toLinearEquiv, congrArg (·.toLinearMap) he, ho⟩,
    fun ⟨e, he, ho⟩ ↦ ⟨e.toContinuousLinearEquiv, ContinuousLinearMap.coe_injective he, ?_⟩⟩
  simpa using ho

/-- If a map between oriented Riemannian manifolds of dimension `n` preserves orientations at `x`,
the oriented Jacobian of its differential at `x` is the unsigned volume factor
`LinearMap.normDet`. -/
theorem IsOrientationPreservingAt.orientedJacobian_eq_normDet {F G N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
    {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {n : ℕ}
    {o : Manifold.Orientation I M (Fin n)} {o' : Manifold.Orientation J N (Fin n)}
    {f : M → N} {x : M} (hf : IsOrientationPreservingAt o o' f x) :
    letI := o.fact_finrank_tangentSpace x
    letI := o'.fact_finrank_tangentSpace (f x)
    (o.orientationAt x).orientedJacobian (o'.orientationAt (f x)) (mfderiv I J f x).toLinearMap =
      (mfderiv I J f x).toLinearMap.normDet := by
  let := o.fact_finrank_tangentSpace x
  let := o'.fact_finrank_tangentSpace (f x)
  exact _root_.Orientation.orientedJacobian_eq_normDet_of_nonneg _ _
    (isOrientationPreservingAt_iff_orientedJacobian_pos.mp hf).le

/-- If `f` maps an oriented Riemannian manifold into `F` with its constant orientation `oF`
and preserves orientations at `x`, then `oF.volumeForm (mvfderiv I f x ∘ v)` is positive exactly
when the Riemannian volume form is positive on the family of tangent vectors `v`. -/
theorem IsOrientationPreservingAt.volumeForm_mvfderiv_comp_pos_iff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fact (Module.finrank ℝ F = n)] {o : Manifold.Orientation I M (Fin n)}
    {oF : _root_.Orientation ℝ F (Fin n)} {hn : Fintype.card (Fin n) = Module.finrank ℝ F}
    {f : M → F} {x : M} (hf : IsOrientationPreservingAt o (model (I := 𝓘(ℝ, F)) oF hn) f x)
    (v : Fin n → TangentSpace I x) :
    0 < oF.volumeForm (mvfderiv I f x ∘ v) ↔ 0 < riemannianVolumeForm o x v := by
  let := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, hmap⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hf
  let e' : TangentSpace I x ≃ₗ[ℝ] F :=
    (e.trans (NormedSpace.fromTangentSpace (f x))).toLinearEquiv
  have hmap' : _root_.Orientation.map (Fin n) e' (o.orientationAt x) = oF := by
    simp only [e', ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      hmap, map_orientationAt_model]
  have hv : mvfderiv I f x ∘ v = e' ∘ v := by
    ext i
    simp [e', mvfderiv, ← he]
  rw [riemannianVolumeForm_apply, hv, ← hmap', _root_.Orientation.volumeForm_map_comp_pos_iff]

/-- On an oriented Riemannian surface, the volume form evaluated on a pair `![v₀, v₁]` is the
area form `ω(v₀, v₁)` of the oriented tangent plane. -/
theorem riemannianVolumeForm_eq_areaForm (o : Manifold.Orientation I M (Fin 2)) {x : M}
    (v₀ v₁ : TangentSpace I x) :
    riemannianVolumeForm o x ![v₀, v₁] =
      (letI := o.fact_finrank_tangentSpace x; (o.orientationAt x).areaForm v₀ v₁) := by
  let := o.fact_finrank_tangentSpace x
  rw [riemannianVolumeForm_apply, (o.orientationAt x).areaForm_to_volumeForm]

/-- If `φ` maps an oriented Riemannian surface into `ℂ` with its constant standard orientation
`Complex.orientation` and preserves orientations at `x`, then
`0 < Im (conj (mvfderiv I φ x X) * mvfderiv I φ x Y)` exactly when the area form is positive on
the pair of tangent vectors `(X, Y)`. -/
theorem IsOrientationPreservingAt.im_conj_mvfderiv_mul_pos_iff
    {o : Manifold.Orientation I M (Fin 2)}
    {hn : Fintype.card (Fin 2) = Module.finrank ℝ ℂ} {φ : M → ℂ} {x : M}
    (hφ : IsOrientationPreservingAt o (model (I := 𝓘(ℝ, ℂ)) Complex.orientation hn) φ x)
    (X Y : TangentSpace I x) :
    0 < (conj (mvfderiv I φ x X) * mvfderiv I φ x Y).im ↔
      0 < (letI := o.fact_finrank_tangentSpace x; (o.orientationAt x).areaForm X Y) := by
  let := o.fact_finrank_tangentSpace x
  have : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  have h := hφ.volumeForm_mvfderiv_comp_pos_iff ![X, Y]
  rw [riemannianVolumeForm_eq_areaForm] at h
  rw [← h, ← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  congr! 2
  ext i
  fin_cases i <;> rfl

end TauCeti.Manifold.Orientation
