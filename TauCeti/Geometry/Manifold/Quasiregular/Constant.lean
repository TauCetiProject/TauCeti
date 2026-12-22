/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Sobolev.Map.Constant

/-!
# The Jacobian of a quasiregular map

Let `f : M → N` be a quasiregular map of oriented Riemannian manifolds of dimension `n ≥ 1`, with a
weak differential `Df`. Its signed Jacobian `J(Df)` is nonnegative almost everywhere, so it equals
the volume factor `normDet (Df)`, and it satisfies `J(Df) ≤ ‖Df‖ⁿ ≤ K J(Df)`.

If `J(Df) = 0` almost everywhere, then `Df = 0` almost everywhere, so `f` is locally constant. Hence
a non-constant quasiregular map of a connected manifold has a positive Jacobian on a set that is not
null. Positivity almost everywhere is a deeper statement and fails in dimension one: the map
`t ↦ max 0 t` of the real line is `1`-quasiregular and constant on a half-line.

## Main results

* `TauCeti.IsKQuasiregularMap.ae_orientedJacobian_eq_normDet`: `J(Df) = normDet (Df)` almost
  everywhere.
* `TauCeti.IsQuasiregularMap.isLocallyConstant_iff_ae_orientedJacobian_eq_zero`: a quasiregular map
  is locally constant exactly when its Jacobian vanishes almost everywhere.
* `TauCeti.IsQuasiregularMap.frequently_orientedJacobian_pos`,
  `TauCeti.IsQuasiregularMap.riemannianVolume_orientedJacobian_pos`: the Jacobian of a non-constant
  quasiregular map of a connected manifold is positive on a set of positive measure.

## References

* S. Rickman, *Quasiregular Mappings*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3) 26,
  Springer, 1993, Ch. I.
-/

public section

open Bundle Filter MeasureTheory
open scoped Manifold

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} [NeZero n] {oM : Manifold.Orientation I M (Fin n)}
  {oN : Manifold.Orientation J N (Fin n)}
  {K : ℝ} {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- The Jacobian of a quasiregular map is, almost everywhere, the unsigned volume factor of its
weak differential. -/
theorem IsKQuasiregularMap.ae_orientedJacobian_eq_normDet (hf : IsKQuasiregularMap oM oN K f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap =
        (Df x).toLinearMap.normDet := by
  filter_upwards [hf.ae_orientedJacobian_nonneg hDf] with x hx
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact Orientation.orientedJacobian_eq_normDet_of_nonneg _ _ hx

/-- A quasiregular map is locally constant exactly when its Jacobian vanishes almost everywhere. -/
theorem IsQuasiregularMap.isLocallyConstant_iff_ae_orientedJacobian_eq_zero
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) :
    IsLocallyConstant f ↔ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap = 0 := by
  obtain ⟨K, hf⟩ := isQuasiregularMap_iff.mp hf
  rw [← hDf.ae_eq_zero_iff_isLocallyConstant hf.continuous]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with x hx
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    rw [hx]
    exact Orientation.orientedJacobian_zero_of_pos _ _ (NeZero.pos n)
  · filter_upwards [h, hf.ae_eq_zero_of_orientedJacobian_eq_zero hDf] with x hx hzero
    exact hzero hx

/-- A quasiregular map of a connected manifold whose Jacobian vanishes almost everywhere is
constant. -/
theorem IsQuasiregularMap.apply_eq_of_ae_orientedJacobian_eq_zero [PreconnectedSpace M]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df)
    (h : ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap = 0)
    (x y : M) : f x = f y :=
  ((hf.isLocallyConstant_iff_ae_orientedJacobian_eq_zero hDf).mpr h).apply_eq_of_preconnectedSpace
    x y

/-- **A non-constant quasiregular map of a connected manifold has positive Jacobian on a set that is
not null.** -/
theorem IsQuasiregularMap.frequently_orientedJacobian_pos [PreconnectedSpace M]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) (hne : ∃ x y, f x ≠ f y) :
    ∃ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap := by
  obtain ⟨x, y, hxy⟩ := hne
  intro h
  refine hxy (hf.apply_eq_of_ae_orientedJacobian_eq_zero hDf ?_ x y)
  obtain ⟨K, hf⟩ := isQuasiregularMap_iff.mp hf
  filter_upwards [h, hf.ae_orientedJacobian_nonneg hDf] with x hx hx'
  exact le_antisymm (not_lt.mp hx) hx'

/-- **A non-constant quasiregular map of a connected manifold has positive Jacobian on a set of
positive Riemannian volume.** -/
theorem IsQuasiregularMap.riemannianVolume_orientedJacobian_pos [PreconnectedSpace M]
    [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) (hne : ∃ x y, f x ≠ f y) :
    0 < riemannianVolume I M {x |
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap} := by
  have h := hf.frequently_orientedJacobian_pos hDf hne
  rw [← ae_riemannianVolume, frequently_ae_iff] at h
  exact pos_iff_ne_zero.mpr h

end TauCeti
