/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Sobolev.Map.Constant

/-!
# Quasiregular maps with vanishing Jacobian

Let `f : M → N` be a quasiregular map of oriented Riemannian manifolds of dimension `n ≥ 1`, with a
weak differential `Df`. If `J(Df) = 0` almost everywhere, then `Df = 0` almost everywhere, so `f`
is locally constant. Hence a non-constant quasiregular map of a connected manifold has a positive
Jacobian on a set that is not null. Positivity almost everywhere is a deeper statement and fails
in dimension one: the map `t ↦ max 0 t` of the real line is `1`-quasiregular and constant on a
half-line.

Reversing one of the two orientations changes the sign of the Jacobian. So a map that is
quasiregular for both orientations of `N` has vanishing Jacobian and is locally constant.
Conversely, a locally constant map is quasiregular for every choice of orientations.

## Main results

* `TauCeti.IsQuasiregularMap.isLocallyConstant_iff_ae_orientedJacobian_eq_zero`: a quasiregular map
  is locally constant exactly when its Jacobian vanishes almost everywhere.
* `TauCeti.IsQuasiregularMap.frequently_orientedJacobian_pos_iff`,
  `TauCeti.IsQuasiregularMap.riemannianVolume_orientedJacobian_pos_iff`: a quasiregular map of a
  connected manifold is non-constant exactly when its Jacobian is positive on a set of positive
  measure.
* `TauCeti.IsQuasiregularMap.isQuasiregularMap_neg_right_iff`: a quasiregular map stays
  quasiregular when the target orientation is reversed exactly when it is locally constant.
* `TauCeti.IsQuasiregularMap.apply_eq_of_neg_right`: a map that is quasiregular for both
  orientations of the target is constant on connected components.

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

/-! ### Positivity of the Jacobian -/

/-- The Jacobian of a quasiregular map is positive on a set that is not null exactly when the map is
not locally constant. -/
theorem IsQuasiregularMap.frequently_orientedJacobian_pos_iff_not_isLocallyConstant
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) :
    (∃ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap) ↔
      ¬ IsLocallyConstant f := by
  rw [hf.isLocallyConstant_iff_ae_orientedJacobian_eq_zero hDf, Filter.Frequently, not_iff_not]
  obtain ⟨K, hK⟩ := isQuasiregularMap_iff.mp hf
  refine eventually_congr ?_
  filter_upwards [hK.ae_orientedJacobian_nonneg hDf] with x hx
  exact not_lt.trans ⟨fun h ↦ le_antisymm h hx, le_of_eq⟩

/-- **A quasiregular map of a connected manifold is non-constant exactly when its Jacobian is
positive on a set that is not null.** -/
theorem IsQuasiregularMap.frequently_orientedJacobian_pos_iff [PreconnectedSpace M]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) :
    (∃ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap) ↔
      ∃ x y, f x ≠ f y := by
  rw [hf.frequently_orientedJacobian_pos_iff_not_isLocallyConstant hDf,
    IsLocallyConstant.iff_is_const]
  push Not
  rfl

/-- **A quasiregular map of a connected manifold is non-constant exactly when its Jacobian is
positive on a set of positive Riemannian volume.** -/
theorem IsQuasiregularMap.riemannianVolume_orientedJacobian_pos_iff [PreconnectedSpace M]
    [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) :
    0 < riemannianVolume I M {x |
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      0 < (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap} ↔
      ∃ x y, f x ≠ f y := by
  rw [← hf.frequently_orientedJacobian_pos_iff hDf, ← ae_riemannianVolume, frequently_ae_iff,
    pos_iff_ne_zero]

/-! ### Reversing one orientation -/

/-- A locally constant map is `K`-quasiregular exactly when `1 ≤ K`, whatever the orientations. -/
theorem _root_.IsLocallyConstant.isKQuasiregularMap_iff (hf : IsLocallyConstant f) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K := by
  have := FiniteDimensional.completeSpace ℝ F
  have hsm : ContMDiff I J 1 f := hf.contMDiff
  refine ⟨IsKQuasiregularMap.one_le, fun hK ↦
    (TauCeti.isKQuasiregularMap_iff hsm.hasWeakMFDerivMap_mfderiv).mpr
      ⟨hK, hsm.isSobolevMap, Eventually.of_forall fun x ↦ ?_⟩⟩
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have h0 : mfderiv I J f x = 0 :=
    ((hasMFDerivAt_const (f x) x).congr_of_eventuallyEq (hf.eventually_eq x)).mfderiv
  simp [h0, ContinuousLinearMap.opNorm_zero, zero_pow (NeZero.ne n),
    Orientation.orientedJacobian_zero_of_pos _ _ (NeZero.pos n)]

/-- **Reversing one orientation.** A quasiregular map is also quasiregular for the reversed target
orientation exactly when it is locally constant. By `TauCeti.isQuasiregularMap_neg_left_iff` the
same holds for the reversed source orientation. -/
theorem IsQuasiregularMap.isQuasiregularMap_neg_right_iff (hf : IsQuasiregularMap oM oN f) :
    IsQuasiregularMap oM (-oN) f ↔ IsLocallyConstant f := by
  refine ⟨fun hf' ↦ ?_, fun h ↦ (h.isKQuasiregularMap_iff.mpr le_rfl).isQuasiregularMap⟩
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  obtain ⟨K, hK⟩ := isQuasiregularMap_iff.mp hf
  obtain ⟨K', hK'⟩ := isQuasiregularMap_iff.mp hf'
  refine (hf.isLocallyConstant_iff_ae_orientedJacobian_eq_zero hDf).mpr ?_
  filter_upwards [hK.ae_orientedJacobian_nonneg hDf, hK'.ae_orientedJacobian_nonneg hDf]
    with x hx hx'
  simp only [Manifold.Orientation.orientationAt_neg, Orientation.orientedJacobian_neg_right,
    neg_nonneg] at hx'
  exact le_antisymm hx' hx

/-- If a map is quasiregular for both orientations of the target, its weak differentials vanish
almost everywhere. -/
theorem IsQuasiregularMap.ae_eq_zero_of_neg_right (hf : IsQuasiregularMap oM oN f)
    (hf' : IsQuasiregularMap oM (-oN) f) (hDf : HasWeakMFDerivMap I J f Df) :
    ∀ᶠ x in Manifold.ae I M, Df x = 0 :=
  (hDf.ae_eq_zero_iff_isLocallyConstant hf.continuous).mpr
    (hf.isQuasiregularMap_neg_right_iff.mp hf')

/-- **A map that is quasiregular for both orientations of the target is constant on each connected
component of the source.** -/
theorem IsQuasiregularMap.apply_eq_of_neg_right (hf : IsQuasiregularMap oM oN f)
    (hf' : IsQuasiregularMap oM (-oN) f) {x y : M} (h : y ∈ connectedComponent x) : f y = f x :=
  (hf.isQuasiregularMap_neg_right_iff.mp hf').apply_eq_of_isPreconnected
    isPreconnected_connectedComponent h mem_connectedComponent

/-- A non-constant quasiregular map of a connected manifold is not quasiregular for the reversed
target orientation. -/
theorem IsQuasiregularMap.not_isQuasiregularMap_neg_right [PreconnectedSpace M]
    (hf : IsQuasiregularMap oM oN f) (hne : ∃ x y, f x ≠ f y) : ¬ IsQuasiregularMap oM (-oN) f := by
  rw [hf.isQuasiregularMap_neg_right_iff, IsLocallyConstant.iff_is_const]
  push Not
  exact hne

end TauCeti
