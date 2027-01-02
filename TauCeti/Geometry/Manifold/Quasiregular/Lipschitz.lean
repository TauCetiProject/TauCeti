/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.InnerDistortion
public import TauCeti.Geometry.Manifold.Sobolev.Map.Lipschitz
import TauCeti.Geometry.Manifold.Quasiregular.Opens

/-!
# Quasiregularity of locally Lipschitz maps

For maps locally Lipschitz in charts the only analytic condition left to check is the signed
distortion inequality for the classical differential almost everywhere. In particular, when
the interiors of smooth pieces cover almost every point, this criterion allows the
inequality to be checked there once local Lipschitz continuity across the boundaries is known.

If such a map is moreover `C¹` on an open set `U` containing almost every point, then its
distortions are read off its differentials at the points of `U`: the outer distortion is the maximum
of one and the supremum over `U` of the pointwise outer distortions, and so is the inner distortion
if the map is quasiregular. The essential suprema defining them are suprema because the pointwise
bounds are closed conditions on `U`.

## Main results

* `TauCeti.ContMDiffHolder.isKQuasiregularMap_iff`: the criterion with the classical differential.
* `TauCeti.ContMDiffHolder.outerDistortion_eq_max_one_iSup`,
  `TauCeti.ContMDiffHolder.innerDistortion_eq_max_one_iSup`: the distortions of a map which is `C¹`
  on an open set containing almost every point.

## References

* S. Heikkilä and P. Pankka, *De Rham algebras of closed quasiregularly elliptic manifolds
  are Euclidean*, §1, (1.1) and Appendix B, Proposition B.1.
-/

public section

open Bundle MeasureTheory TopologicalSpace TauCeti.Manifold.Orientation
open scoped ENNReal Manifold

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
  {oN : Manifold.Orientation J N (Fin n)} {K : ℝ} {f : M → N}

/-- A map locally Lipschitz in charts is `K`-quasiregular exactly when `K ≥ 1` and
`‖df‖ⁿ ≤ K J(df)` holds almost everywhere for its classical differential. -/
theorem ContMDiffHolder.isKQuasiregularMap_iff (hf : ContMDiffHolder I J 0 1 f) :
    IsKQuasiregularMap oM oN K f ↔ 1 ≤ K ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ‖mfderiv I J f x‖ ^ n ≤ K * (oM.orientationAt x).orientedJacobian
        (oN.orientationAt (f x)) (mfderiv I J f x).toLinearMap := by
  rw [TauCeti.isKQuasiregularMap_iff hf.hasWeakMFDerivMap_mfderiv, and_iff_right hf.isSobolevMap]

/-! ### Maps that are `C¹` on an open set containing almost every point -/

namespace ContMDiffHolder

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y)] {U : Opens M}

/-- Let `f` be locally Lipschitz in charts and `C¹` on an open set `U` containing almost every
point. The outer distortion of `f` is at most `C` exactly when `1 ≤ C` and the pointwise outer
distortion of `df_x` is at most `C` at every point `x` of `U`. -/
theorem outerDistortion_le_iff (hf : ContMDiffHolder I J 0 1 f)
    (hU : (U : Set M) ∈ Manifold.ae I M) (hfU : ContMDiffOn I J 1 f U) {C : ℝ≥0∞} :
    oM.outerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap ≤ C := by
  refine ⟨fun h ↦ hfU.outerDistortion_comp_subtypeVal_le_iff.1
    ((outerDistortion_comp_subtypeVal_le U).trans h), fun ⟨hC, h⟩ ↦ ?_⟩
  refine (Manifold.Orientation.outerDistortion_le_iff hf.isSobolevMap
    hf.hasWeakMFDerivMap_mfderiv).2 ⟨hC, ?_⟩
  filter_upwards [hU] with x hx using h x hx

/-- Let `f` be locally Lipschitz in charts and `C¹` on an open set `U` containing almost every
point. The outer distortion of `f` is the maximum of one and the supremum over `U` of the pointwise
outer distortions of its differentials. -/
theorem outerDistortion_eq_max_one_iSup (hf : ContMDiffHolder I J 0 1 f)
    (hU : (U : Set M) ∈ Manifold.ae I M) (hfU : ContMDiffOn I J 1 f U) :
    oM.outerDistortion oN f = max 1 (⨆ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap) :=
  eq_of_forall_ge_iff fun C ↦ by rw [hf.outerDistortion_le_iff hU hfU, max_le_iff, iSup₂_le_iff]

/-- Let `f` be quasiregular, locally Lipschitz in charts, and `C¹` on an open set `U` containing
almost every point. The inner distortion of `f` is at most `C` exactly when `1 ≤ C` and the
pointwise inner distortion of `df_x` is at most `C` at every point `x` of `U`. -/
theorem innerDistortion_le_iff (hf : ContMDiffHolder I J 0 1 f)
    (hU : (U : Set M) ∈ Manifold.ae I M) (hfU : ContMDiffOn I J 1 f U)
    (hfK : IsQuasiregularMap oM oN f) {C : ℝ≥0∞} :
    oM.innerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap) ≤ C := by
  refine ⟨fun h ↦ (hfU.innerDistortion_comp_subtypeVal_le_iff (hfK.comp_subtypeVal U)).1
    ((innerDistortion_comp_subtypeVal_le U).trans h), fun ⟨hC, h⟩ ↦ ?_⟩
  refine (hfK.innerDistortion_le_iff hf.hasWeakMFDerivMap_mfderiv).2 ⟨hC, ?_⟩
  filter_upwards [hU] with x hx using h x hx

/-- Let `f` be quasiregular, locally Lipschitz in charts, and `C¹` on an open set `U` containing
almost every point. The inner distortion of `f` is the maximum of one and the supremum over `U` of
the pointwise inner distortions of its differentials. -/
theorem innerDistortion_eq_max_one_iSup (hf : ContMDiffHolder I J 0 1 f)
    (hU : (U : Set M) ∈ Manifold.ae I M) (hfU : ContMDiffOn I J 1 f U)
    (hfK : IsQuasiregularMap oM oN f) :
    oM.innerDistortion oN f = max 1 (⨆ x ∈ U,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (mfderiv I J f x).toLinearMap)) :=
  eq_of_forall_ge_iff fun C ↦ by
    rw [hf.innerDistortion_le_iff hU hfU hfK, max_le_iff, iSup₂_le_iff]

end ContMDiffHolder

end TauCeti
