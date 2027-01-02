/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearDistortion.HilbertSchmidt
public import TauCeti.Geometry.Manifold.Quasiregular.OuterDistortion

/-!
# Hilbert–Schmidt distortion of a map

The Hilbert–Schmidt distortion `K_S(f)` of a continuous Sobolev map `f` of exponent `n ≥ 1` between
oriented Riemannian manifolds of dimension `n` is the essential supremum of the pointwise
Hilbert–Schmidt distortion of its weak differential, raised to at least one. It uses the
Hilbert–Schmidt norm in place of the operator norm, normalised by the factor `n^{n/2}` so that the
identity has distortion one. It is comparable to the outer distortion:

    K_S(f) ≤ K_O(f) ≤ n^{n/2} K_S(f).

So `f` is quasiregular exactly when `K_S(f)` is finite, and `K_S(f) = 1` exactly when `K_O(f) = 1`.

As for the outer distortion, the essential supremum is taken along the chartwise almost-everywhere
filter `TauCeti.Manifold.ae`, which is that of the Riemannian volume on a Lindelöf source with a
continuous metric.

## Main definitions

* `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion oM oN f`: the Hilbert–Schmidt distortion
  `K_S(f)`.

## Main results

* `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_le_ofReal_iff`: for a Sobolev map,
  `K_S(f) ≤ K` exactly when `1 ≤ K` and `‖Df‖_HSⁿ ≤ n^{n/2} K J(Df)` almost everywhere.
* `TauCeti.Manifold.Orientation.hilbertSchmidtDistortion_le_outerDistortion`,
  `TauCeti.Manifold.Orientation.outerDistortion_le_mul_hilbertSchmidtDistortion`: the comparison
  with the outer distortion.
* `TauCeti.isQuasiregularMap_iff_hilbertSchmidtDistortion_lt_top`: quasiregular maps are the maps of
  finite Hilbert–Schmidt distortion.

## References

* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, (2.23) and (2.24).
-/

public noncomputable section

open Bundle MeasureTheory Filter
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {n : ℕ} {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)}
  {K : ℝ} {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

namespace Manifold.Orientation

/-- For a continuous Sobolev map of exponent `n ≥ 1` with a weak differential `Df`, the
Hilbert–Schmidt distortion is the maximum of one and the essential supremum of the pointwise
Hilbert–Schmidt distortion of `Df x` over `Manifold.ae I M`. The additive Haar model volume on `E`
ensures that every choice of weak differential gives the same value.

Outside this Sobolev class or in the absence of a weak differential the value is infinity. -/
def hilbertSchmidtDistortion [_hn : NeZero n]
    [_haar : (volume : Measure E).IsAddHaarMeasure]
    (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
    (f : M → N) : ℝ≥0∞ :=
  weakMFDerivDistortion I J n f fun x A ↦
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x)) A

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

/-- The Hilbert–Schmidt distortion is the distortion measured by the pointwise Hilbert–Schmidt
distortion. -/
theorem hilbertSchmidtDistortion_def :
    oM.hilbertSchmidtDistortion oN f = weakMFDerivDistortion I J n f fun x A ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x)) A :=
  (rfl)

/-- Hilbert–Schmidt distortion is infinite unless the map is Sobolev and admits a weak
differential. -/
theorem hilbertSchmidtDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap
    (h : ¬ (IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df)) :
    oM.hilbertSchmidtDistortion oN f = ⊤ :=
  weakMFDerivDistortion_eq_top h

/-- The Hilbert–Schmidt distortion of a map that is not Sobolev is infinite. -/
theorem hilbertSchmidtDistortion_eq_top_of_not_isSobolevMap (hf : ¬ IsSobolevMap I J n f) :
    oM.hilbertSchmidtDistortion oN f = ⊤ :=
  weakMFDerivDistortion_eq_top_of_not_isSobolevMap hf

@[simp]
theorem one_le_hilbertSchmidtDistortion : 1 ≤ oM.hilbertSchmidtDistortion oN f :=
  one_le_weakMFDerivDistortion

/-- Reversing the orientations of both manifolds does not change the Hilbert–Schmidt distortion. -/
@[simp]
theorem hilbertSchmidtDistortion_neg_neg :
    (-oM).hilbertSchmidtDistortion (-oN) f = oM.hilbertSchmidtDistortion oN f := by
  simp only [hilbertSchmidtDistortion, orientationAt_neg,
    _root_.Orientation.hilbertSchmidtDistortion_neg_neg]

/-- Any weak differential computes the same essential supremum. -/
theorem hilbertSchmidtDistortion_eq_max_one_limsup (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.hilbertSchmidtDistortion oN f = max 1 (limsup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (Manifold.ae I M)) :=
  weakMFDerivDistortion_eq_max_one_limsup hf hDf

/-- The Hilbert–Schmidt distortion in terms of the essential supremum for the Riemannian volume. -/
theorem hilbertSchmidtDistortion_eq_max_one_essSup [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsSobolevMap I J n f) (hDf : HasWeakMFDerivMap I J f Df) :
    oM.hilbertSchmidtDistortion oN f = max 1 (essSup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (riemannianVolume I M)) :=
  weakMFDerivDistortion_eq_max_one_essSup hf hDf

/-- Test any extended bound on the Hilbert–Schmidt distortion using a given weak differential. -/
theorem hilbertSchmidtDistortion_le_iff {C : ℝ≥0∞} (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.hilbertSchmidtDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).hilbertSchmidtDistortion (oN.orientationAt (f x))
        (Df x).toLinearMap ≤ C :=
  weakMFDerivDistortion_le_iff hf hDf

/-- For a Sobolev map, `K_S(f) ≤ K` exactly when `1 ≤ K` and `‖Df‖_HSⁿ ≤ n^{n/2} K J(Df)` almost
everywhere. -/
theorem hilbertSchmidtDistortion_le_ofReal_iff (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.hilbertSchmidtDistortion oN f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      UnitarilyInvariantSeminorm.frobenius ℝ (TangentSpace I x) (TangentSpace J (f x))
          (Df x).toLinearMap ^ n ≤
        √(n : ℝ) ^ n * K *
          (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap := by
  rw [hilbertSchmidtDistortion_le_iff hf hDf, ENNReal.one_le_ofReal]
  refine and_congr_right fun hK ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact (oM.orientationAt x).hilbertSchmidtDistortion_le_ofReal_iff (oN.orientationAt (f x))
    (NeZero.pos n) (zero_le_one.trans hK)

/-- The Hilbert–Schmidt distortion is at most the outer distortion. -/
theorem hilbertSchmidtDistortion_le_outerDistortion :
    oM.hilbertSchmidtDistortion oN f ≤ oM.outerDistortion oN f := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  · obtain ⟨hf, Df, hDf⟩ := h
    refine (hilbertSchmidtDistortion_le_iff hf hDf).mpr ⟨one_le_outerDistortion, ?_⟩
    filter_upwards [((outerDistortion_le_iff hf hDf).mp le_rfl).2] with x hx
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    exact (_root_.Orientation.hilbertSchmidtDistortion_le_outerDistortion _ _ _).trans hx
  · rw [outerDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap h]
    exact le_top

/-- The outer distortion is at most `n^{n/2}` times the Hilbert–Schmidt distortion. -/
theorem outerDistortion_le_mul_hilbertSchmidtDistortion :
    oM.outerDistortion oN f ≤
      ENNReal.ofReal (√(n : ℝ) ^ n) * oM.hilbertSchmidtDistortion oN f := by
  have hc : 1 ≤ ENNReal.ofReal (√(n : ℝ) ^ n) :=
    ENNReal.one_le_ofReal.mpr (one_le_pow₀ (Real.one_le_sqrt.mpr
      (Nat.one_le_cast.mpr (NeZero.one_le (n := n)))))
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  · obtain ⟨hf, Df, hDf⟩ := h
    refine (outerDistortion_le_iff hf hDf).mpr
      ⟨one_le_mul hc one_le_hilbertSchmidtDistortion, ?_⟩
    filter_upwards [((hilbertSchmidtDistortion_le_iff hf hDf).mp le_rfl).2] with x hx
    let := oM.fact_finrank_tangentSpace x
    let := oN.fact_finrank_tangentSpace (f x)
    exact (_root_.Orientation.outerDistortion_le_mul_hilbertSchmidtDistortion _ _ _).trans
      (mul_le_mul_right hx _)
  · rw [hilbertSchmidtDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap h,
      ENNReal.mul_top (zero_lt_one.trans_le hc).ne']
    exact le_top

end Manifold.Orientation

open Manifold.Orientation

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

/-- **Quasiregular maps are the maps of finite Hilbert–Schmidt distortion.** -/
theorem isQuasiregularMap_iff_hilbertSchmidtDistortion_lt_top :
    IsQuasiregularMap oM oN f ↔ oM.hilbertSchmidtDistortion oN f < ⊤ := by
  rw [isQuasiregularMap_iff_outerDistortion_lt_top]
  exact ⟨hilbertSchmidtDistortion_le_outerDistortion.trans_lt, fun h ↦
    outerDistortion_le_mul_hilbertSchmidtDistortion.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

namespace Manifold.Orientation

/-- The Hilbert–Schmidt distortion is one exactly when the outer distortion is one. -/
theorem hilbertSchmidtDistortion_eq_one_iff_outerDistortion_eq_one :
    oM.hilbertSchmidtDistortion oN f = 1 ↔ oM.outerDistortion oN f = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (hilbertSchmidtDistortion_le_outerDistortion.trans_eq h).antisymm
      one_le_hilbertSchmidtDistortion⟩
  have hf : IsQuasiregularMap oM oN f :=
    isQuasiregularMap_iff_hilbertSchmidtDistortion_lt_top.mpr (h ▸ ENNReal.one_lt_top)
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  refine le_antisymm ((outerDistortion_le_iff hf.isSobolevMap hDf).mpr ⟨le_rfl, ?_⟩)
    one_le_outerDistortion
  filter_upwards [((hilbertSchmidtDistortion_le_iff hf.isSobolevMap hDf).mp h.le).2] with x hx
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact (_root_.Orientation.hilbertSchmidtDistortion_le_one_iff_outerDistortion_le_one _ _).mp hx

@[simp]
theorem hilbertSchmidtDistortion_const (c : N) :
    oM.hilbertSchmidtDistortion oN (fun _ ↦ c) = 1 :=
  hilbertSchmidtDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_const c)

@[simp]
theorem hilbertSchmidtDistortion_id (oM : Manifold.Orientation I M (Fin n)) :
    oM.hilbertSchmidtDistortion oM id = 1 :=
  hilbertSchmidtDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_id oM)

@[simp]
theorem hilbertSchmidtDistortion_of_isEmpty [IsEmpty M] : oM.hilbertSchmidtDistortion oN f = 1 :=
  hilbertSchmidtDistortion_eq_one_iff_outerDistortion_eq_one.mpr outerDistortion_of_isEmpty

end Manifold.Orientation

end TauCeti
