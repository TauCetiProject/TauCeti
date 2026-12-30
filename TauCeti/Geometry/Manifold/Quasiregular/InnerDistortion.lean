/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.OuterDistortion
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison

/-!
# Inner and maximal distortion of a quasiregular map

The inner distortion `K_I(f)` of a quasiregular map `f` between oriented Riemannian manifolds of
dimension `n ≥ 1` is the essential supremum of the pointwise inner distortion of its weak
differential, raised to at least one. For maps that are not quasiregular it is infinite: the
projection `(x₁, …, xₙ) ↦ (x₁, …, xₙ₋₁, 0)`, `n ≥ 2`, has pointwise inner distortion `0`, but it is
not quasiregular. The maximal distortion `K(f)` is the maximum of the outer distortion `K_O(f)`
(`TauCeti.Manifold.Orientation.outerDistortion`) and `K_I(f)`. Martio, Rickman and Väisälä call `f`
`K`-quasiregular when `K(f) ≤ K`; here `K`-quasiregular (`TauCeti.IsKQuasiregularMap`) means
`K_O(f) ≤ K`.

For a quasiregular map,

    K_I(f) ≤ K_O(f)ⁿ⁻¹,     K_O(f) ≤ K_I(f)ⁿ⁻¹,     K_O(f) ≤ K(f) ≤ K_O(f)ⁿ⁻¹.

So both definitions single out the same class of maps: a map is quasiregular exactly when its
maximal distortion is finite.

As for the outer distortion, the essential supremum is taken along the chartwise almost-everywhere
filter `TauCeti.Manifold.ae`, which is that of the Riemannian volume on a Lindelöf source with a
continuous metric.

## Main definitions

* `TauCeti.Manifold.Orientation.innerDistortion oM oN f`: the inner distortion `K_I(f)`.
* `TauCeti.Manifold.Orientation.maximalDistortion oM oN f`: the maximal distortion `K(f)`.

## Main results

* `TauCeti.IsQuasiregularMap.isLeast_innerDistortion`: for a quasiregular map, `K_I(f)` is the least
  `K ≥ 1` with `J(Df) ≤ K ℓ(Df)ⁿ` almost everywhere, `ℓ` being the minimal stretch.
* `TauCeti.IsQuasiregularMap.innerDistortion_le_outerDistortion_pow`,
  `TauCeti.IsQuasiregularMap.outerDistortion_le_innerDistortion_pow`: the comparison of inner and
  outer distortion.
* `TauCeti.isQuasiregularMap_iff_maximalDistortion_lt_top`: quasiregular maps are the maps of finite
  maximal distortion.

## References

* O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular mappings*, §2.20, p. 14, and
  (2.25).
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

/-- The inner distortion of a quasiregular map with a weak differential `Df` is the maximum of one
and the essential supremum of the pointwise inner distortion of `Df x` over `Manifold.ae I M`. The
additive Haar model volume on `E` ensures that every choice of weak differential gives the same
value. Maps that are not quasiregular have infinite inner distortion. -/
def innerDistortion [NeZero n] [(volume : Measure E).IsAddHaarMeasure]
    (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
    (f : M → N) : ℝ≥0∞ :=
  open Classical in
  if IsQuasiregularMap oM oN f then
    weakMFDerivDistortion I J n f fun x A ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x)) A)
  else ⊤

/-- The maximal distortion of a map is the maximum of its outer and inner distortion. -/
def maximalDistortion [NeZero n] [(volume : Measure E).IsAddHaarMeasure]
    (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
    (f : M → N) : ℝ≥0∞ :=
  max (oM.outerDistortion oN f) (oM.innerDistortion oN f)

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

/-- The inner distortion of a map that is not quasiregular is infinite. -/
theorem innerDistortion_eq_top_of_not_isQuasiregularMap (hf : ¬ IsQuasiregularMap oM oN f) :
    oM.innerDistortion oN f = ⊤ := by
  rw [innerDistortion, ite_eq_right hf]

@[simp]
theorem one_le_innerDistortion : 1 ≤ oM.innerDistortion oN f := by
  unfold innerDistortion
  split
  · exact one_le_weakMFDerivDistortion
  · exact le_top

theorem maximalDistortion_def :
    oM.maximalDistortion oN f = max (oM.outerDistortion oN f) (oM.innerDistortion oN f) :=
  (rfl)

/-- The maximal distortion of a map that is not quasiregular is infinite. -/
theorem maximalDistortion_eq_top_of_not_isQuasiregularMap (hf : ¬ IsQuasiregularMap oM oN f) :
    oM.maximalDistortion oN f = ⊤ := by
  rw [maximalDistortion_def, innerDistortion_eq_top_of_not_isQuasiregularMap hf, max_top_right]

theorem outerDistortion_le_maximalDistortion :
    oM.outerDistortion oN f ≤ oM.maximalDistortion oN f :=
  le_max_left _ _

theorem innerDistortion_le_maximalDistortion :
    oM.innerDistortion oN f ≤ oM.maximalDistortion oN f :=
  le_max_right _ _

@[simp]
theorem one_le_maximalDistortion : 1 ≤ oM.maximalDistortion oN f :=
  one_le_innerDistortion.trans innerDistortion_le_maximalDistortion

/-- Reversing the orientations of both manifolds does not change the inner distortion. -/
@[simp]
theorem innerDistortion_neg_neg :
    (-oM).innerDistortion (-oN) f = oM.innerDistortion oN f := by
  by_cases hf : IsQuasiregularMap oM oN f
  · rw [innerDistortion, innerDistortion, ite_eq_left (isQuasiregularMap_neg_neg_iff.mpr hf),
      ite_eq_left hf]
    simp only [orientationAt_neg, _root_.Orientation.innerDistortion_neg_neg]
  · rw [innerDistortion_eq_top_of_not_isQuasiregularMap hf,
      innerDistortion_eq_top_of_not_isQuasiregularMap (isQuasiregularMap_neg_neg_iff.not.mpr hf)]

/-- Reversing the orientations of both manifolds does not change the maximal distortion. -/
@[simp]
theorem maximalDistortion_neg_neg :
    (-oM).maximalDistortion (-oN) f = oM.maximalDistortion oN f := by
  simp only [maximalDistortion_def, outerDistortion_neg_neg, innerDistortion_neg_neg]

end Manifold.Orientation

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

open Manifold.Orientation

/-! ### The inner distortion as an essential supremum -/

/-- The inner distortion of a quasiregular map is the distortion measured by the pointwise inner
distortion. -/
theorem IsQuasiregularMap.innerDistortion_eq_weakMFDerivDistortion
    (hf : IsQuasiregularMap oM oN f) :
    oM.innerDistortion oN f = Manifold.weakMFDerivDistortion I J n f fun x A ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x)) A) := by
  rw [innerDistortion, ite_eq_left hf]

/-- Any weak differential of a quasiregular map computes its inner distortion. -/
theorem IsQuasiregularMap.innerDistortion_eq_max_one_limsup (hf : IsQuasiregularMap oM oN f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.innerDistortion oN f = max 1 (limsup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (Df x).toLinearMap)) (Manifold.ae I M)) := by
  rw [innerDistortion, ite_eq_left hf]
  exact Manifold.weakMFDerivDistortion_eq_max_one_limsup hf.isSobolevMap hDf

/-- The inner distortion of a quasiregular map in terms of the essential supremum for the Riemannian
volume. -/
theorem IsQuasiregularMap.innerDistortion_eq_max_one_essSup [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsQuasiregularMap oM oN f) (hDf : HasWeakMFDerivMap I J f Df) :
    oM.innerDistortion oN f = max 1 (essSup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (Df x).toLinearMap)) (riemannianVolume I M)) := by
  rw [innerDistortion, ite_eq_left hf]
  exact Manifold.weakMFDerivDistortion_eq_max_one_essSup hf.isSobolevMap hDf

/-- Test any extended bound on the inner distortion of a quasiregular map using a given weak
differential. -/
theorem IsQuasiregularMap.innerDistortion_le_iff (hf : IsQuasiregularMap oM oN f)
    (hDf : HasWeakMFDerivMap I J f Df) {C : ℝ≥0∞} :
    oM.innerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      ENNReal.ofReal ((oM.orientationAt x).innerDistortion (oN.orientationAt (f x))
        (Df x).toLinearMap) ≤ C := by
  rw [innerDistortion, ite_eq_left hf]
  exact Manifold.weakMFDerivDistortion_le_iff hf.isSobolevMap hDf

/-- A quasiregular map has inner distortion at most `K` exactly when `1 ≤ K` and
`J(Df) ≤ K ℓ(Df)ⁿ` almost everywhere, where `ℓ` is the minimal stretch. -/
theorem IsQuasiregularMap.innerDistortion_le_ofReal_iff (hf : IsQuasiregularMap oM oN f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.innerDistortion oN f ≤ ENNReal.ofReal K ↔ 1 ≤ K ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap ≤
        K * (Df x).toLinearMap.minimalStretch ^ n := by
  rw [hf.innerDistortion_le_iff hDf, ENNReal.one_le_ofReal]
  refine and_congr_right fun hK ↦ eventually_congr (Eventually.of_forall fun x ↦ ?_)
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  exact (ENNReal.ofReal_le_ofReal_iff hK0).trans
    ((oM.orientationAt x).innerDistortion_le_iff (oN.orientationAt (f x)) hK0)

/-! ### Comparison with the outer distortion -/

/-- **The inner distortion of a quasiregular map is at most the `(n - 1)`-st power of its outer
distortion.** Quasiregularity is needed only for `n = 1`, where the right side is one and `t ↦ |t|`
on the real line has infinite inner distortion. -/
theorem IsQuasiregularMap.innerDistortion_le_outerDistortion_pow (hf : IsQuasiregularMap oM oN f) :
    oM.innerDistortion oN f ≤ oM.outerDistortion oN f ^ (n - 1) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  refine (hf.innerDistortion_le_iff hDf).mpr ⟨one_le_pow₀ one_le_outerDistortion, ?_⟩
  filter_upwards [((outerDistortion_le_iff hf.isSobolevMap hDf).mp le_rfl).2] with x hx
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  exact (Orientation.ofReal_innerDistortion_le_outerDistortion_pow _ _ _).trans
    (pow_le_pow_left hx _)

/-- **The outer distortion of a quasiregular map is at most the `(n - 1)`-st power of its inner
distortion.** Quasiregularity is needed only for `n = 1`, where the right side is one and `t ↦ |t|`
on the real line has infinite outer distortion. -/
theorem IsQuasiregularMap.outerDistortion_le_innerDistortion_pow (hf : IsQuasiregularMap oM oN f) :
    oM.outerDistortion oN f ≤ oM.innerDistortion oN f ^ (n - 1) := by
  obtain ⟨Df, hDf⟩ := hf.exists_hasWeakMFDerivMap
  obtain ⟨K, hK⟩ := isQuasiregularMap_iff.mp hf
  refine (outerDistortion_le_iff hf.isSobolevMap hDf).mpr ⟨one_le_pow₀ one_le_innerDistortion, ?_⟩
  filter_upwards [((hf.innerDistortion_le_iff hDf).mp le_rfl).2, hK.ae_orientedJacobian_nonneg hDf,
    hK.ae_eq_zero_of_orientedJacobian_eq_zero hDf] with x hx hJ h0
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace (f x)
  rcases hJ.eq_or_lt' with hJ | hJ
  · rw [h0 hJ]
    exact (Orientation.outerDistortion_zero _ _ (NeZero.pos n)).trans_le zero_le
  · refine (Orientation.outerDistortion_le_ofReal_innerDistortion_pow _ _ hJ).trans ?_
    rw [ENNReal.ofReal_pow (Orientation.innerDistortion_nonneg _ _ _)]
    exact pow_le_pow_left hx _

/-- The maximal distortion of a quasiregular map is at most the `(n - 1)`-st power of its outer
distortion. -/
theorem IsQuasiregularMap.maximalDistortion_le_outerDistortion_pow
    (hf : IsQuasiregularMap oM oN f) :
    oM.maximalDistortion oN f ≤ oM.outerDistortion oN f ^ (n - 1) := by
  refine max_le ?_ hf.innerDistortion_le_outerDistortion_pow
  rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
  · simpa [hn] using hf.outerDistortion_le_innerDistortion_pow
  · exact le_self_pow₀ one_le_outerDistortion hn.ne'

/-! ### Finiteness -/

/-- A map is quasiregular exactly when its inner distortion is finite. -/
theorem isQuasiregularMap_iff_innerDistortion_lt_top :
    IsQuasiregularMap oM oN f ↔ oM.innerDistortion oN f < ⊤ := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · exact hf.innerDistortion_le_outerDistortion_pow.trans_lt
      (ENNReal.pow_lt_top (isQuasiregularMap_iff_outerDistortion_lt_top.mp hf))
  · by_contra hf
    exact h.ne (innerDistortion_eq_top_of_not_isQuasiregularMap hf)

/-- **Quasiregular maps are the maps of finite maximal distortion.** -/
theorem isQuasiregularMap_iff_maximalDistortion_lt_top :
    IsQuasiregularMap oM oN f ↔ oM.maximalDistortion oN f < ⊤ := by
  rw [maximalDistortion_def, max_lt_iff, ← isQuasiregularMap_iff_outerDistortion_lt_top,
    ← isQuasiregularMap_iff_innerDistortion_lt_top, and_self_iff]

/-- A map with maximal distortion at most `K` is `K`-quasiregular. -/
theorem isKQuasiregularMap_of_maximalDistortion_le
    (h : oM.maximalDistortion oN f ≤ ENNReal.ofReal K) : IsKQuasiregularMap oM oN K f :=
  isKQuasiregularMap_iff_outerDistortion_le_ofReal.mpr
    (outerDistortion_le_maximalDistortion.trans h)

/-- A `K`-quasiregular map has maximal distortion at most `Kⁿ⁻¹`. -/
theorem IsKQuasiregularMap.maximalDistortion_le (hf : IsKQuasiregularMap oM oN K f) :
    oM.maximalDistortion oN f ≤ ENNReal.ofReal (K ^ (n - 1)) := by
  rw [ENNReal.ofReal_pow (zero_le_one.trans hf.one_le)]
  exact hf.isQuasiregularMap.maximalDistortion_le_outerDistortion_pow.trans
    (pow_le_pow_left (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf) _)

/-- The inner distortion of a quasiregular map is the least `K ≥ 1` with `J(Df) ≤ K ℓ(Df)ⁿ` almost
everywhere, where `ℓ` is the minimal stretch. -/
theorem IsQuasiregularMap.isLeast_innerDistortion (hf : IsQuasiregularMap oM oN f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    IsLeast {K : ℝ | 1 ≤ K ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).orientedJacobian (oN.orientationAt (f x)) (Df x).toLinearMap ≤
        K * (Df x).toLinearMap.minimalStretch ^ n} (oM.innerDistortion oN f).toReal := by
  have htop := (isQuasiregularMap_iff_innerDistortion_lt_top.mp hf).ne
  refine ⟨(hf.innerDistortion_le_ofReal_iff hDf).mp (ENNReal.ofReal_toReal htop).ge, fun K hK ↦ ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le htop (zero_le_one.trans hK.1)).mp
    ((hf.innerDistortion_le_ofReal_iff hDf).mpr hK)

/-! ### Distortion one -/

/-- In dimension one every quasiregular map has maximal distortion one. -/
theorem IsQuasiregularMap.maximalDistortion_eq_one_of_fin_one
    {oM : Manifold.Orientation I M (Fin 1)} {oN : Manifold.Orientation J N (Fin 1)}
    (hf : IsQuasiregularMap oM oN f) : oM.maximalDistortion oN f = 1 :=
  le_antisymm (by simpa using hf.maximalDistortion_le_outerDistortion_pow) one_le_maximalDistortion

namespace Manifold.Orientation

/-- The inner distortion is one exactly when the outer distortion is one. -/
theorem innerDistortion_eq_one_iff_outerDistortion_eq_one :
    oM.innerDistortion oN f = 1 ↔ oM.outerDistortion oN f = 1 := by
  constructor <;> intro h
  · have hf : IsQuasiregularMap oM oN f :=
      isQuasiregularMap_iff_innerDistortion_lt_top.mpr (h ▸ ENNReal.one_lt_top)
    exact le_antisymm (by simpa [h] using hf.outerDistortion_le_innerDistortion_pow)
      one_le_outerDistortion
  · have hf : IsQuasiregularMap oM oN f :=
      isQuasiregularMap_iff_outerDistortion_lt_top.mpr (h ▸ ENNReal.one_lt_top)
    exact le_antisymm (by simpa [h] using hf.innerDistortion_le_outerDistortion_pow)
      one_le_innerDistortion

/-- The maximal distortion is one exactly when the outer distortion is one. -/
theorem maximalDistortion_eq_one_iff_outerDistortion_eq_one :
    oM.maximalDistortion oN f = 1 ↔ oM.outerDistortion oN f = 1 := by
  refine ⟨fun h ↦ le_antisymm (h ▸ outerDistortion_le_maximalDistortion) one_le_outerDistortion,
    fun h ↦ ?_⟩
  rw [maximalDistortion_def, h, innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr h, max_self]

@[simp]
theorem innerDistortion_const (c : N) : oM.innerDistortion oN (fun _ ↦ c) = 1 :=
  innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_const c)

@[simp]
theorem maximalDistortion_const (c : N) : oM.maximalDistortion oN (fun _ ↦ c) = 1 :=
  maximalDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_const c)

@[simp]
theorem innerDistortion_id (oM : Manifold.Orientation I M (Fin n)) :
    oM.innerDistortion oM id = 1 :=
  innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_id oM)

@[simp]
theorem maximalDistortion_id (oM : Manifold.Orientation I M (Fin n)) :
    oM.maximalDistortion oM id = 1 :=
  maximalDistortion_eq_one_iff_outerDistortion_eq_one.mpr (outerDistortion_id oM)

@[simp]
theorem innerDistortion_of_isEmpty [IsEmpty M] : oM.innerDistortion oN f = 1 :=
  innerDistortion_eq_one_iff_outerDistortion_eq_one.mpr outerDistortion_of_isEmpty

@[simp]
theorem maximalDistortion_of_isEmpty [IsEmpty M] : oM.maximalDistortion oN f = 1 :=
  maximalDistortion_eq_one_iff_outerDistortion_eq_one.mpr outerDistortion_of_isEmpty

end Manifold.Orientation

end TauCeti
