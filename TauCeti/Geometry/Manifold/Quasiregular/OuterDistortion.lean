/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quasiregular.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
public import Mathlib.MeasureTheory.Function.EssSup
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison

/-!
# Outer distortion and the least quasiregularity constant

The outer distortion of a continuous Sobolev map of exponent `n ≥ 1` is the essential supremum
of the pointwise outer distortion of its weak differential, raised to at least one. We use
the chartwise almost-everywhere filter so no choice of measurable structure on the manifold
is needed. For a Lindelöf source with a continuous metric,
`TauCeti.Manifold.Orientation.outerDistortion_eq_max_one_essSup`
gives the formula for Riemannian volume.

The construction is shared: `TauCeti.Manifold.weakMFDerivDistortion` takes the essential supremum
of any pointwise quantity of the weak differential in the same way, and the inner and
Hilbert–Schmidt distortions of a map are also defined through it.

In positive dimension `TauCeti.isKQuasiregularMap_iff_outerDistortion_le_ofReal` characterizes
all admissible real constants, including when there are none. Thus a finite outer distortion
is attained, as in O. Martio, S. Rickman and J. Väisälä, *Definitions for quasiregular
mappings*, §2.20, p. 14.
-/

public noncomputable section

open Bundle MeasureTheory Filter TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ} {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

variable (I J n) in
/-- The distortion of a map `f` measured by a pointwise quantity `q x A` of linear maps
`A : T_x M → T_{f x} N`. For a continuous Sobolev map of exponent `n` with a weak differential
`Df`, it is the maximum of one and the essential supremum of `q x (Df x)` over
`Manifold.ae I M`; on a model space with an additive Haar volume every choice of weak
differential gives the same value
(`TauCeti.Manifold.weakMFDerivDistortion_eq_max_one_limsup`). Outside this Sobolev class or in
the absence of a weak differential the value is infinity.

The outer, inner and Hilbert–Schmidt distortions of a map are all of this form. -/
def Manifold.weakMFDerivDistortion (f : M → N)
    (q : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞) : ℝ≥0∞ :=
  open Classical in
  if hf : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df then
    max 1 (limsup (fun x ↦ q x (hf.2.choose x).toLinearMap) (Manifold.ae I M))
  else ⊤

namespace Manifold

variable {q : ∀ x, (TangentSpace I x →ₗ[ℝ] TangentSpace J (f x)) → ℝ≥0∞}

/-- The distortion is infinite unless the map is Sobolev and admits a weak differential. -/
theorem weakMFDerivDistortion_eq_top
    (h : ¬ (IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df)) :
    weakMFDerivDistortion I J n f q = ⊤ := by
  rw [weakMFDerivDistortion, dite_eq_right h]

/-- The distortion of a map that is not Sobolev is infinite. -/
theorem weakMFDerivDistortion_eq_top_of_not_isSobolevMap (hf : ¬ IsSobolevMap I J n f) :
    weakMFDerivDistortion I J n f q = ⊤ :=
  weakMFDerivDistortion_eq_top fun h ↦ hf h.1

@[simp]
theorem one_le_weakMFDerivDistortion : 1 ≤ weakMFDerivDistortion I J n f q := by
  unfold weakMFDerivDistortion
  split
  · exact le_max_left _ _
  · exact le_top

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold J 1 N]
  [(volume : Measure E).IsAddHaarMeasure]

/-- Any weak differential computes the same essential supremum. -/
theorem weakMFDerivDistortion_eq_max_one_limsup (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    weakMFDerivDistortion I J n f q =
      max 1 (limsup (fun x ↦ q x (Df x).toLinearMap) (Manifold.ae I M)) := by
  have h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df := ⟨hf, Df, hDf⟩
  rw [weakMFDerivDistortion, dite_eq_left h]
  apply congrArg (max 1)
  apply limsup_congr
  filter_upwards [h.2.choose_spec.ae_eq hf.continuous hDf] with x hx
  rw [hx]

/-- The distortion in terms of the essential supremum for the Riemannian volume. -/
theorem weakMFDerivDistortion_eq_max_one_essSup [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsSobolevMap I J n f) (hDf : HasWeakMFDerivMap I J f Df) :
    weakMFDerivDistortion I J n f q =
      max 1 (essSup (fun x ↦ q x (Df x).toLinearMap) (riemannianVolume I M)) := by
  rw [weakMFDerivDistortion_eq_max_one_limsup hf hDf, essSup, ae_riemannianVolume]

/-- Test any extended bound on the distortion using a given weak differential. -/
theorem weakMFDerivDistortion_le_iff {C : ℝ≥0∞} (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    weakMFDerivDistortion I J n f q ≤ C ↔
      1 ≤ C ∧ ∀ᶠ x in Manifold.ae I M, q x (Df x).toLinearMap ≤ C := by
  rw [weakMFDerivDistortion_eq_max_one_limsup hf hDf, max_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ limsup_le_of_le (h := h)⟩
  exact (ENNReal.eventually_le_limsup _).mono fun _ hx ↦ hx.trans h

end Manifold

variable [FiniteDimensional ℝ E] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [IsManifold J 1 N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {oM : Manifold.Orientation I M (Fin n)} {oN : Manifold.Orientation J N (Fin n)} {K : ℝ}

/-- For a continuous Sobolev map of exponent `n ≥ 1` with a weak differential `Df`, the outer
distortion is the maximum of one and the essential supremum of the pointwise outer distortion
of `Df x` over `Manifold.ae I M`. The additive Haar model volume on `E` ensures that
every choice of weak differential gives the same value.

Outside this Sobolev class or in the absence of a weak differential the value is infinity.
The lower bound of one applies even on the empty manifold. -/
def Manifold.Orientation.outerDistortion [_hn : NeZero n]
    [_haar : (volume : Measure E).IsAddHaarMeasure]
    (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (f : M → N) : ℝ≥0∞ :=
  Manifold.weakMFDerivDistortion I J n f fun x A ↦
    letI := oM.fact_finrank_tangentSpace x
    letI := oN.fact_finrank_tangentSpace (f x)
    (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) A

variable [NeZero n] [(volume : Measure E).IsAddHaarMeasure]

namespace Manifold.Orientation

/-- The outer distortion is the distortion measured by the pointwise outer distortion. -/
theorem outerDistortion_def :
    oM.outerDistortion oN f = weakMFDerivDistortion I J n f fun x A ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) A :=
  (rfl)

/-- Outer distortion is infinite unless the map is Sobolev and admits a weak differential. -/
theorem outerDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap
    (h : ¬ (IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df)) :
    oM.outerDistortion oN f = ⊤ :=
  weakMFDerivDistortion_eq_top h

/-- The outer distortion of a map that is not Sobolev is infinite. -/
theorem outerDistortion_eq_top_of_not_isSobolevMap (hf : ¬ IsSobolevMap I J n f) :
    oM.outerDistortion oN f = ⊤ :=
  weakMFDerivDistortion_eq_top_of_not_isSobolevMap hf

@[simp]
theorem one_le_outerDistortion : 1 ≤ oM.outerDistortion oN f :=
  one_le_weakMFDerivDistortion

/-- Any weak differential computes the same essential supremum. -/
theorem outerDistortion_eq_max_one_limsup (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f = max 1 (limsup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (Manifold.ae I M)) :=
  weakMFDerivDistortion_eq_max_one_limsup hf hDf

/-- The outer distortion in terms of essential supremum for Riemannian volume. -/
theorem outerDistortion_eq_max_one_essSup [LindelofSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsSobolevMap I J n f) (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f = max 1 (essSup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (riemannianVolume I M)) :=
  weakMFDerivDistortion_eq_max_one_essSup hf hDf

/-- Test any extended bound on the outer distortion using a given weak differential. -/
theorem outerDistortion_le_iff {C : ℝ≥0∞} (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap ≤ C :=
  weakMFDerivDistortion_le_iff hf hDf

/-- Reversing the orientations of both manifolds does not change the outer distortion. -/
@[simp]
theorem outerDistortion_neg_neg :
    (-oM).outerDistortion (-oN) f = oM.outerDistortion oN f := by
  simp only [outerDistortion, orientationAt_neg, _root_.Orientation.outerDistortion_neg_neg]

@[simp]
theorem outerDistortion_const (c : N) : oM.outerDistortion oN (fun _ ↦ c) = 1 := by
  apply le_antisymm _ one_le_outerDistortion
  refine (outerDistortion_le_iff (isSobolevMap_const c)
    contMDiff_const.hasWeakMFDerivMap_mfderiv).mpr ⟨le_rfl, Eventually.of_forall fun x ↦ ?_⟩
  let := oM.fact_finrank_tangentSpace x
  let := oN.fact_finrank_tangentSpace c
  rw [mfderiv_const, _root_.Orientation.outerDistortion_le_one_iff]
  exact Or.inl (by simp)

@[simp]
theorem outerDistortion_id (oM : Manifold.Orientation I M (Fin n)) :
    oM.outerDistortion oM id = 1 := by
  apply le_antisymm _ one_le_outerDistortion
  refine (outerDistortion_le_iff isSobolevMap_id
    hasWeakMFDerivMap_id).mpr ⟨le_rfl, Eventually.of_forall fun x ↦ ?_⟩
  simp only [id_eq, ContinuousLinearMap.coe_id, _root_.Orientation.outerDistortion_id,
    le_refl]

@[simp]
theorem outerDistortion_of_isEmpty [IsEmpty M] : oM.outerDistortion oN f = 1 := by
  have hf : ContMDiff I J 1 f := isEmptyElim
  exact le_antisymm ((outerDistortion_le_iff hf.isSobolevMap
    hf.hasWeakMFDerivMap_mfderiv).mpr ⟨le_rfl, Eventually.of_forall isEmptyElim⟩)
    one_le_outerDistortion

end Manifold.Orientation

/-- In positive dimension the admissible real bounds are exactly those dominating the
outer distortion. Its lower bound of one already enforces `1 ≤ K`. -/
theorem isKQuasiregularMap_iff_outerDistortion_le_ofReal :
    IsKQuasiregularMap oM oN K f ↔ oM.outerDistortion oN f ≤ ENNReal.ofReal K := by
  by_cases h : IsSobolevMap I J n f ∧ ∃ Df, HasWeakMFDerivMap I J f Df
  · obtain ⟨hs, Df, hDf⟩ := h
    rw [isKQuasiregularMap_iff_ae_outerDistortion_le hDf,
      Manifold.Orientation.outerDistortion_le_iff hs hDf, ENNReal.one_le_ofReal,
      and_iff_right hs]
  · rw [Manifold.Orientation.outerDistortion_eq_top_of_not_isSobolevMap_and_exists_hasWeakMFDerivMap
      h]
    exact iff_of_false (fun hf ↦ h ⟨hf.isSobolevMap, hf.exists_hasWeakMFDerivMap⟩)
      (not_le.mpr ENNReal.ofReal_lt_top)

/-- When `0 < n`, a finite outer distortion is the least admissible bound. -/
theorem isLeast_setOf_isKQuasiregularMap (h : oM.outerDistortion oN f < ⊤) :
    IsLeast {K : ℝ | IsKQuasiregularMap oM oN K f} (oM.outerDistortion oN f).toReal := by
  refine ⟨isKQuasiregularMap_iff_outerDistortion_le_ofReal.mpr ?_, fun K hK ↦ ?_⟩
  · rw [ENNReal.ofReal_toReal h.ne]
  · have hf : IsKQuasiregularMap oM oN K f := hK
    exact (ENNReal.le_ofReal_iff_toReal_le h.ne (zero_le_one.trans hf.one_le)).mp
      (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf)

/-- When `0 < n`, quasiregularity is equivalent to finiteness of the outer distortion. -/
theorem isQuasiregularMap_iff_outerDistortion_lt_top :
    IsQuasiregularMap oM oN f ↔ oM.outerDistortion oN f < ⊤ := by
  rw [isQuasiregularMap_iff]
  constructor
  · rintro ⟨_, hf⟩
    exact (isKQuasiregularMap_iff_outerDistortion_le_ofReal.mp hf).trans_lt
      ENNReal.ofReal_lt_top
  · exact fun h ↦ ⟨_, (isLeast_setOf_isKQuasiregularMap h).1⟩

end TauCeti
