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

The outer distortion of a continuous Sobolev map of exponent `n` is the essential supremum
of the pointwise outer distortion of its weak differential, raised to at least one. We use
the chartwise almost-everywhere filter so no choice of measurable structure on the manifold
is needed. For a continuous source metric, `TauCeti.Manifold.Orientation.outerDistortion_eq_essSup`
gives the formula for Riemannian volume.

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
  [(volume : Measure E).IsAddHaarMeasure] [I.Boundaryless] [J.Boundaryless]
  [SecondCountableTopology M]

/-- Outer distortion of a map, with value infinity outside the continuous Sobolev class
and a lower bound of one even on the empty manifold. -/
def Manifold.Orientation.outerDistortion (oM : Manifold.Orientation I M (Fin n))
    (oN : Manifold.Orientation J N (Fin n)) (f : M → N) : ℝ≥0∞ :=
  open Classical in
  if hf : IsSobolevMap I J n f then
    max 1 (limsup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x))
        (hf.exists_hasWeakMFDerivMap.choose x).toLinearMap) (Manifold.ae I M))
  else ⊤

namespace Manifold.Orientation

theorem outerDistortion_of_not_isSobolevMap (hf : ¬ IsSobolevMap I J n f) :
    oM.outerDistortion oN f = ⊤ := by
  rw [outerDistortion, dite_eq_right hf]

/-- Any weak differential computes the same essential supremum. -/
theorem outerDistortion_eq_limsup (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f = max 1 (limsup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (Manifold.ae I M)) := by
  rw [outerDistortion, dite_eq_left hf]
  apply congrArg (max 1)
  apply limsup_congr
  filter_upwards [hf.exists_hasWeakMFDerivMap.choose_spec.ae_eq hf.continuous hDf] with x hx
  rw [hx]

/-- The outer distortion in terms of essential supremum for Riemannian volume. -/
theorem outerDistortion_eq_essSup [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hf : IsSobolevMap I J n f) (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f = max 1 (essSup (fun x ↦
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap)
        (riemannianVolume I M)) := by
  rw [outerDistortion_eq_limsup hf hDf, essSup, ae_riemannianVolume]

theorem one_le_outerDistortion : 1 ≤ oM.outerDistortion oN f := by
  unfold outerDistortion
  split
  · exact le_max_left _ _
  · exact le_top

/-- Test any extended bound on the outer distortion using a given weak differential. -/
theorem outerDistortion_le_iff {C : ℝ≥0∞} (hf : IsSobolevMap I J n f)
    (hDf : HasWeakMFDerivMap I J f Df) :
    oM.outerDistortion oN f ≤ C ↔ 1 ≤ C ∧ ∀ᶠ x in Manifold.ae I M,
      letI := oM.fact_finrank_tangentSpace x
      letI := oN.fact_finrank_tangentSpace (f x)
      (oM.orientationAt x).outerDistortion (oN.orientationAt (f x)) (Df x).toLinearMap ≤ C := by
  rw [outerDistortion_eq_limsup hf hDf, max_le_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ limsup_le_of_le (h := h)⟩
  exact (ENNReal.eventually_le_limsup _).mono fun _ hx ↦ hx.trans h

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
    contMDiff_id.hasWeakMFDerivMap_mfderiv).mpr ⟨le_rfl, Eventually.of_forall fun x ↦ ?_⟩
  simp only [mfderiv_id, id_eq, ContinuousLinearMap.coe_id, _root_.Orientation.outerDistortion_id,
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
theorem isKQuasiregularMap_iff_outerDistortion_le_ofReal (hn : 0 < n) :
    IsKQuasiregularMap oM oN K f ↔ oM.outerDistortion oN f ≤ ENNReal.ofReal K := by
  by_cases hs : IsSobolevMap I J n f
  · obtain ⟨Df, hDf⟩ := hs.exists_hasWeakMFDerivMap
    rw [isKQuasiregularMap_iff_ae_outerDistortion_le hn hDf,
      Manifold.Orientation.outerDistortion_le_iff hs hDf, ENNReal.one_le_ofReal,
      and_iff_right hs]
  · rw [Manifold.Orientation.outerDistortion_of_not_isSobolevMap hs]
    exact iff_of_false (fun hf ↦ hs hf.isSobolevMap) (not_le.mpr ENNReal.ofReal_lt_top)

/-- A finite outer distortion is itself an admissible bound and is the least one. -/
theorem isLeast_setOf_isKQuasiregularMap (hn : 0 < n) (h : oM.outerDistortion oN f < ⊤) :
    IsLeast {K : ℝ | IsKQuasiregularMap oM oN K f} (oM.outerDistortion oN f).toReal := by
  refine ⟨(isKQuasiregularMap_iff_outerDistortion_le_ofReal hn).mpr ?_, fun K hK ↦ ?_⟩
  · rw [ENNReal.ofReal_toReal h.ne]
  · have hf : IsKQuasiregularMap oM oN K f := hK
    exact (ENNReal.le_ofReal_iff_toReal_le h.ne (zero_le_one.trans hf.one_le)).mp
      ((isKQuasiregularMap_iff_outerDistortion_le_ofReal hn).mp hf)

/-- Quasiregularity is equivalent to finiteness of the outer distortion. -/
theorem isQuasiregularMap_iff_outerDistortion_lt_top (hn : 0 < n) :
    IsQuasiregularMap oM oN f ↔ oM.outerDistortion oN f < ⊤ := by
  rw [isQuasiregularMap_iff]
  constructor
  · rintro ⟨_, hf⟩
    exact ((isKQuasiregularMap_iff_outerDistortion_le_ofReal hn).mp hf).trans_lt
      ENNReal.ofReal_lt_top
  · exact fun h ↦ ⟨_, (isLeast_setOf_isKQuasiregularMap hn h).1⟩

end TauCeti
