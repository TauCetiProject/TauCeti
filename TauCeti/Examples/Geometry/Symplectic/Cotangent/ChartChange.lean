/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-!
# Example: a change of base chart acts on covectors by the inverse transpose

A change of base charts `φ` acts on the coordinates of the cotangent bundle by
`(q, p) ↦ (φ q, p ∘ (dφ_q)⁻¹)` (`TauCeti.CotangentBundle.extChartAt_extChartAt_symm`). This file
tests that formula on the simplest atlas in which it is not the identity.

`TwoChartLine` is the real line with an atlas of two global charts, the identity `q ↦ q` and the
dilation `q ↦ 2 q`; the preferred chart is the identity at the points `x ≤ 0` and the dilation at
the points `x > 0`. The transitions of this atlas are linear, so it is a smooth manifold.

* **The inverse transpose.** From the preferred chart of the cotangent bundle at a covector over a
  point `x₀ ≤ 0` to the one at a covector over a point `x₁ > 0`, the base chart changes by
  `φ(q) = 2 q`, and a covector `p` at `q` is sent to the covector `p / 2` at `2 q`
  (`extChartAt_extChartAt_symm_eq`): covectors are transformed by the inverse transpose of
  `dφ = 2`.
* **The pairing.** The covector `p / 2` is the only covector `p'` with `p'(2 v) = p(v)` for every
  `v` (`forall_apply_two_mul_eq_iff`), as the general pairing identity
  `TauCeti.CotangentBundle.extChartAt_extChartAt_symm_snd_apply_fderivWithin` requires. Pushing a
  nonzero covector forward by `dφ`, to `2 p`, does not preserve the pairing
  (`not_forall_two_smul_apply_two_mul_eq`).

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11 (the transformation law of covector components).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentChartChange

/-- The real line, carrying the atlas with the two global charts `q ↦ q` and `q ↦ 2 q`. -/
def TwoChartLine : Type := ℝ

instance : TopologicalSpace TwoChartLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart `q ↦ q` of `TwoChartLine`. -/
def idChart : OpenPartialHomeomorph TwoChartLine ℝ := OpenPartialHomeomorph.refl ℝ

/-- The dilation chart `q ↦ 2 q` of `TwoChartLine`. -/
def dilationChart : OpenPartialHomeomorph TwoChartLine ℝ :=
  (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph

open Classical in
/-- The atlas of `TwoChartLine` consists of the identity chart and the dilation chart. The
preferred chart is the identity chart at the points `x ≤ 0` and the dilation chart at the points
`x > 0`. -/
instance : ChartedSpace ℝ TwoChartLine where
  atlas := {idChart, dilationChart}
  chartAt x := if idChart x ≤ 0 then idChart else dilationChart
  mem_chart_source x := by split_ifs <;> exact mem_univ _
  chart_mem_atlas x := by split_ifs <;> simp

/-- The atlas of `TwoChartLine`. -/
theorem atlas_eq : atlas ℝ TwoChartLine = {idChart, dilationChart} :=
  rfl

/-- The preferred chart of `TwoChartLine` at `x`. -/
theorem chartAt_eq (x : TwoChartLine) :
    chartAt ℝ x = if idChart x ≤ 0 then idChart else dilationChart :=
  rfl

/-- The identity chart undoes its inverse. -/
@[simp]
theorem idChart_apply_symm_apply (y : ℝ) : idChart (idChart.symm y) = y :=
  (rfl)

/-- The dilation chart is twice the identity chart. -/
@[simp]
theorem dilationChart_apply (x : TwoChartLine) : dilationChart x = 2 * idChart x :=
  (rfl)

/-- The inverse of the dilation chart halves before reading the point in the identity chart. -/
@[simp]
theorem dilationChart_symm_apply (y : ℝ) : dilationChart.symm y = idChart.symm (2⁻¹ * y) :=
  (rfl)

/-- Every chart of the atlas is a constant multiple of the identity chart. -/
private theorem exists_eq_mul_of_mem_atlas {e : OpenPartialHomeomorph TwoChartLine ℝ}
    (he : e ∈ atlas ℝ TwoChartLine) :
    ∃ c : ℝ, (∀ x, e x = c * idChart x) ∧ ∀ y, e.symm y = idChart.symm (c⁻¹ * y) := by
  rw [atlas_eq, mem_insert_iff, mem_singleton_iff] at he
  rcases he with rfl | rfl
  · exact ⟨1, fun x ↦ (one_mul _).symm, fun y ↦ by rw [inv_one, one_mul]⟩
  · exact ⟨2, dilationChart_apply, dilationChart_symm_apply⟩

/-- The transitions of the atlas of `TwoChartLine` are linear, hence smooth. -/
instance : IsManifold 𝓘(ℝ) ∞ TwoChartLine := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_mem_atlas he
  obtain ⟨c', hc', -⟩ := exists_eq_mul_of_mem_atlas he'
  have h : (𝓘(ℝ) ∘ (e.symm ≫ₕ e') ∘ 𝓘(ℝ).symm) = fun y ↦ c' * (c⁻¹ * y) := by
    ext y
    simp [hc, hc']
  rw [h]
  exact (contDiff_const.mul (contDiff_const.mul contDiff_id)).contDiffOn

/-- At the points `x ≤ 0` the extended chart is the identity chart. -/
theorem extChartAt_eq_idChart {x : TwoChartLine} (hx : idChart x ≤ 0) :
    extChartAt 𝓘(ℝ) x = idChart.toPartialEquiv := by
  simp only [extChartAt, chartAt_eq, hx, ↓reduceIte, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

/-- At the points `x > 0` the extended chart is the dilation chart. -/
theorem extChartAt_eq_dilationChart {x : TwoChartLine} (hx : 0 < idChart x) :
    extChartAt 𝓘(ℝ) x = dilationChart.toPartialEquiv := by
  simp only [extChartAt, chartAt_eq, hx.not_ge, ↓reduceIte, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]

/-- **The change of base chart `φ(q) = 2 q` acts on covectors by the inverse transpose.** From the
preferred chart of `T*TwoChartLine` at a covector over a point `x₀ ≤ 0`, where the base chart is
the identity, to the one at a covector over a point `x₁ > 0`, where it is the dilation, the
coordinates `(q, p)` become `(2 q, p / 2)`. -/
theorem extChartAt_extChartAt_symm_eq (z₀ z₁ : CotangentBundle 𝓘(ℝ) TwoChartLine)
    (h₀ : idChart z₀.proj ≤ 0) (h₁ : 0 < idChart z₁.proj) (q : ℝ) (p : ℝ →L[ℝ] ℝ) :
    extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z₁
        ((extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) z₀).symm (q, p)) = (2 * q, (2 : ℝ)⁻¹ • p) := by
  have hq : q ∈ (extChartAt 𝓘(ℝ) z₀.proj).target := by
    rw [extChartAt_eq_idChart h₀]
    exact mem_univ q
  have hq₁ : (extChartAt 𝓘(ℝ) z₀.proj).symm q ∈ (extChartAt 𝓘(ℝ) z₁.proj).source := by
    rw [extChartAt_eq_dilationChart h₁]
    exact mem_univ _
  rw [CotangentBundle.extChartAt_extChartAt_symm z₀ z₁ p hq hq₁, extChartAt_eq_idChart h₀,
    extChartAt_eq_dilationChart h₁]
  -- The inverse change of base charts is the linear map `y ↦ y / 2`.
  have hφ : (idChart.toPartialEquiv ∘ dilationChart.toPartialEquiv.symm : ℝ → ℝ) =
      ⇑((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
    ext y
    simp [dilationChart_symm_apply]
  rw [hφ, modelWithCornersSelf_coe, range_id, fderivWithin_univ, ContinuousLinearMap.fderiv]
  ext
  · simp [dilationChart_apply]
  · simp

/-- **The pairing determines the transformed covector.** A covector `p'` pairs with `2 v` as `p`
pairs with `v`, for every `v`, exactly when `p' = p / 2`. -/
theorem forall_apply_two_mul_eq_iff (p p' : ℝ →L[ℝ] ℝ) :
    (∀ v, p' (2 * v) = p v) ↔ p' = (2 : ℝ)⁻¹ • p := by
  -- Both directions reduce to: halving undoes doubling the argument.
  have key (q : ℝ →L[ℝ] ℝ) (v : ℝ) : (2 : ℝ)⁻¹ • q (2 * v) = q v := by
    rw [← smul_eq_mul, map_smul, inv_smul_smul₀ two_ne_zero]
  refine ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ ?_, fun h v ↦ ?_⟩
  · rw [smul_apply, ← h, key]
  · rw [h, smul_apply, key]

/-- **Pushing covectors forward is wrong.** Pushing a nonzero covector `p` forward by `dφ = 2`,
to `2 p`, does not preserve the pairing with the pushed-forward vectors `2 v`. -/
theorem not_forall_two_smul_apply_two_mul_eq {p : ℝ →L[ℝ] ℝ} (hp : p ≠ 0) :
    ¬ ∀ v, ((2 : ℝ) • p) (2 * v) = p v := by
  rw [forall_apply_two_mul_eq_iff]
  intro h
  refine hp (ContinuousLinearMap.ext_ring ?_)
  have h₁ := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h
  simp only [smul_apply, smul_eq_mul] at h₁
  rw [zero_apply]
  linarith

end TauCeti.Examples.CotangentChartChange
