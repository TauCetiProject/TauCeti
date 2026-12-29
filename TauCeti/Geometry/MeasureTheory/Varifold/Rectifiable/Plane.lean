/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Grassmannian
public import TauCeti.Geometry.MeasureTheory.Varifold.BlowUp
public import TauCeti.Geometry.MeasureTheory.Varifold.Rectifiable.Varifold

/-!
# The varifold of a plane

Let `E` be a finite-dimensional real inner product space and `T ∈ G(E, k)` a `k`-plane. The
varifold `v(T, 1)` of `T` with multiplicity one (`Euclidean.rectifiableVarifold` of the range of
`T`) has weight `μHE[k]⌞T` and plane `T` at almost every point. These varifolds `θ v(T, 1)`, with
`θ ∈ (0, ∞)`, are the models for tangent spaces with multiplicity of varifolds.

## Main results

* `Euclidean.weight_rectifiableVarifold_range`, `Euclidean.weight_smul_rectifiableVarifold_range`:
  the weight of `θ v(T, 1)` is `θ μHE[k]⌞T`.
* `Euclidean.ae_snd_eq_rectifiableVarifold_range`: almost every plane of `v(T, 1)` is `T`.
* `Euclidean.blowUp_rectifiableVarifold_range`: at a point of `T`, `v(T, 1)` is its own dilation.
* `Euclidean.smul_rectifiableVarifold_range_ne_zero` and
  `Euclidean.smul_rectifiableVarifold_range_inj`: for `θ ≠ 0`, `θ v(T, 1)` is not zero, and it
  determines `T` and `θ`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

open MeasureTheory Set TopologicalSpace TauCeti Module
open scoped ENNReal NNReal

namespace Euclidean

open grassmannian (countablyRectifiable_range nullMeasurableSet_range isTangentPlaneField_range)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {x : E}
  {T T₁ T₂ : grassmannian ℝ E k} {θ θ₁ θ₂ : ℝ≥0}

/-- The weight of the varifold `v(T, 1)` of a `k`-plane `T` on `W` is `μHE[k]⌞(T ∩ W)`. -/
@[simp]
theorem weight_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    weight (rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1) =
      μHE[k].restrict ((T : E →L[ℝ] E).range ∩ W) := by
  rw [weight_rectifiableVarifold (countablyRectifiable_range T) (nullMeasurableSet_range T),
    withDensity_one]

/-- The varifold `v(T, 1)` of a `k`-plane `T` is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    IsFiniteMeasureOnCompacts (rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1) := by
  refine (isFiniteMeasureOnCompacts_rectifiableVarifold_iff (countablyRectifiable_range T)
    (nullMeasurableSet_range T)).2 fun K hK _ ↦ ?_
  rw [Pi.one_def, setLIntegral_one, inter_comm, ← Measure.restrict_apply hK.measurableSet]
  exact hK.measure_lt_top.ne

/-- Almost every plane of `v(T, 1)` is `T`. -/
theorem ae_snd_eq_rectifiableVarifold_range (T : grassmannian ℝ E k) :
    ∀ᵐ p ∂rectifiableVarifold k W ((T : E →L[ℝ] E).range : Set E) 1, p.2 = T :=
  ((eq_rectifiableVarifold_iff (countablyRectifiable_range T) (nullMeasurableSet_range T)
    (P := fun _ ↦ T) measurable_const (isTangentPlaneField_range T)).1 rfl).2

/-- **A plane is its own dilation**: at a point `x` of the `k`-plane `T`, every dilation of
`v(T, 1)` with `r > 0` is `v(T, 1)`. -/
theorem blowUp_rectifiableVarifold_range (hx : x ∈ (T : E →L[ℝ] E).range) {r : ℝ} (hr : 0 < r) :
    blowUp (rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) x r =
      rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 := by
  refine (eq_rectifiableVarifold_iff (countablyRectifiable_range T) (nullMeasurableSet_range T)
    (P := fun _ ↦ T) measurable_const (isTangentPlaneField_range T)).2 ⟨?_, ?_⟩
  · have h := (T : E →L[ℝ] E).range.toAffineSubspace.blowUp_euclideanHausdorffMeasure_restrict
      (k := k) (by simpa using hx) hr
    rw [Submodule.toAffineSubspace_direction, Submodule.coe_toAffineSubspace] at h
    rw [weight_blowUp, weight_rectifiableVarifold_range, Opens.coe_top, inter_univ, h,
      withDensity_one]
  · rw [blowUp_def]
    refine Measure.ae_smul_measure ((ae_map_iff (by fun_prop)
      (isClosed_eq continuous_snd continuous_const).measurableSet).2 ?_) _
    exact ae_snd_eq_rectifiableVarifold_range T

/-- The weight of `θ v(T, 1)` on `E` is `θ μHE[k]⌞T`. -/
@[simp]
theorem weight_smul_rectifiableVarifold_range (T : grassmannian ℝ E k) (θ : ℝ≥0) :
    weight (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) =
      θ • μHE[k].restrict ((T : E →L[ℝ] E).range : Set E) := by
  rw [ENNReal.smul_def, weight_smul, weight_rectifiableVarifold_range, Opens.coe_top, inter_univ,
    ← ENNReal.smul_def]

/-- For `θ ≠ 0`, the weight `θ μHE[k]⌞T` of `θ v(T, 1)` has approximate tangent space `T` with
multiplicity `θ` at `0`. -/
private theorem hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (hθ : θ ≠ 0) :
    (weight (θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1)).HasApproxTangentSpace
      0 (T : E →L[ℝ] E).range θ := by
  have h := AffineSubspace.hasApproxTangentSpace_smul_euclideanHausdorffMeasure_restrict
    (A := (T : E →L[ℝ] E).range.toAffineSubspace) (x := 0) (by simp) hθ
  rwa [Submodule.toAffineSubspace_direction, Submodule.coe_toAffineSubspace,
    grassmannian.finrank_range T.property, ← weight_smul_rectifiableVarifold_range] at h

/-- The varifold `θ v(T, 1)` of a `k`-plane with multiplicity `θ ≠ 0` is not zero. -/
theorem smul_rectifiableVarifold_range_ne_zero (hθ : θ ≠ 0) :
    θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1 ≠ 0 := by
  intro h
  -- Otherwise the zero measure would have density `θ` at `0`.
  have hd := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T) hθ
  rw [h, weight_zero] at hd
  replace hd := hd.hasDensity
  exact hθ (by exact_mod_cast hd.unique (Measure.hasDensity_zero _ 0))

/-- **A plane varifold determines its plane and multiplicity**: for `θ₁ ≠ 0`,
`θ₁ v(T₁, 1) = θ₂ v(T₂, 1)` exactly when `T₁ = T₂` and `θ₁ = θ₂`. -/
theorem smul_rectifiableVarifold_range_inj (hθ₁ : θ₁ ≠ 0) :
    θ₁ • rectifiableVarifold k ⊤ ((T₁ : E →L[ℝ] E).range : Set E) 1 =
        θ₂ • rectifiableVarifold k ⊤ ((T₂ : E →L[ℝ] E).range : Set E) 1 ↔
      T₁ = T₂ ∧ θ₁ = θ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  have hθ₂ : θ₂ ≠ 0 := by
    rintro rfl
    exact smul_rectifiableVarifold_range_ne_zero hθ₁ (h.trans (zero_smul _ _))
  -- The weights of both sides have approximate tangent spaces `Tᵢ` with multiplicities `θᵢ` at `0`.
  have h₁ := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T₁) hθ₁
  have h₂ := hasApproxTangentSpace_weight_smul_rectifiableVarifold_range (T := T₂) hθ₂
  rw [← h] at h₂
  rw [weight_smul_rectifiableVarifold_range] at h₁ h₂
  obtain ⟨hT, hθ⟩ := h₁.unique h₂
  exact ⟨grassmannian.ext_range hT, hθ⟩

end Euclidean
