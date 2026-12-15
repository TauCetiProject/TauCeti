/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Stability.Ambient

/-!
# Comparable weights for strict ambient stability

Elementary properties of strict stability tested by compactly supported ambient functions
(`CovariantDerivative.IsAmbientStrictlyStableWith`). The constant may be decreased. If the weight
`w'` is at most `b w` along the immersion, for a constant `b > 0`, then strict stability with
weight `w'` and constant `κ` gives strict stability with weight `w` and constant
`κ min(1, b⁻²)`: the inverse-square weight term only grows when the weight shrinks. Hence two
weights with `a w ≤ w' ≤ b w` along the immersion, `a, b > 0`, give the same strictly stable
hypersurfaces.

## Main results

* `TauCeti.min_one_inv_sq_mul_ambientTestWeightedEnergy_le`: the weighted energy for `w` times
  `min(1, b⁻²)` is at most the weighted energy for `w'` when `w' ≤ b w` along the immersion.
* `CovariantDerivative.IsAmbientStrictlyStableWith.mono_const`: a smaller positive constant.
* `CovariantDerivative.IsAmbientStrictlyStableWith.of_le_mul_weight`: change of weight.
* `CovariantDerivative.isAmbientStrictlyStable_congr_weight`: comparable weights give the same
  strict stability.

## References

* Leon Simon, *Stable minimal hypersurfaces in ℝ^(N+1+ℓ) with singular set an arbitrary closed
  K ⊂ {0} × ℝ^ℓ*, Annals of Mathematics 197 (2023), §1, inequality (1.2),
  [doi:10.4007/annals.2023.197.3.4](https://doi.org/10.4007/annals.2023.197.3.4).
-/

public noncomputable section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti

variable {E H M G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M] [TopologicalSpace N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The factor `min(1, b⁻²)` lowers a weighted pointwise energy for the weight `w` below the one
for a weight `w' ≤ b w`. -/
private theorem min_one_inv_sq_mul_add_le {b w w' : ℝ≥0} (hb : 0 < b) (hw : w' ≤ b * w)
    (D Z : ℝ≥0∞) :
    ((min 1 (b⁻¹ ^ 2) : ℝ≥0) : ℝ≥0∞) * (D + ((w : ℝ≥0∞)⁻¹) ^ 2 * Z) ≤
      D + ((w' : ℝ≥0∞)⁻¹) ^ 2 * Z := by
  rw [mul_add]
  refine add_le_add ?_ ?_
  · calc ((min 1 (b⁻¹ ^ 2) : ℝ≥0) : ℝ≥0∞) * D ≤ 1 * D := by gcongr; exact_mod_cast min_le_left _ _
      _ = D := one_mul D
  · rw [← mul_assoc]
    gcongr
    calc ((min 1 (b⁻¹ ^ 2) : ℝ≥0) : ℝ≥0∞) * ((w : ℝ≥0∞)⁻¹) ^ 2
        ≤ ((b⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) * ((w : ℝ≥0∞)⁻¹) ^ 2 := by
          gcongr; exact_mod_cast min_le_right _ _
      _ = (((b : ℝ≥0∞) * w)⁻¹) ^ 2 := by
          rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast hb.ne')) (Or.inl ENNReal.coe_ne_top),
            mul_pow, ENNReal.coe_pow, ENNReal.coe_inv hb.ne']
      _ ≤ ((w' : ℝ≥0∞)⁻¹) ^ 2 := by
          gcongr
          exact_mod_cast hw

/-- If `w' ≤ b w` along the immersion, for a constant `b > 0`, the weighted energy for `w` times
`min(1, b⁻²)` is at most the weighted energy for `w'`. -/
theorem min_one_inv_sq_mul_ambientTestWeightedEnergy_le {f : M → N} (μ : Measure M)
    {w w' : C(N, ℝ≥0)} {b : ℝ≥0} (hb : 0 < b) (hw : ∀ x, w' (f x) ≤ b * w (f x)) (ζ : N → ℝ) :
    ((min 1 (b⁻¹ ^ 2) : ℝ≥0) : ℝ≥0∞) * ambientTestWeightedEnergy I f μ w ζ ≤
      ambientTestWeightedEnergy I f μ w' ζ := by
  rw [ambientTestWeightedEnergy_def, ambientTestWeightedEnergy_def, ← lintegral_const_mul' _ _
    ENNReal.coe_ne_top]
  exact lintegral_mono fun x ↦ min_one_inv_sq_mul_add_le hb (hw x) _ _

end TauCeti

namespace CovariantDerivative

open TauCeti

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [MeasurableSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace G]
  {J : ModelWithCorners ℝ V G} [TopologicalSpace N] [ChartedSpace G N]
  [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (cov : CovariantDerivative J V (TangentSpace J : N → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  {f : M → N} {μ : Measure M}

/-- Strict stability with a constant `κ` gives strict stability with every smaller positive
constant. -/
theorem IsAmbientStrictlyStableWith.mono_const {w : C(N, ℝ≥0)} {κ κ' : ℝ≥0}
    (h : IsAmbientStrictlyStableWith (I := I) cov f μ w κ) (hκ' : 0 < κ') (hκ : κ' ≤ κ) :
    IsAmbientStrictlyStableWith (I := I) cov f μ w κ' := by
  rw [isAmbientStrictlyStableWith_def] at h ⊢
  refine ⟨hκ', fun ζ hζ ↦ le_trans ?_ (h.2 ζ hζ)⟩
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (by gcongr)

/-- **Change of weight.** If `w' ≤ b w` along the immersion, for a constant `b > 0`, strict
stability with weight `w'` and constant `κ` gives strict stability with weight `w` and constant
`κ min(1, b⁻²)`. -/
theorem IsAmbientStrictlyStableWith.of_le_mul_weight {w w' : C(N, ℝ≥0)} {κ b : ℝ≥0}
    (h : IsAmbientStrictlyStableWith (I := I) cov f μ w' κ) (hb : 0 < b)
    (hw : ∀ x, w' (f x) ≤ b * w (f x)) :
    IsAmbientStrictlyStableWith (I := I) cov f μ w (κ * min 1 (b⁻¹ ^ 2)) := by
  rw [isAmbientStrictlyStableWith_def] at h ⊢
  refine ⟨mul_pos h.1 (lt_min one_pos (by positivity)), fun ζ hζ ↦ le_trans ?_ (h.2 ζ hζ)⟩
  refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (add_le_add_right ?_ _)
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (min_one_inv_sq_mul_ambientTestWeightedEnergy_le μ hb hw ζ) _

/-- If `w' ≤ b w` along the immersion, for a constant `b > 0`, strict stability with weight `w'`
gives strict stability with weight `w`. -/
theorem IsAmbientStrictlyStable.of_le_mul_weight {w w' : C(N, ℝ≥0)} {b : ℝ≥0}
    (h : IsAmbientStrictlyStable (I := I) cov f μ w') (hb : 0 < b)
    (hw : ∀ x, w' (f x) ≤ b * w (f x)) :
    IsAmbientStrictlyStable (I := I) cov f μ w := by
  obtain ⟨_, hκ⟩ := (isAmbientStrictlyStable_def cov f μ w').1 h
  exact (isAmbientStrictlyStable_def cov f μ w).2 ⟨_, hκ.of_le_mul_weight cov hb hw⟩

/-- **Comparable weights.** If `a w ≤ w' ≤ b w` along the immersion, for constants `a, b > 0`,
then strict stability with weight `w` and with weight `w'` are equivalent. -/
theorem isAmbientStrictlyStable_congr_weight {w w' : C(N, ℝ≥0)} {a b : ℝ≥0} (ha : 0 < a)
    (hb : 0 < b) (haw : ∀ x, a * w (f x) ≤ w' (f x)) (hwb : ∀ x, w' (f x) ≤ b * w (f x)) :
    IsAmbientStrictlyStable (I := I) cov f μ w ↔ IsAmbientStrictlyStable (I := I) cov f μ w' := by
  refine ⟨fun h ↦ h.of_le_mul_weight cov (inv_pos.2 ha) fun x ↦ ?_,
    fun h ↦ h.of_le_mul_weight cov hb hwb⟩
  rw [← mul_le_mul_iff_of_pos_left ha, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  exact haw x

end CovariantDerivative
